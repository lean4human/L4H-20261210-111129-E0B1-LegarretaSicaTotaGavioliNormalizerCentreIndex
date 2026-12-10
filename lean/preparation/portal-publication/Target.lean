import Mathlib

/-- The type of distinct normalizer subgroups of `G`. -/
private def legarretaNormalizerWitness (G : Type) [Group G] :=
  {N : Subgroup G // ∃ H : Subgroup G, N = Subgroup.normalizer H}

/-- Conjugacy of subgroups, written with the source's `g H g⁻¹` action. -/
private def legarretaConjEquivalent {G : Type} [Group G] (A B : Subgroup G) : Prop :=
  ∃ g : G, ∀ x : G, x ∈ A ↔ g * x * g⁻¹ ∈ B

private theorem legarretaConjEquivalentRefl {G : Type} [Group G] (A : Subgroup G) :
    legarretaConjEquivalent A A := by
  refine ⟨1, ?_⟩
  intro x
  simp

private theorem legarretaConjEquivalentSymm {G : Type} [Group G] {A B : Subgroup G}
    (h : legarretaConjEquivalent A B) : legarretaConjEquivalent B A := by
  rcases h with ⟨g, hg⟩
  refine ⟨g⁻¹, ?_⟩
  intro x
  constructor
  · intro hx
    have h' := (hg (g⁻¹ * x * g)).mpr ?_
    · simpa [mul_assoc] using h'
    · simpa [mul_assoc] using hx
  · intro hx
    have h' := (hg (g⁻¹ * x * g)).mp ?_
    · simpa [mul_assoc] using h'
    · simpa [mul_assoc] using hx

private theorem legarretaConjEquivalentTrans {G : Type} [Group G] {A B C : Subgroup G}
    (hAB : legarretaConjEquivalent A B) (hBC : legarretaConjEquivalent B C) :
    legarretaConjEquivalent A C := by
  rcases hAB with ⟨g, hg⟩
  rcases hBC with ⟨h, hh⟩
  refine ⟨h * g, ?_⟩
  intro x
  rw [show (h * g) * x * (h * g)⁻¹ = h * (g * x * g⁻¹) * h⁻¹ by simp [mul_assoc]]
  exact (hg x).trans (hh (g * x * g⁻¹))

private def legarretaNormalizerSetoid (G : Type) [Group G] : Setoid (legarretaNormalizerWitness G) where
  r A B := legarretaConjEquivalent A.1 B.1
  iseqv := {
    refl := fun A => legarretaConjEquivalentRefl A.1
    symm := fun h => legarretaConjEquivalentSymm h
    trans := fun h₁ h₂ => legarretaConjEquivalentTrans h₁ h₂
  }

/-- The conjugacy-class quotient of the source's normalizer subgroups. -/
private def legarretaNormalizerClass (G : Type) [Group G] := Quotient (legarretaNormalizerSetoid G)

/-- `s(G)`: the cardinal of the distinct normalizer subgroups. -/
private def legarretaSCard (G : Type) [Group G] : Cardinal := Cardinal.mk (legarretaNormalizerWitness G)

/-- `ω(G)`: the number of conjugacy classes of normalizers, when finite. -/
private noncomputable def legarretaOmega (G : Type) [Group G] : ℕ := Nat.card (legarretaNormalizerClass G)

/-- The centre-index cardinal `|G : Z(G)|`. -/
private def legarretaCentreIndex (G : Type) [Group G] : Cardinal :=
  Cardinal.mk (G ⧸ Subgroup.center G)

/-- Legarreta, Sica, Tota and Gavioli, Question 3.3, first question, p. 1174. -/
def wishpool_target_prop : Prop :=
  ∃ B : ℕ → ℕ,
    ∀ (G : Type) [Group G],
      (∀ H : Subgroup G, H ≠ ⊤ → H < Subgroup.normalizer (H : Set G)) →
      Finite (legarretaNormalizerClass G) →
      ((legarretaOmega G : ℕ) : Cardinal) < legarretaSCard G →
      legarretaCentreIndex G ≤ ((B (legarretaOmega G) : ℕ) : Cardinal)
