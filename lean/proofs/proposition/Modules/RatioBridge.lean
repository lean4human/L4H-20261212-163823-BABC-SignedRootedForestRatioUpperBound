import Mathlib

namespace SignedForestRatio

theorem ratio_from_injections (T F D P : Type*)
    [Finite T] [Finite F] [Finite D] [Finite P] [Nonempty P]
    (decompose : F ≃ T ⊕ D) (combine : D ↪ T)
    (removeRoot : T ↪ Bool × P) :
    0 < Nat.card P ∧ (Nat.card F : ℚ) / (Nat.card P : ℚ) ≤ 4 := by
  have hp : 0 < Nat.card P := Nat.card_pos
  have hf : Nat.card F = Nat.card T + Nat.card D := by
    rw [Nat.card_congr decompose, Nat.card_sum]
  have hd : Nat.card D ≤ Nat.card T := Nat.card_le_card_of_injective combine combine.injective
  have ht := Nat.card_le_card_of_injective removeRoot removeRoot.injective
  rw [Nat.card_prod] at ht
  have hbool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [hbool] at ht
  refine ⟨hp, (div_le_iff₀ (by exact_mod_cast hp)).2 ?_⟩
  have hb : Nat.card F ≤ 4 * Nat.card P := by omega
  exact_mod_cast hb

end SignedForestRatio
