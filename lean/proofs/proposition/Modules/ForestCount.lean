import Target

namespace SignedForestCount

def forgetProofs {n : ℕ} (F : SignedRootedForest n) :
    (Fin n → Option (Fin n)) × (Fin n → Bool) :=
  (F.parent, F.sign)

theorem forgetProofs_injective {n : ℕ} :
    Function.Injective (forgetProofs (n := n)) := by
  intro F G h
  cases F
  cases G
  simp only [forgetProofs, Prod.mk.injEq] at h
  obtain ⟨hp, hs⟩ := h
  subst hp
  subst hs
  rfl

instance (n : ℕ) : Finite (SignedRootedForest n) :=
  Finite.of_injective forgetProofs forgetProofs_injective

def isolated (n : ℕ) : SignedRootedForest n where
  parent := fun _ => none
  terminates := fun _ => ⟨1, rfl⟩
  sign := fun _ => false
  rootSign := fun _ _ => rfl

theorem count_positive (n : ℕ) : 0 < signedRootedForestCount n := by
  let : Nonempty (Quot (signedRootedForestRel n)) := ⟨Quot.mk _ (isolated n)⟩
  exact Nat.card_pos

end SignedForestCount
