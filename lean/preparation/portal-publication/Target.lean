import Mathlib

/-- Roots have no parent. The sign of a nonroot vertex records its incoming edge. -/
structure SignedRootedForest (n : ℕ) where
  parent : Fin n → Option (Fin n)
  terminates : ∀ v : Fin n, ∃ k : ℕ,
    Nat.iterate (α := Option (Fin n)) (fun current => current.bind parent) k (some v) = none
  sign : Fin n → Bool
  rootSign : ∀ v : Fin n, parent v = none → sign v = false

/-- Relabeling and flipping the outgoing edges at any chosen set of parents. -/
def signedRootedForestRel (n : ℕ) (F G : SignedRootedForest n) : Prop :=
  ∃ relabel : Equiv.Perm (Fin n), ∃ flips : Fin n → Bool,
    (∀ v, G.parent (relabel v) = Option.map relabel (F.parent v)) ∧
    (∀ v p, F.parent v = some p → G.sign (relabel v) = (F.sign v ^^ flips p))

/-- The number of equivalence classes of signed rooted forests on n vertices. -/
noncomputable def signedRootedForestCount (n : ℕ) : ℕ :=
  Nat.card (Quot (signedRootedForestRel n))

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    0 < signedRootedForestCount (n - 1) ∧
      (signedRootedForestCount n : ℚ) / (signedRootedForestCount (n - 1) : ℚ) ≤ 4
