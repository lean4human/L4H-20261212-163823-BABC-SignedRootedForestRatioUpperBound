import CodeHeight
import ForestCount
import RatioBridge

namespace SignedForestRatioIntegration

open SignedForestCodeHeight (codeSize forestWeight forestHeightEquiv)
open SignedForestRootCode (WeightedForests forestQuotientEquivWeightedForests)
open D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses
  (Classes TreeClass classesEquivFinset)

abbrev DisconnectedForests (n : ℕ) :=
  {f : WeightedForests n // 1 < f.1.card}

/-- Restrict the bounded forest merge to a fixed positive number of vertices. -/
def restrictBoundedMerge {n : ℕ}
    (merge : {a : Multiset (TreeClass n) // 1 < a.card ∧ forestWeight a ≤ n} ↪ TreeClass n)
    (preserves : ∀ a, codeSize n (merge a) = forestWeight a.1) :
    DisconnectedForests n ↪ Classes n where
  toFun f :=
    let a := ⟨f.1.1, f.2, le_of_eq f.1.2⟩
    ⟨merge a, (preserves a).trans f.1.2⟩
  inj' := by
    intro a b eq
    have hh := merge.injective (congrArg Subtype.val eq)
    have hh' : a.1.1 = b.1.1 :=
      congrArg (fun f : {a : Multiset (TreeClass n) // 1 < a.card ∧ forestWeight a ≤ n} =>
        f.1) hh
    exact Subtype.ext (Subtype.ext hh')

/-- Lower the height bound of the forest left after deleting the root. -/
noncomputable def lowerRootRemoval {h : ℕ}
    (removeRoot : Classes (h + 1) ↪ Bool ×
      {a : Multiset (TreeClass (h + 1)) // forestWeight a = h}) :
    Classes (h + 1) ↪ Bool × WeightedForests h :=
  removeRoot.trans
    ((Equiv.refl Bool).prodCongr (forestHeightEquiv h h le_rfl).symm).toEmbedding

private noncomputable def singletonForestEquiv (n : ℕ) :
    Classes n ≃ {f : WeightedForests n // f.1.card = 1} := by
  refine Equiv.ofBijective (fun t =>
    ⟨⟨{t.1}, by simpa [forestWeight] using t.2⟩, Multiset.card_singleton _⟩) ⟨?_, ?_⟩
  · intro a b eq
    have h := congrArg (fun f : {f : WeightedForests n // f.1.card = 1} => f.1.1) eq
    apply Subtype.ext
    simpa using h
  · rintro ⟨⟨m, hm⟩, hcard⟩
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
    change m = {a} at ha
    subst m
    exact ⟨⟨a, by simpa using hm⟩, rfl⟩

private theorem forest_card_pos {n : ℕ} (hn : 0 < n) (f : WeightedForests n) :
    0 < f.1.card := by
  by_contra! h
  obtain hzero := Nat.eq_zero_of_le_zero h
  have hf := f.2
  rw [Multiset.card_eq_zero.mp hzero] at hf
  simp at hf
  omega

private noncomputable def disconnectedForestEquiv (n : ℕ) (hn : 0 < n) :
    {f : WeightedForests n // ¬ f.1.card = 1} ≃ DisconnectedForests n :=
  Equiv.subtypeEquivRight (by
    intro f
    have hp := forest_card_pos hn f
    omega)

/-- Partition positive-weight forests into connected trees and disconnected forests. -/
noncomputable def forestDecompose (n : ℕ) (hn : 0 < n) :
    WeightedForests n ≃ Classes n ⊕ DisconnectedForests n :=
  (Equiv.sumCompl (fun f : WeightedForests n => f.1.card = 1)).symm.trans
    (Equiv.sumCongr (singletonForestEquiv n).symm (disconnectedForestEquiv n hn))

/-- The two Kim–Park injections imply the frozen target at all sizes. -/
theorem frozen_ratio_of_injections
    (combine : ∀ n : ℕ, 2 ≤ n → DisconnectedForests n ↪ Classes n)
    (removeRoot : ∀ n : ℕ, 2 ≤ n → Classes n ↪ Bool × WeightedForests (n - 1)) :
    (∀ n : ℕ, 2 ≤ n → 0 < signedRootedForestCount (n - 1) ∧
      (signedRootedForestCount n : ℚ) / (signedRootedForestCount (n - 1) : ℚ) ≤ 4) := by
  intro n hn
  have hpos : 0 < n := by omega
  let : Finite (Classes n) := Finite.of_injective _ (classesEquivFinset n).injective
  let : Finite (WeightedForests n) :=
    Finite.of_injective _ (forestQuotientEquivWeightedForests n).symm.injective
  let : Finite (WeightedForests (n - 1)) :=
    Finite.of_injective _ (forestQuotientEquivWeightedForests (n - 1)).symm.injective
  let : Nonempty (WeightedForests (n - 1)) :=
    ⟨forestQuotientEquivWeightedForests _ (Quot.mk _ (SignedForestCount.isolated (n - 1)))⟩
  have res := SignedForestRatio.ratio_from_injections (Classes n) (WeightedForests n)
    (DisconnectedForests n) (WeightedForests (n - 1)) (forestDecompose n hpos)
    (combine n hn) (removeRoot n hn)
  have card_eq (k : ℕ) : Nat.card (WeightedForests k) = signedRootedForestCount k :=
    Nat.card_congr (forestQuotientEquivWeightedForests k).symm
  simpa only [card_eq] using res


end SignedForestRatioIntegration
