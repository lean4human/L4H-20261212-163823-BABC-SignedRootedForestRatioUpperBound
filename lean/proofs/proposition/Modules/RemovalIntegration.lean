import CodeHeight
import RatioIntegration
import RemoveRoot

namespace SignedForestRatio

open SignedForestCodeHeight
open SignedForestRatioIntegration
open D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses (Classes TreeClass)

noncomputable def rootRemoval {h : ℕ} (hh : 0 < h)
    (merge : {p : Multiset (TreeClass (h+1)) // 1 < p.card ∧ forestWeight p ≤ h}
      ↪ TreeClass (h+1))
    (mergeWeight : ∀ p, codeSize (h+1) (merge p) = forestWeight p.val) :
    Classes (h+1) ↪ Bool × SignedForestRootCode.WeightedForests h := by
  classical
  let : LinearOrder (TreeClass (h+1)) := linearOrderOfSTO WellOrderingRel
  let size := codeSize (h+1)
  let branches : Classes (h+1) ↪
      {u : Sym2 (Multiset (TreeClass (h+1))) //
        ∃ a b, u = Sym2.mk a b ∧ forestSize size a + forestSize size b = h} :=
    { toFun := fun t => ⟨split h t.val, by
        have hex : ∃ a b, split h t.val = Sym2.mk a b :=
          Sym2.inductionOn (split h t.val) fun a b => ⟨a, b, rfl⟩
        obtain ⟨a, b, he⟩ := hex
        refine ⟨a,b,he,?_⟩
        have hsize := split_size he
        have hclass : codeSize (h+1) t.val = h+1 := t.property
        change forestWeight a + forestWeight b = h
        omega⟩
      inj' := fun _ _ he => Subtype.ext (split_injective h (congrArg Subtype.val he)) }
  exact lowerRootRemoval ((branches.trans (normalizedBranches size h hh)).trans
    (NormalBranches.encode (codeSize_pos (h+1)) merge mergeWeight))


end SignedForestRatio
