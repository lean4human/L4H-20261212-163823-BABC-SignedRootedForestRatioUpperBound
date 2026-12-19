import CodeHeight
import KimParkInjection

namespace KimParkBounded

open D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses (TreeClass)
open SignedForestCodeHeight
open KimParkInjection (pack rootWeight)

private theorem split_size' (h : ℕ) (x a b)
    (e : split h x = Sym2.mk a b) :
    codeSize (h + 1) x = 1 + KimParkInjection.weight (codeSize (h + 1)) a +
      KimParkInjection.weight (codeSize (h + 1)) b := by
  simpa only [KimParkInjection.weight, Nat.add_assoc] using split_size e

private theorem exists_root {h : ℕ} (f : KimParkInjection.Disconnected (TreeClass (h + 1)))
    (hw : forestWeight f.1 ≤ h + 1) :
    ∃ t, split h t = pack (codeSize (h + 1)) (split h) f := by
  obtain ⟨a, b, he, _⟩ := KimParkInjection.large_side (codeSize (h + 1)) (split h)
    (split_size' h) f
  have hs := KimParkInjection.pack_weight (codeSize (h + 1)) (split h) (split_size' h) f
  rw [he, KimParkInjection.rootWeight_mk] at hs
  change 1 + (forestWeight a + forestWeight b) = forestWeight f.1 at hs
  have h : forestWeight a + forestWeight b ≤ h := by omega
  exact ⟨assemble a b h, (split_assemble a b h).trans he.symm⟩

abbrev Domain (n : ℕ) := {a : Multiset (TreeClass n) // 1 < a.card ∧ forestWeight a ≤ n}

private noncomputable def boundedTree {h : ℕ} (f : Domain (h + 1)) : TreeClass (h + 1) :=
  Classical.choose (exists_root ⟨f.1, f.2.1⟩ f.2.2)

theorem boundedTree_split {h : ℕ} (f : Domain (h + 1)) :
    split h (boundedTree f) = pack (codeSize (h + 1)) (split h) ⟨f.1, f.2.1⟩ :=
  Classical.choose_spec (exists_root ⟨f.1, f.2.1⟩ f.2.2)

noncomputable def boundedMerge (h : ℕ) : Domain (h + 1) ↪ TreeClass (h + 1) where
  toFun := boundedTree
  inj' := by
    intro f g eq
    have he := congrArg (split h) eq
    rw [boundedTree_split, boundedTree_split] at he
    have hh := KimParkInjection.pack_injective (codeSize (h + 1)) (split h)
      (split_injective h) (split_size' h) he
    exact Subtype.ext (congrArg
      (fun x : KimParkInjection.Disconnected (TreeClass (h + 1)) => x.1) hh)

theorem boundedMerge_size (h : ℕ) (f : Domain (h + 1)) :
    codeSize (h + 1) (boundedMerge h f) = forestWeight f.1 := by
  have he := boundedTree_split f
  have hw := KimParkInjection.pack_weight (codeSize (h + 1)) (split h)
    (split_size' h) ⟨f.1, f.2.1⟩
  obtain ⟨a, b, hab, _⟩ := KimParkInjection.large_side (codeSize (h + 1)) (split h)
    (split_size' h) ⟨f.1, f.2.1⟩
  rw [hab, KimParkInjection.rootWeight_mk] at hw
  change 1 + (forestWeight a + forestWeight b) = forestWeight f.1 at hw
  exact (split_size (he.trans hab)).trans hw

def leaf (h : ℕ) : TreeClass (h + 1) := Sym2.mk 0 0

@[simp] theorem leaf_size (h : ℕ) : codeSize (h + 1) (leaf h) = 1 := by
  simp [leaf, forestWeight]

theorem exists_star_outside_range (h : ℕ) (hh : 2 ≤ h) :
    ∃ t : TreeClass (h + 1), codeSize (h + 1) t = h + 1 ∧
      t ∉ Set.range (boundedMerge h) := by
  let a : Multiset (TreeClass (h + 1)) := Multiset.replicate (h - 1) (leaf h)
  let b : Multiset (TreeClass (h + 1)) := {leaf h}
  have ha : forestWeight a = h - 1 := by simp [a, forestWeight]
  have hb : forestWeight b = 1 := by simp [b, forestWeight]
  have htotal : forestWeight a + forestWeight b = h := by omega
  let t := assemble a b htotal.le
  refine ⟨t, ?_, ?_⟩
  · rw [show t = assemble a b htotal.le from rfl, assemble_size, htotal]
    omega
  · rintro ⟨f, hf⟩
    have he := boundedTree_split f
    change split h (boundedMerge h f) = _ at he
    rw [hf, show t = assemble a b htotal.le from rfl, split_assemble] at he
    have hn := KimParkInjection.pair_not_in_range_of_uniform_size
      (codeSize (h + 1)) (split h) (split_size' h) a b 1
      (show 1 ≤ forestWeight a by omega) (show 1 ≤ forestWeight b by omega)
      (by
        intro x hx
        have hxeq := (Multiset.mem_replicate.mp hx).2
        rw [hxeq, leaf_size])
      (by
        intro x hx
        have hxeq : x = leaf h := Multiset.mem_singleton.mp hx
        rw [hxeq, leaf_size])
    exact hn ⟨⟨f.1, f.2.1⟩, he.symm⟩

end KimParkBounded
