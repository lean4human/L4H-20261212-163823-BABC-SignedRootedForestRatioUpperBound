import RootCode

namespace SignedForestCodeHeight

open D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses (TreeClass size size_pos)

abbrev codeSize := size

abbrev forestWeight {h : ℕ} (a : Multiset (TreeClass h)) :=
  (a.map (codeSize h)).sum

@[simp] theorem codeSize_mk {h : ℕ} (a b : Multiset (TreeClass h)) :
    codeSize (h + 1) (Sym2.mk a b) = 1 + (forestWeight a + forestWeight b) := rfl

theorem codeSize_pos (h : ℕ) (t : TreeClass h) : 0 < codeSize h t := size_pos h t

/-- Raise the height bound without changing the represented tree. -/
def raise : (h : ℕ) → TreeClass h → TreeClass (h + 1)
  | 0, t => nomatch t
  | h + 1, t => Sym2.map (Multiset.map (raise h)) t

theorem raise_injective (h : ℕ) : Function.Injective (raise h) := by
  induction h with
  | zero => exact fun t => nomatch t
  | succ h ih => exact Sym2.map.injective (Multiset.map_injective ih)

@[simp] theorem codeSize_raise (h : ℕ) (t : TreeClass h) :
    codeSize (h + 1) (raise h t) = codeSize h t := by
  induction h with
  | zero => exact nomatch t
  | succ h ih =>
    change Sym2 (Multiset (TreeClass h)) at t
    induction t using Sym2.inductionOn with
    | _ a b =>
      change codeSize ((h + 1) + 1) (Sym2.mk (a.map (raise h)) (b.map (raise h))) = _
      rw [codeSize_mk, codeSize_mk]
      simp [forestWeight, Multiset.map_map, ih]

@[simp] theorem forestWeight_raise (h : ℕ) (a : Multiset (TreeClass h)) :
    forestWeight (a.map (raise h)) = forestWeight a := by
  simp [forestWeight, Multiset.map_map]

private theorem multiset_preimage_of_weight {h : ℕ}
    (lift : ∀ t : TreeClass (h + 1), codeSize (h + 1) t ≤ h → ∃ u, raise h u = t)
    (a : Multiset (TreeClass (h + 1))) (ha : forestWeight a ≤ h) :
    ∃ b : Multiset (TreeClass h), b.map (raise h) = a := by
  induction a using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | @cons a s ih =>
    have htotal : codeSize (h + 1) a + forestWeight s ≤ h := by
      simpa [forestWeight] using ha
    obtain ⟨b, hb⟩ := lift a (by omega)
    obtain ⟨r, hr⟩ := ih (by omega)
    exact ⟨b ::ₘ r, by simp [hb, hr]⟩

theorem preimage_of_size_le (h : ℕ) (t : TreeClass (h + 1))
    (ht : codeSize (h + 1) t ≤ h) : ∃ u, raise h u = t := by
  induction h with
  | zero =>
    exact ((Nat.not_lt_zero _) (lt_of_lt_of_le (codeSize_pos 1 t) ht)).elim
  | succ h ih =>
    change Sym2 (Multiset (TreeClass (h + 1))) at t
    induction t using Sym2.inductionOn with
    | _ a b =>
      rw [codeSize_mk] at ht
      obtain ⟨left, hl⟩ := multiset_preimage_of_weight ih a (by omega)
      obtain ⟨right, hr⟩ := multiset_preimage_of_weight ih b (by omega)
      refine ⟨Sym2.mk left right, ?_⟩
      change Sym2.mk (left.map (raise h)) (right.map (raise h)) = Sym2.mk a b
      rw [hl, hr]

theorem preimage_of_weight_le (h : ℕ) (a : Multiset (TreeClass (h + 1)))
    (ha : forestWeight a ≤ h) : ∃ b : Multiset (TreeClass h), b.map (raise h) = a :=
  multiset_preimage_of_weight (preimage_of_size_le h) a ha

/-- Height transport at a fixed tree size `k` bounded by the smaller height. -/
noncomputable def treeHeightEquiv (h k : ℕ) (hk : k ≤ h) :
    {t : TreeClass h // codeSize h t = k} ≃
      {t : TreeClass (h + 1) // codeSize (h + 1) t = k} := by
  refine Equiv.ofBijective (fun t => ⟨raise h t.1, by simpa using t.2⟩) ⟨?_, ?_⟩
  · intro a b eq
    exact Subtype.ext (raise_injective h (congrArg Subtype.val eq))
  · intro t
    obtain ⟨u, hu⟩ := preimage_of_size_le h t.1 (by rw [t.2]; exact hk)
    have eq : codeSize h u = k := by
      rw [← codeSize_raise, hu, t.2]
    exact ⟨⟨u, eq⟩, Subtype.ext hu⟩

/-- Height transport at a fixed forest weight `k` bounded by the smaller height. -/
noncomputable def forestHeightEquiv (h k : ℕ) (hk : k ≤ h) :
    {a : Multiset (TreeClass h) // forestWeight a = k} ≃
      {a : Multiset (TreeClass (h + 1)) // forestWeight a = k} := by
  refine Equiv.ofBijective (fun a => ⟨a.1.map (raise h), by simpa using a.2⟩) ⟨?_, ?_⟩
  · intro a b eq
    exact Subtype.ext (Multiset.map_injective (raise_injective h) (congrArg Subtype.val eq))
  · intro a
    obtain ⟨b, hb⟩ := preimage_of_weight_le h a.1 (by rw [a.2]; exact hk)
    have eq : forestWeight b = k := by
      rw [← forestWeight_raise h, hb, a.2]
    exact ⟨⟨b, eq⟩, Subtype.ext hb⟩

/-- Split a tree at its root, padding its child forests to the original height. -/
def split (h : ℕ) (t : TreeClass (h + 1)) :
    Sym2 (Multiset (TreeClass (h + 1))) :=
  Sym2.map (Multiset.map (raise h)) t

theorem split_injective (h : ℕ) : Function.Injective (split h) :=
  Sym2.map.injective (Multiset.map_injective (raise_injective h))

theorem split_size {h : ℕ} {t : TreeClass (h + 1)}
    {a b : Multiset (TreeClass (h + 1))} (eq : split h t = Sym2.mk a b) :
    codeSize (h + 1) t = 1 + (forestWeight a + forestWeight b) := by
  change Sym2 (Multiset (TreeClass h)) at t
  induction t using Sym2.inductionOn with
  | _ left right =>
    rw [codeSize_mk]
    change Sym2.mk (left.map (raise h)) (right.map (raise h)) = Sym2.mk a b at eq
    rw [Sym2.eq_iff] at eq
    rcases eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb, forestWeight_raise, forestWeight_raise]
    · rw [← hb, ← ha, forestWeight_raise, forestWeight_raise,
        Nat.add_comm (forestWeight right)]

private theorem split_preimage {h : ℕ} (a b : Multiset (TreeClass (h + 1)))
    (hw : forestWeight a + forestWeight b ≤ h) :
    ∃ t, split h t = Sym2.mk a b := by
  obtain ⟨left, hl⟩ := preimage_of_weight_le h a (by omega)
  obtain ⟨right, hr⟩ := preimage_of_weight_le h b (by omega)
  refine ⟨Sym2.mk left right, ?_⟩
  change Sym2.mk (left.map (raise h)) (right.map (raise h)) = Sym2.mk a b
  rw [hl, hr]

/-- Assemble a root from two child forests when the result fits the height bound. -/
noncomputable def assemble {h : ℕ} (a b : Multiset (TreeClass (h + 1)))
    (hw : forestWeight a + forestWeight b ≤ h) : TreeClass (h + 1) :=
  Classical.choose (split_preimage a b hw)

@[simp] theorem split_assemble {h : ℕ} (a b : Multiset (TreeClass (h + 1)))
    (hw : forestWeight a + forestWeight b ≤ h) :
    split h (assemble a b hw) = Sym2.mk a b :=
  Classical.choose_spec (split_preimage a b hw)

@[simp] theorem assemble_size {h : ℕ} (a b : Multiset (TreeClass (h + 1)))
    (hw : forestWeight a + forestWeight b ≤ h) :
    codeSize (h + 1) (assemble a b hw) = 1 + (forestWeight a + forestWeight b) :=
  split_size (split_assemble a b hw)


end SignedForestCodeHeight
