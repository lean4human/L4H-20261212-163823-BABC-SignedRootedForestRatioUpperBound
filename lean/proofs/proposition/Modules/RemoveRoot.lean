import Mathlib

namespace SignedForestRatio

open Multiset

variable {T : Type*}

/-- A code for a tree used in the forest obtained by removing the original root.
The first field distinguishes a pre-existing tree from a merge of two or more trees. -/
structure PackedRoot (T : Type*) where
  merged : Bool
  tree : T
  remaining : Multiset T

def PackedRoot.output (a : PackedRoot T) : Bool × Multiset T :=
  (a.merged, a.tree ::ₘ a.remaining)

variable [LinearOrder T]

/-- A candidate is recovered as the smallest element among those of largest size. -/
def PackedRoot.canDecode (size : T → ℕ) (a : PackedRoot T) : Prop :=
  ∀ b ∈ a.remaining, size b < size a.tree ∨ (size b = size a.tree ∧ a.tree ≤ b)

theorem PackedRoot.output_injective (size : T → ℕ) :
    Function.Injective
      (fun a : {a : PackedRoot T // a.canDecode size} => a.1.output) := by
  intro a b he
  have ht : a.val.merged = b.val.merged := congrArg Prod.fst he
  have hf : a.val.tree ::ₘ a.val.remaining = b.val.tree ::ₘ b.val.remaining :=
    congrArg Prod.snd he
  have ha : a.val.tree = b.val.tree := by
    by_contra hne
    have ham : a.val.tree ∈ b.val.remaining := by
      have h : a.val.tree ∈ b.val.tree ::ₘ b.val.remaining := by rw [← hf]; simp
      exact (Multiset.mem_cons.mp h).resolve_left hne
    have hbm : b.val.tree ∈ a.val.remaining := by
      have h : b.val.tree ∈ a.val.tree ::ₘ a.val.remaining := by rw [hf]; simp
      exact (Multiset.mem_cons.mp h).resolve_left (Ne.symm hne)
    rcases a.property _ hbm with h | ⟨_, h⟩ <;>
      rcases b.property _ ham with k | ⟨_, k⟩
    · omega
    · omega
    · omega
    · exact hne (le_antisymm h k)
  have hr : a.val.remaining = b.val.remaining := by simpa [ha] using hf
  apply Subtype.ext
  exact PackedRoot.mk.injEq _ _ _ _ _ _ |>.mpr ⟨ht, ha, hr⟩

def forestSize (size : T → ℕ) (f : Multiset T) : ℕ := (f.map size).sum

omit [LinearOrder T] in
theorem size_lt_of_mem_of_card {size : T → ℕ} (hpos : ∀ t, 0 < size t)
    {f : Multiset T} {b : T} (hb : b ∈ f) (hc : 1 < f.card) :
    size b < forestSize size f := by
  obtain ⟨tail, rfl⟩ := Multiset.exists_cons_of_mem hb
  have ht : 0 < tail.card := by simpa using hc
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp ht
  have hxm : size x ∈ tail.map size := Multiset.mem_map.mpr ⟨x, hx, rfl⟩
  have hl := Multiset.le_sum_of_mem hxm
  have hp := hpos x
  simp only [forestSize, Multiset.map_cons, Multiset.sum_cons]
  omega

theorem merged_canDecode {size : T → ℕ} (hpos : ∀ t, 0 < size t)
    (a : T) (p q : Multiset T) (ha : size a = forestSize size p)
    (hq : forestSize size q ≤ forestSize size p)
    (hcard : forestSize size q = forestSize size p → 1 < q.card) :
    PackedRoot.canDecode size ⟨true, a, q⟩ := by
  intro b hb
  left
  change b ∈ q at hb
  change size b < size a
  rcases lt_or_eq_of_le hq with hk | hk
  · have hbm : size b ∈ q.map size := Multiset.mem_map.mpr ⟨b, hb, rfl⟩
    exact (Multiset.le_sum_of_mem hbm).trans_lt (ha ▸ hk)
  · exact (size_lt_of_mem_of_card hpos hb (hcard hk)).trans_le (ha ▸ hq)

theorem singleton_canDecode {size : T → ℕ} (hpos : ∀ t, 0 < size t)
    (a : T) (q : Multiset T) (hq : forestSize size q ≤ size a)
    (htie : ∀ b, q = {b} → size b = size a → a ≤ b) :
    PackedRoot.canDecode size ⟨false, a, q⟩ := by
  intro b hb
  change b ∈ q at hb
  change size b < size a ∨ (size b = size a ∧ a ≤ b)
  by_cases hc : 1 < q.card
  · exact Or.inl ((size_lt_of_mem_of_card hpos hb hc).trans_le hq)
  · have hp : 0 < q.card := Multiset.card_pos_iff_exists_mem.mpr ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp (by omega : q.card = 1)
    have he : b = c := Multiset.mem_singleton.mp hb
    subst c
    change size b ≤ size a at hq
    rcases lt_or_eq_of_le hq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, htie b rfl h⟩

structure NormalBranches (size : T → ℕ) (k : ℕ) where
  left : Multiset T
  right : Multiset T
  nonempty : 0 < left.card
  totalWeight : forestSize size left + forestSize size right = k
  weightOrder : forestSize size right ≤ forestSize size left
  equalWeight : forestSize size right = forestSize size left → left.card ≤ right.card
  singletonTie : ∀ a b, left = {a} → right = {b} → size b = size a → a ≤ b

noncomputable def NormalBranches.pack {size : T → ℕ} {k : ℕ} (hpos : ∀ t, 0 < size t)
    (merge : {p : Multiset T // 1 < p.card ∧ forestSize size p ≤ k} ↪ T)
    (mergeWeight : ∀ p, size (merge p) = forestSize size p.val)
    (r : NormalBranches size k) : {a : PackedRoot T // a.canDecode size} := by
  classical
  by_cases hc : r.left.card = 1
  · let a := Classical.choose (Multiset.card_eq_one.mp hc)
    have ha : r.left = {a} := Classical.choose_spec (Multiset.card_eq_one.mp hc)
    have hw := r.weightOrder
    rw [ha] at hw
    change forestSize size r.right ≤ size a at hw
    exact ⟨⟨false, a, r.right⟩, singleton_canDecode hpos a r.right hw
      (fun b hb he => r.singletonTie a b ha hb he)⟩
  · have hl : 1 < r.left.card := by have := r.nonempty; omega
    have hw : forestSize size r.left ≤ k := by have := r.totalWeight; omega
    let p : {p : Multiset T // 1 < p.card ∧ forestSize size p ≤ k} := ⟨r.left, hl, hw⟩
    exact ⟨⟨true, merge p, r.right⟩, merged_canDecode hpos _ _ _ (mergeWeight p)
      r.weightOrder (fun e => hl.trans_le (r.equalWeight e))⟩

theorem NormalBranches.pack_injective {size : T → ℕ} {k : ℕ}
    (hpos : ∀ t, 0 < size t)
    (merge : {p : Multiset T // 1 < p.card ∧ forestSize size p ≤ k} ↪ T)
    (mergeWeight : ∀ p, size (merge p) = forestSize size p.val) :
    Function.Injective (NormalBranches.pack hpos merge mergeWeight) := by
  classical
  intro a b equality
  have tags := congrArg (fun x : {p : PackedRoot T // p.canDecode size} => x.val.merged) equality
  have trees := congrArg (fun x : {p : PackedRoot T // p.canDecode size} => x.val.tree) equality
  have rest := congrArg (fun x : {p : PackedRoot T // p.canDecode size} => x.val.remaining) equality
  have extensionality : a.left = b.left → a.right = b.right → a = b := by
    cases a
    cases b
    intro h k
    cases h
    cases k
    rfl
  by_cases ha : a.left.card = 1 <;> by_cases hb : b.left.card = 1
  · have ea := Classical.choose_spec (Multiset.card_eq_one.mp ha)
    have eb := Classical.choose_spec (Multiset.card_eq_one.mp hb)
    simp only [NormalBranches.pack, dite_eq_left ha, dite_eq_left hb] at trees rest
    change a.right = b.right at rest
    exact extensionality
      (ea.trans (congrArg (fun x => ({x} : Multiset T)) trees |>.trans eb.symm)) rest
  · simp only [NormalBranches.pack, dite_eq_left ha, dite_eq_right hb] at tags
    contradiction
  · simp only [NormalBranches.pack, dite_eq_right ha, dite_eq_left hb] at tags
    contradiction
  · simp only [NormalBranches.pack, dite_eq_right ha, dite_eq_right hb] at trees rest
    change a.right = b.right at rest
    exact extensionality (congrArg Subtype.val (merge.injective trees)) rest

theorem NormalBranches.outputWeight {size : T → ℕ} {k : ℕ} (hpos : ∀ t, 0 < size t)
    (merge : {p : Multiset T // 1 < p.card ∧ forestSize size p ≤ k} ↪ T)
    (mergeWeight : ∀ p, size (merge p) = forestSize size p.val)
    (r : NormalBranches size k) :
    forestSize size (r.pack hpos merge mergeWeight).val.output.2 = k := by
  classical
  have consWeight (x : T) (f : Multiset T) :
      forestSize size (x ::ₘ f) = size x + forestSize size f := by simp [forestSize]
  by_cases hc : r.left.card = 1
  · let a := Classical.choose (Multiset.card_eq_one.mp hc)
    have ha : r.left = {a} := Classical.choose_spec (Multiset.card_eq_one.mp hc)
    simp only [NormalBranches.pack, dite_eq_left hc]
    change forestSize size (a ::ₘ r.right) = k
    rw [consWeight]
    have h := r.totalWeight
    rw [ha] at h
    exact h
  · have hl : 1 < r.left.card := by have := r.nonempty; omega
    have hw : forestSize size r.left ≤ k := by have := r.totalWeight; omega
    let v : {p : Multiset T // 1 < p.card ∧ forestSize size p ≤ k} := ⟨r.left, hl, hw⟩
    simp only [NormalBranches.pack, dite_eq_right hc]
    change forestSize size (merge v ::ₘ r.right) = k
    rw [consWeight, mergeWeight]
    exact r.totalWeight

noncomputable def NormalBranches.encode {size : T → ℕ} {k : ℕ} (hpos : ∀ t, 0 < size t)
    (merge : {p : Multiset T // 1 < p.card ∧ forestSize size p ≤ k} ↪ T)
    (mergeWeight : ∀ p, size (merge p) = forestSize size p.val) :
    NormalBranches size k ↪ Bool × {f : Multiset T // forestSize size f = k} where
  toFun r := let value := (r.pack hpos merge mergeWeight).val.output
    (value.1, ⟨value.2, r.outputWeight hpos merge mergeWeight⟩)
  inj' _ _ h := (NormalBranches.pack_injective hpos merge mergeWeight)
    (PackedRoot.output_injective size (congrArg (fun x => (x.1, x.2.val)) h))

end SignedForestRatio





namespace SignedForestRatio

variable {T : Type*} [LinearOrder T]

private theorem normal_of_order (size : T → ℕ) (k : ℕ) (hk : 0 < k)
    (a b : Multiset T)
    (hs : forestSize size a + forestSize size b = k)
    (ho : forestSize size b ≤ forestSize size a)
    (hc : forestSize size b = forestSize size a → a.card ≤ b.card)
    (ht : ∀ x y, a = {x} → b = {y} → size y = size x → x ≤ y) :
    ∃ r : NormalBranches size k, Sym2.mk r.left r.right = Sym2.mk a b := by
  have hn : 0 < a.card := by
    by_contra hh
    have ha := Multiset.card_eq_zero.mp (by omega : a.card = 0)
    rw [ha] at hs ho
    simp only [forestSize, Multiset.map_zero, Multiset.sum_zero] at ho hs
    omega
  exact ⟨⟨a, b, hn, hs, ho, hc, ht⟩, rfl⟩

/-- Choose the heavier branch, then the shorter branch, then the least singleton. -/
theorem normal_pair (size : T → ℕ) (k : ℕ) (hk : 0 < k)
    (a b : Multiset T) (hs : forestSize size a + forestSize size b = k) :
    ∃ r : NormalBranches size k, Sym2.mk r.left r.right = Sym2.mk a b := by
  have swapped (h : ∃ r : NormalBranches size k, Sym2.mk r.left r.right = Sym2.mk b a) :
      ∃ r : NormalBranches size k, Sym2.mk r.left r.right = Sym2.mk a b := by
    obtain ⟨r, hr⟩ := h
    exact ⟨r, hr.trans Sym2.eq_swap⟩
  by_cases hab : forestSize size a = forestSize size b
  · by_cases hcard : a.card = b.card
    · by_cases hsing : a.card = 1
      · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hsing
        obtain ⟨y, rfl⟩ := Multiset.card_eq_one.mp (by omega : b.card = 1)
        clear hcard
        rcases le_total x y with hxy | hyx
        · apply normal_of_order size k hk _ _ hs (le_of_eq hab.symm) (fun _ => by simp)
          intro x' y' hx hy _
          simp only [Multiset.singleton_inj] at hx hy
          simpa only [← hx, ← hy] using hxy
        · apply swapped
          apply normal_of_order size k hk _ _ (Nat.add_comm _ _ |>.trans hs)
            (le_of_eq hab) (fun _ => by simp)
          intro y' x' hy hx _
          simp only [Multiset.singleton_inj] at hx hy
          simpa only [← hx, ← hy] using hyx
      · apply normal_of_order size k hk _ _ hs (le_of_eq hab.symm) (fun _ => le_of_eq hcard)
        intro x y hx _ _
        exact (hsing (Multiset.card_eq_one.mpr ⟨x, hx⟩)).elim
    · rcases lt_or_gt_of_ne hcard with h | h
      · apply normal_of_order size k hk _ _ hs (le_of_eq hab.symm) (fun _ => h.le)
        intro x y hx hy _
        rw [hx, hy, Multiset.card_singleton, Multiset.card_singleton] at h
        omega
      · apply swapped
        apply normal_of_order size k hk _ _ (Nat.add_comm _ _ |>.trans hs) (le_of_eq hab)
          (fun _ => h.le)
        intro y x hy hx _
        rw [hx, hy, Multiset.card_singleton, Multiset.card_singleton] at h
        omega
  · rcases lt_or_gt_of_ne hab with h | h
    · apply swapped
      apply normal_of_order size k hk _ _ (Nat.add_comm _ _ |>.trans hs) h.le
      · intro hh
        omega
      · intro y x hy hx he
        rw [hx, hy] at h
        change size x < size y at h
        omega
    · apply normal_of_order size k hk _ _ hs h.le
      · intro hh
        omega
      · intro x y hx hy he
        rw [hx, hy] at h
        change size y < size x at h
        omega


end SignedForestRatio

namespace SignedForestRatio

variable {T : Type*} [LinearOrder T]

private theorem sorted_pair (size : T → ℕ) (k : ℕ) (hk : 0 < k)
    (u : Sym2 (Multiset T))
    (hu : ∃ a b, u = Sym2.mk a b ∧ forestSize size a + forestSize size b = k) :
    ∃ r : NormalBranches size k, Sym2.mk r.left r.right = u := by
  obtain ⟨a, b, rfl, hab⟩ := hu
  exact normal_pair size k hk a b hab

noncomputable def normalizedBranches (size : T → ℕ) (k : ℕ) (hk : 0 < k) :
    {u : Sym2 (Multiset T) // ∃ a b, u = Sym2.mk a b ∧ forestSize size a + forestSize size b = k}
      ↪ NormalBranches size k where
  toFun x := Classical.choose (sorted_pair size k hk x.val x.property)
  inj' := by
    intro x y he
    have hx := Classical.choose_spec (sorted_pair size k hk x.val x.property)
    have hy := Classical.choose_spec (sorted_pair size k hk y.val y.property)
    apply Subtype.ext
    rw [← hx, ← hy]
    exact congrArg (fun p : NormalBranches size k => Sym2.mk p.left p.right) he

end SignedForestRatio
