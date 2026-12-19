import SyntheticRoot

namespace SignedForestRootCode

open SignedForestSyntheticRoot (monochromaticRoot monochromaticRoot_of_maskRel maskRel
  maskRel_iff_moves)
open D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses
open D5.S3.Combinatorics.UnorderedTrees.ParentTree (Iso relabel relabelIso)
open D5.S3.Combinatorics.UnorderedTrees.SignedTreeRatioRefutation
open D5.S3.Combinatorics.UnorderedTrees.SignedTreeRatioRefutation.EdgeSigned (PaperTrees)


private theorem monochromaticRoot_iff_of_maskRel {V W : Type*} {T : EdgeSigned V}
    {S : EdgeSigned W} (h : maskRel T S) : monochromaticRoot T ↔ monochromaticRoot S := by
  refine ⟨fun hT => monochromaticRoot_of_maskRel hT h, fun hS => ?_⟩
  obtain ⟨e, mask, hs⟩ := h
  obtain ⟨b, hb⟩ := hS
  refine ⟨b ^^ mask T.tree.root, ?_⟩
  intro v hv hp
  have hn : e.equiv v ≠ S.tree.root := by
    rw [← e.root_eq]
    exact fun h => hv (e.equiv.injective h)
  have he : S.tree.parent (e.equiv v) = S.tree.root := by rw [← e.parent_eq, hp, e.root_eq]
  have hh := hs v hv
  rw [hp, hb _ hn he] at hh
  rw [hh]
  simp

private theorem realizeOnFin_mask {n : ℕ} (x : SizedSignedTree n) :
    maskRel (realize n x.1) (realizeOnFin x) := by
  let := vertexFintype n x.1
  let e := Fintype.equivFinOfCardEq ((card_vertices n x.1).trans x.2)
  refine ⟨relabelIso (realize n x.1).tree e, fun _ => false, ?_⟩
  intro v _
  change (realize n x.1).sign (e.symm (e v)) = _
  simp

private theorem code_on_realizeOnFin {n : ℕ} (x : SizedSignedTree n) :
    (paperTreesEquivClasses n (Quotient.mk _ (realizeOnFin x))).1 = toClass n x.1 := by
  unfold paperTreesEquivClasses
  simp only [Equiv.trans_apply]
  have code : (orbitsEquivClasses n (Quotient.mk _ x)).1 = toClass n x.1 := rfl
  rw [← code]
  congr 2
  rw [Equiv.symm_apply_eq]
  rfl

/-- The root's unordered pair has an empty color class. -/
def emptyRootSide {h : ℕ} (t : TreeClass (h + 1)) : Prop :=
  ∃ a : Multiset (TreeClass h), t = Sym2.mk a 0

private theorem graft_monochromaticRoot_iff {I : Type} {A : I → Type}
    (edge : I → Bool) (children : ∀ i, EdgeSigned (A i)) :
    monochromaticRoot (graft edge children) ↔ ∃ b, ∀ i, edge i = b := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, fun i => ?_⟩
    have eq := hb (some ⟨i, (children i).tree.root⟩) (by simp [graft]) (by
      change (graft edge children).tree.parent (some ⟨i, (children i).tree.root⟩) = none
      rw [graft_parent_some]
      simp)
    rw [graft_sign_some] at eq
    simpa using eq
  · rintro ⟨b, hb⟩
    refine ⟨b, fun v hn hp => ?_⟩
    cases v with
    | none => exact (hn rfl).elim
    | some iv =>
      obtain ⟨i, v⟩ := iv
      change (graft edge children).tree.parent (some ⟨i, v⟩) = none at hp
      rw [graft_parent_some] at hp
      have hv : v = (children i).tree.root := by
        by_contra h
        simp [h] at hp
      rw [graft_sign_some]
      simp [hv, hb]

private theorem realize_monochromaticRoot_iff {h : ℕ} (x : SignedTree (h + 1)) :
    monochromaticRoot (realize _ x) ↔ emptyRootSide (toClass _ x) := by
  change monochromaticRoot (graft childSign (fun i => realize h (child x i))) ↔ _
  rw [graft_monochromaticRoot_iff]
  have hSign :
      (∃ b : Bool, ∀ i : ChildIndex x, childSign i = b) ↔ x.1 = [] ∨ x.2 = [] := by
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · left
        cases hx : x.1 with
        | nil => rfl
        | cons a as =>
          have hi : 0 < x.1.length := by simp [hx]
          have Z := hb (.inl ⟨0, hi⟩)
          contradiction
      · right
        cases hx : x.2 with
        | nil => rfl
        | cons a as =>
          have hi : 0 < x.2.length := by simp [hx]
          have Z := hb (.inr ⟨0, hi⟩)
          contradiction
    · rintro (hx | hx)
      · refine ⟨false, fun i => ?_⟩
        cases i with
        | inl i => have hi := i.isLt; simp [hx] at hi
        | inr _ => rfl
      · refine ⟨true, fun i => ?_⟩
        cases i with
        | inl _ => rfl
        | inr i => have hi := i.isLt; simp [hx] at hi
  rw [hSign]
  unfold emptyRootSide
  change x.1 = [] ∨ x.2 = [] ↔
    ∃ a : Multiset (TreeClass h),
      Sym2.mk (↑(x.1.map (toClass h))) (↑(x.2.map (toClass h))) = Sym2.mk a 0
  constructor
  · rintro (hx | hx)
    · exact ⟨↑(x.2.map (toClass h)), by simp [hx, Sym2.eq_swap]⟩
    · exact ⟨↑(x.1.map (toClass h)), by simp [hx]⟩
  · rintro ⟨a, eq⟩
    rw [Sym2.eq_iff] at eq
    rcases eq with ⟨_, he⟩ | ⟨he, _⟩
    · right
      simpa using he
    · left
      simpa using he

theorem code_emptyRootSide_iff {n : ℕ} (T : EdgeSigned (Fin (n + 1))) :
    emptyRootSide (paperTreesEquivClasses _ (Quotient.mk _ T)).1 ↔ monochromaticRoot T := by
  obtain ⟨x, hx⟩ := toClass_surjective (n + 1) (paperTreesEquivClasses _ (Quotient.mk _ T)).1
  let y : SizedSignedTree (n + 1) := ⟨x, by
    rw [← size_toClass, hx]
    exact (paperTreesEquivClasses _ (Quotient.mk _ T)).2⟩
  have hq : (Quotient.mk _ (realizeOnFin y) : PaperTrees (n + 1)) = Quotient.mk _ T := by
    apply (paperTreesEquivClasses _).injective
    apply Subtype.ext
    rw [code_on_realizeOnFin]
    exact hx
  have h := (maskRel_iff_moves (realizeOnFin y) T).mpr (Quotient.exact hq)
  rw [← hx, ← realize_monochromaticRoot_iff]
  exact (monochromaticRoot_iff_of_maskRel (realizeOnFin_mask y)).trans
    (monochromaticRoot_iff_of_maskRel h)

open SignedForestSyntheticRoot (quotientEmbedding mem_range_quotientEmbedding_iff)

private theorem range_quotientEmbedding_iff {n : ℕ} (q : PaperTrees (n + 1)) :
    q ∈ Set.range (quotientEmbedding n) ↔ emptyRootSide (paperTreesEquivClasses _ q).1 := by
  refine Quotient.inductionOn q fun T => ?_
  exact (mem_range_quotientEmbedding_iff T).trans (code_emptyRootSide_iff T).symm

private noncomputable def equivEmptySideClasses (n : ℕ) :
    Quot (signedRootedForestRel n) ≃ {t : Classes (n + 1) // emptyRootSide t.1} := by
  let code := paperTreesEquivClasses (n + 1)
  refine Equiv.ofBijective (fun q => ⟨code (quotientEmbedding n q), ?_⟩) ⟨?_, ?_⟩
  · exact (range_quotientEmbedding_iff (quotientEmbedding n q)).mp ⟨q, rfl⟩
  · intro x y h
    exact (quotientEmbedding n).injective (code.injective (congrArg Subtype.val h))
  · intro t
    obtain ⟨q, hq⟩ := (range_quotientEmbedding_iff (code.symm t.1)).mpr (by simpa [code] using t.2)
    exact ⟨q, Subtype.ext (by
      change code (quotientEmbedding n q) = t.1
      rw [hq, Equiv.apply_symm_apply])⟩

/-- Forests with total size `n` as weighted multisets of height-bounded tree codes. -/
abbrev WeightedForests (n : ℕ) :=
  { a : Multiset (TreeClass n) // (a.map (size n)).sum = n }

private theorem size_mk_emptySide {n : ℕ} (a : Multiset (TreeClass n)) :
    size (n + 1) (Sym2.mk a 0) = 1 + (a.map (size n)).sum := by
  change 1 + ((a.map (size n)).sum + ((0 : Multiset (TreeClass n)).map (size n)).sum) = _
  simp

private noncomputable def weightedForestsEquivEmptySideClasses (n : ℕ) :
    WeightedForests n ≃ {t : Classes (n + 1) // emptyRootSide t.1} := by
  refine Equiv.ofBijective (fun a => ⟨⟨Sym2.mk a.1 0, by
    rw [size_mk_emptySide, a.2, Nat.add_comm]⟩, ⟨a.1, rfl⟩⟩) ⟨?_, ?_⟩
  · intro a b eq
    have h := congrArg (fun t : {t : Classes (n + 1) // emptyRootSide t.1} => t.1.1) eq
    change Sym2.mk a.1 0 = Sym2.mk b.1 0 at h
    rw [Sym2.eq_iff] at h
    apply Subtype.ext
    rcases h with ⟨h, _⟩ | ⟨h, hb⟩
    · exact h
    · exact h.trans hb
  · rintro ⟨⟨t, ht⟩, a, h⟩
    change t = Sym2.mk a 0 at h
    have ha : (a.map (size n)).sum = n := by
      rw [h, size_mk_emptySide] at ht
      omega
    exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext h.symm)⟩

/-- The frozen labeled quotient is classified by the multiset of its component codes. -/
noncomputable def forestQuotientEquivWeightedForests (n : ℕ) :
    Quot (signedRootedForestRel n) ≃ WeightedForests n :=
  (equivEmptySideClasses n).trans (weightedForestsEquivEmptySideClasses n).symm


end SignedForestRootCode
