import Target
import D5.S3.Combinatorics.UnorderedTrees.SignedTreeRatioRefutation

namespace SignedForestSyntheticRoot

open D5.S3.Combinatorics.UnorderedTrees.ParentTree (Tree Iso relabel relabelIso)
open D5.S3.Combinatorics.UnorderedTrees.SignedTreeClasses (EdgeSigned)

/-- The added root is `none` and the original vertices are `some v`. -/
def augmentedParent {n : ℕ} (F : SignedRootedForest n) :
    Option (Fin n) → Option (Fin n) :=
  fun v => v.bind F.parent

def augment {n : ℕ} (F : SignedRootedForest n) : EdgeSigned (Option (Fin n)) where
  tree := {
    root := none
    parent := augmentedParent F
    fixed_root := rfl
    reaches := by
      intro v
      cases v with
      | none => exact ⟨0, rfl⟩
      | some v => exact F.terminates v }
  sign
    | none => false
    | some v => F.sign v
  sign_root := rfl

/-- Delete a designated root and forget the signs on its incident edges. -/
def delete {n : ℕ} (T : EdgeSigned (Option (Fin n))) (hroot : T.tree.root = none) :
    SignedRootedForest n where
  parent v := T.tree.parent (some v)
  terminates := by
    intro v
    have hstep : (fun w : Option (Fin n) => w.bind (fun u => T.tree.parent (some u))) =
        T.tree.parent := by
      funext w
      cases w with
      | none => simpa [hroot] using T.tree.fixed_root.symm
      | some _ => rfl
    rw [hstep, ← hroot]
    exact T.tree.reaches (some v)
  sign v := if T.tree.parent (some v) = none then false else T.sign (some v)
  rootSign := by
    intro v h
    simp [h]

private theorem forest_ext {n : ℕ} {F G : SignedRootedForest n}
    (hp : F.parent = G.parent) (hs : F.sign = G.sign) : F = G := by
  cases F
  cases G
  cases hp
  cases hs
  rfl

theorem delete_augment {n : ℕ} (F : SignedRootedForest n) :
    delete (augment F) rfl = F := by
  refine forest_ext (F := delete (augment F) rfl) (G := F) rfl ?_
  funext v
  change (if F.parent v = none then false else F.sign v) = _
  by_cases h : F.parent v = none
  · simp [h, F.rootSign v h]
  · simp [h]

/-- Simultaneous parent flips for a pair of rooted trees on the same vertex set. -/
def maskRel {V W : Type*} (T : EdgeSigned V) (S : EdgeSigned W) : Prop :=
  ∃ e : Iso T.tree S.tree, ∃ mask : V → Bool,
    ∀ v, v ≠ T.tree.root → S.sign (e.equiv v) = (T.sign v ^^ mask (T.tree.parent v))

theorem augment_rel {n : ℕ} {F G : SignedRootedForest n}
    (h : signedRootedForestRel n F G) : maskRel (augment F) (augment G) := by
  obtain ⟨e, mask, hparent, hsign⟩ := h
  refine ⟨⟨Equiv.optionCongr e, rfl, ?_⟩, fun p => (p.map mask).getD false, ?_⟩
  · intro v
    cases v with
    | none => rfl
    | some v =>
      change Option.map e (F.parent v) = G.parent (e v)
      exact (hparent v).symm
  · intro v hv
    cases v with
    | none => exact (hv rfl).elim
    | some v =>
      change G.sign (e v) = (F.sign v ^^ ((F.parent v).map mask).getD false)
      cases hp : F.parent v with
      | none =>
        have hg : G.parent (e v) = none := by simpa [hp] using hparent v
        simp [F.rootSign v hp, G.rootSign (e v) hg]
      | some p => exact hsign v p hp

theorem delete_rel {n : ℕ} {T S : EdgeSigned (Option (Fin n))}
    (hT : T.tree.root = none) (hS : S.tree.root = none) (h : maskRel T S) :
    signedRootedForestRel n (delete T hT) (delete S hS) := by
  obtain ⟨e, mask, hsign⟩ := h
  have hn : e.equiv none = none := by simpa [hT, hS] using e.root_eq
  have hs (v : Fin n) : e.equiv (some v) = some (e.equiv.removeNone v) := by
    apply (Equiv.removeNone_some _ _).symm
    cases hp : e.equiv (some v) with
    | none => exact (Option.some_ne_none _ (e.equiv.injective (hp.trans hn.symm))).elim
    | some p => exact ⟨p, rfl⟩
  have he (v : Option (Fin n)) : e.equiv v = Option.map e.equiv.removeNone v := by
    cases v with
    | none => exact hn
    | some v => exact hs v
  refine ⟨e.equiv.removeNone, fun p => mask (some p), ?_, ?_⟩
  · intro v
    have h := e.parent_eq (some v)
    rw [hs, he] at h
    exact h.symm
  · intro v p hp
    change T.tree.parent (some v) = some p at hp
    have h := e.parent_eq (some v)
    rw [hp, hs p, hs v] at h
    have hh := hsign (some v) (by simp [hT])
    rw [hs, hp] at hh
    change (if S.tree.parent (some (e.equiv.removeNone v)) = none then false else _)
      = ((if T.tree.parent (some v) = none then false else _) ^^ _)
    simpa [hp, ← h] using hh

theorem augment_rel_iff {n : ℕ} {F G : SignedRootedForest n} :
    maskRel (augment F) (augment G) ↔ signedRootedForestRel n F G :=
  ⟨fun h => by simpa only [delete_augment] using delete_rel rfl rfl h, augment_rel⟩

open D5.S3.Combinatorics.UnorderedTrees.SignedTreeRatioRefutation.EdgeSigned (Move PaperTrees)

private theorem mask_trans {V W U : Type*} {T : EdgeSigned V} {S : EdgeSigned W}
    {R : EdgeSigned U} (h : maskRel T S) (k : maskRel S R) : maskRel T R := by
  obtain ⟨e, mask, hs⟩ := h
  obtain ⟨f, next, ht⟩ := k
  refine ⟨e.trans f, fun p => mask p ^^ next (e.equiv p), ?_⟩
  intro v hv
  have hne : e.equiv v ≠ S.tree.root := by
    rw [← e.root_eq]
    exact fun he => hv (e.equiv.injective he)
  change R.sign (f.equiv (e.equiv v)) = _
  rw [ht _ hne, hs _ hv, ← e.parent_eq, Bool.xor_assoc]

private theorem mask_symm {V W : Type*} {T : EdgeSigned V} {S : EdgeSigned W}
    (h : maskRel T S) : maskRel S T := by
  obtain ⟨e, mask, hs⟩ := h
  refine ⟨e.symm, mask ∘ e.equiv.symm, ?_⟩
  intro w hw
  obtain ⟨v, rfl⟩ := e.equiv.surjective w
  have hne : v ≠ T.tree.root := fun he => hw (he ▸ e.root_eq)
  simp only [Iso.symm, Equiv.symm_apply_apply, Function.comp_apply]
  rw [← e.parent_eq, Equiv.symm_apply_apply, hs v hne]
  simp

private def identityIso {V : Type*} (T : EdgeSigned V) : Iso T.tree T.tree :=
  ⟨Equiv.refl _, rfl, fun _ => rfl⟩

private def applyMask {V : Type*} [DecidableEq V] (T : EdgeSigned V) (mask : V → Bool) :
    EdgeSigned V where
  tree := T.tree
  sign v := if v = T.tree.root then false else T.sign v ^^ mask (T.tree.parent v)
  sign_root := by simp

private theorem applyMask_moves {V : Type*} [DecidableEq V] (T : EdgeSigned V)
    (active : Finset V) :
    Relation.ReflTransGen Move T (applyMask T (fun p => decide (p ∈ active))) := by
  induction active using Finset.induction_on with
  | empty =>
    have hs : (fun v => if v = T.tree.root then false else
        T.sign v ^^ decide (T.tree.parent v ∈ (∅ : Finset V))) = T.sign := by
      funext v
      by_cases h : v = T.tree.root <;> simp [h, T.sign_root]
    have eq : applyMask T (fun p => decide (p ∈ (∅ : Finset V))) = T := by
      unfold applyMask
      simp only [hs]
    rw [eq]
  | @insert p active hp ih =>
    have eq : applyMask (applyMask T fun v => decide (v ∈ active)) (fun v => decide (v = p)) =
        applyMask T (fun v => decide (v ∈ insert p active)) := by
      unfold applyMask
      congr 1
      funext v
      by_cases hv : v = T.tree.root
      · simp [hv]
      · by_cases h : T.tree.parent v = p <;> simp [hv, h, hp]
    rw [← eq]
    exact ih.tail (Move.flip _ p)

theorem maskRel_iff_moves {V : Type*} [Fintype V] [DecidableEq V] (T S : EdgeSigned V) :
    maskRel T S ↔ Relation.ReflTransGen Move T S := by
  constructor
  · rintro ⟨e, mask, hs⟩
    let active : Finset V := Finset.univ.filter fun v => mask v = true
    have hactive (v : V) : decide (v ∈ active) = mask v := by simp [active]
    apply (applyMask_moves T active).tail
    apply Move.iso (T := applyMask T fun p => decide (p ∈ active)) e
    intro v
    by_cases hv : v = T.tree.root
    · subst v
      simp [applyMask, e.root_eq, S.sign_root]
    · simpa [applyMask, hv, hactive] using hs v hv
  · intro h
    induction h with
    | refl =>
      exact ⟨identityIso T, fun _ => false, fun v _ => by simp [identityIso]⟩
    | @tail Y Z _ step ih =>
      refine mask_trans ih ?_
      cases step with
      | iso e hs => exact ⟨e, fun _ => false, fun v _ => by simp [hs]⟩
      | flip p =>
        refine ⟨identityIso Y, fun v => decide (v = p), ?_⟩
        intro v hv
        change (if v = Y.tree.root then false else Y.sign v ^^ decide (Y.tree.parent v = p))
          = (Y.sign v ^^ decide (Y.tree.parent v = p))
        simp [hv]

private def transport {V W : Type*} (T : EdgeSigned V) (e : V ≃ W) : EdgeSigned W where
  tree := relabel T.tree e
  sign w := T.sign (e.symm w)
  sign_root := by simp [relabel, T.sign_root]

private theorem transport_maskRel {V W : Type*} (T : EdgeSigned V) (e : V ≃ W) :
    maskRel T (transport T e) :=
  ⟨relabelIso T.tree e, fun _ => false, fun v _ => by simp [transport, relabelIso]⟩

private def optionFinEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) :=
  (finSuccEquiv n).symm

def augmentOnFin {n : ℕ} (F : SignedRootedForest n) : EdgeSigned (Fin (n + 1)) :=
  transport (augment F) (optionFinEquiv n)

theorem augmentOnFin_rel_iff {n : ℕ} {F G : SignedRootedForest n} :
    (Relation.ReflTransGen Move (augmentOnFin F) (augmentOnFin G)) ↔
      signedRootedForestRel n F G := by
  rw [← maskRel_iff_moves, ← augment_rel_iff]
  have hF : maskRel (augment F) (augmentOnFin F) := transport_maskRel _ _
  have hG : maskRel (augment G) (augmentOnFin G) := transport_maskRel _ _
  exact ⟨fun h => mask_trans hF (mask_trans h (mask_symm hG)),
    fun h => mask_trans (mask_symm hF) (mask_trans h hG)⟩

/-- Adjoin one root to embed the frozen forest quotient into the paper's tree quotient. -/
def quotientEmbedding (n : ℕ) : Quot (signedRootedForestRel n) ↪ PaperTrees (n + 1) where
  toFun := Quot.lift (fun F => Quotient.mk _ (augmentOnFin F))
    (fun _ _ h => Quotient.sound (augmentOnFin_rel_iff.mpr h))
  inj' := by
    intro x y
    refine Quot.inductionOn x (fun F => Quot.inductionOn y (fun G h => ?_))
    exact Quot.sound (augmentOnFin_rel_iff.mp (Quotient.exact h))

/-- All edges out of the root share one sign. This includes the one-vertex tree. -/
def monochromaticRoot {V : Type*} (T : EdgeSigned V) : Prop :=
  ∃ b : Bool, ∀ v, v ≠ T.tree.root → T.tree.parent v = T.tree.root → T.sign v = b

theorem monochromaticRoot_of_maskRel {V W : Type*} {T : EdgeSigned V} {S : EdgeSigned W}
    (hm : monochromaticRoot T) (h : maskRel T S) : monochromaticRoot S := by
  obtain ⟨b, hb⟩ := hm
  obtain ⟨e, mask, hm⟩ := h
  refine ⟨b ^^ mask T.tree.root, ?_⟩
  intro w hn hp
  obtain ⟨v, rfl⟩ := e.equiv.surjective w
  have hv : v ≠ T.tree.root := fun h => hn (h ▸ e.root_eq)
  have hparent : T.tree.parent v = T.tree.root :=
    e.equiv.injective ((e.parent_eq v).trans (hp.trans e.root_eq.symm))
  rw [hm _ hv, hparent, hb _ hv hparent]

theorem augment_monochromaticRoot {n : ℕ} (F : SignedRootedForest n) :
    monochromaticRoot (augment F) := by
  refine ⟨false, ?_⟩
  intro v hv hpar
  cases v with
  | none => rfl
  | some v => exact F.rootSign v hpar

private theorem augment_delete_maskRel {n : ℕ} {T : EdgeSigned (Option (Fin n))}
    (hroot : T.tree.root = none) (hmono : monochromaticRoot T) :
    maskRel (augment (delete T hroot)) T := by
  obtain ⟨b, hb⟩ := hmono
  refine ⟨⟨Equiv.refl _, hroot.symm, ?_⟩, fun v => if v = none then b else false, ?_⟩
  · intro v
    cases v with
    | none =>
      change none = T.tree.parent none
      simpa [hroot] using T.tree.fixed_root.symm
    | some v => rfl
  · intro v hv
    cases v with
    | none => exact (hv rfl).elim
    | some v =>
      change T.sign (some v) = ((if T.tree.parent (some v) = none then false
        else T.sign (some v)) ^^ (if T.tree.parent (some v) = none then b else false))
      by_cases h : T.tree.parent (some v) = none
      · rw [hb _ (by simp [hroot]) (h.trans hroot.symm)]
        simp [h]
      · simp [h]

theorem mem_range_quotientEmbedding_iff {n : ℕ} (T : EdgeSigned (Fin (n + 1))) :
    Quotient.mk _ T ∈ Set.range (quotientEmbedding n) ↔ monochromaticRoot T := by
  constructor
  · rintro ⟨q, eq⟩
    refine Quot.inductionOn q (fun F eq => ?_) eq
    have hT : maskRel (augmentOnFin F) T :=
      (maskRel_iff_moves _ _).mpr (Quotient.exact eq)
    exact monochromaticRoot_of_maskRel (augment_monochromaticRoot F)
      (mask_trans (transport_maskRel (augment F) (optionFinEquiv n)) hT)
  · intro hT
    let e := finSuccEquiv' T.tree.root
    let T' := transport T e
    have hroot : T'.tree.root = none := by simp [T', transport, relabel, e]
    have hrel : maskRel T T' := transport_maskRel T e
    have hmono := monochromaticRoot_of_maskRel hT hrel
    let F := delete T' hroot
    have hF : maskRel (augment F) (augmentOnFin F) := transport_maskRel _ _
    have ht : maskRel (augmentOnFin F) T :=
      mask_trans (mask_symm hF) (mask_trans (augment_delete_maskRel hroot hmono) (mask_symm hrel))
    exact ⟨Quot.mk _ F, Quotient.sound ((maskRel_iff_moves _ _).mp ht)⟩


end SignedForestSyntheticRoot
