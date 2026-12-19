import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace KimParkInjection

abbrev Forest (T : Type*) := Multiset T
abbrev RootForests (T : Type*) := Sym2 (Forest T)

def weight {T : Type*} (size : T → ℕ) (f : Forest T) : ℕ :=
  (f.map size).sum

@[simp] theorem weight_add {T : Type*} (size : T → ℕ) (a b : Forest T) :
    weight size (a + b) = weight size a + weight size b := by
  simp [weight]

@[simp] theorem weight_cons {T : Type*} (size : T → ℕ) (x : T) (a : Forest T) :
    weight size (x ::ₘ a) = size x + weight size a := by
  simp [weight]

private theorem size_le_weight {T : Type*} (size : T → ℕ) {x : T} {a : Forest T}
    (hx : x ∈ a) : size x ≤ weight size a := by
  classical
  rw [← Multiset.cons_erase hx, weight_cons]
  omega

theorem split_injective {T : Type*} (size : T → ℕ) (root : T → RootForests T)
    (x y : T) (a b p q f g : Forest T)
    (hx : root x = Sym2.mk a b) (hy : root y = Sym2.mk p q)
    (hroot : Function.Injective root)
    (hax : size x = 1 + weight size a + weight size b)
    (hpy : size y = 1 + weight size p + weight size q)
    (hab : weight size b ≤ weight size a) (hpq : weight size q ≤ weight size p)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hlargef : ∀ z ∈ f, size x ≤ size z) (hlargeg : ∀ z ∈ g, size y ≤ size z)
    (heq : Sym2.mk (b + f) a = Sym2.mk (q + g) p) :
    x ::ₘ f = y ::ₘ g := by
  classical
  have hmajor : weight size a < weight size (b + f) := by
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hf
    have hle := (hlargef z hz).trans (size_le_weight size hz)
    simp only [weight_add]
    omega
  have hmajor' : weight size p < weight size (q + g) := by
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hg
    have hle := (hlargeg z hz).trans (size_le_weight size hz)
    simp only [weight_add]
    omega
  rcases (Sym2.mk_eq_mk_iff (p := (b + f, a)) (q := (q + g, p))).mp heq with h | h
  · have hh := congrArg Prod.snd h
    change a = p at hh
    subst p
    have hh := congrArg Prod.fst h
    change b + f = q + g at hh
    let small (z : T) := size z ≤ weight size a
    have hs : ∀ z ∈ b, small z := fun z hz => (size_le_weight size hz).trans hab
    have hs' : ∀ z ∈ q, small z := fun z hz => (size_le_weight size hz).trans hpq
    have hl : ∀ z ∈ f, ¬ small z := by
      intro z hz hsmall
      have := hlargef z hz
      change size z ≤ weight size a at hsmall
      omega
    have hl' : ∀ z ∈ g, ¬ small z := by
      intro z hz hsmall
      have := hlargeg z hz
      change size z ≤ weight size a at hsmall
      omega
    have hbq : b = q := by
      have hfilter := congrArg (Multiset.filter small) hh
      simpa only [Multiset.filter_add, Multiset.filter_eq_self.mpr hs,
        Multiset.filter_eq_self.mpr hs', Multiset.filter_eq_nil.mpr hl,
        Multiset.filter_eq_nil.mpr hl', add_zero] using hfilter
    subst q
    have hfg : f = g := add_left_cancel hh
    have hxy : x = y := hroot (hx.trans hy.symm)
    simp [hxy, hfg]
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change b + f = p at h₁
    change a = q + g at h₂
    rw [h₁] at hmajor
    rw [← h₂] at hmajor'
    omega

def Disconnected (T : Type*) := {f : Forest T // 2 ≤ f.card}

private structure Split {T : Type*} (size : T → ℕ) (root : T → RootForests T)
    (input : Forest T) where
  first : T
  heavy : Forest T
  light : Forest T
  rest : Forest T
  input_eq : first ::ₘ rest = input
  root_eq : root first = Sym2.mk heavy light
  ordered : weight size light ≤ weight size heavy
  nonempty : rest ≠ 0
  least : ∀ z ∈ rest, size first ≤ size z

private noncomputable def chooseSplit {T : Type*} (size : T → ℕ)
    (root : T → RootForests T) (input : Disconnected T) : Split size root input.1 := by
  classical
  apply Classical.choice
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image input.1.toFinset size
    (Multiset.toFinset_nonempty.mpr (by
      intro h
      have := input.2
      rw [h, Multiset.card_zero] at this
      omega))
  have hx' := Multiset.mem_toFinset.mp hx
  let rest := input.1.erase x
  have hcons : x ::ₘ rest = input.1 := Multiset.cons_erase hx'
  have hne : rest ≠ 0 := by
    intro h
    have hc := congrArg Multiset.card hcons
    rw [h, Multiset.card_cons, Multiset.card_zero] at hc
    have := input.2
    omega
  have hleast : ∀ z ∈ rest, size x ≤ size z := by
    intro z hz
    apply hmin z
    apply Multiset.mem_toFinset.mpr
    rw [← hcons]
    exact Multiset.mem_cons_of_mem hz
  have hpair : ∃ a b : Forest T, root x = Sym2.mk a b :=
    Sym2.ind (fun a b => ⟨a, b, rfl⟩) (root x)
  obtain ⟨a, b, heq⟩ := hpair
  by_cases hab : weight size b ≤ weight size a
  · exact ⟨⟨x, a, b, rest, hcons, heq, hab, hne, hleast⟩⟩
  · exact ⟨⟨x, b, a, rest, hcons, heq.trans Sym2.eq_swap, by omega, hne, hleast⟩⟩

noncomputable def pack {T : Type*} (size : T → ℕ)
    (root : T → RootForests T) (input : Disconnected T) : RootForests T :=
  let s := chooseSplit size root input
  Sym2.mk (s.light + s.rest) s.heavy

theorem pack_injective {T : Type*} (size : T → ℕ)
    (root : T → RootForests T) (hinj : Function.Injective root)
    (hsize : ∀ x a b, root x = Sym2.mk a b →
      size x = 1 + weight size a + weight size b) :
    Function.Injective (pack size root) := by
  intro input output heq
  let s := chooseSplit size root input
  let t := chooseSplit size root output
  apply Subtype.ext
  rw [← s.input_eq, ← t.input_eq]
  exact split_injective size root s.first t.first s.heavy s.light t.heavy t.light s.rest t.rest
    s.root_eq t.root_eq hinj (hsize _ _ _ s.root_eq) (hsize _ _ _ t.root_eq)
    s.ordered t.ordered s.nonempty t.nonempty s.least t.least heq

def rootWeight {T : Type*} (size : T → ℕ) : RootForests T → ℕ :=
  Sym2.lift ⟨fun a b => weight size a + weight size b, fun a b => Nat.add_comm (weight size a) (weight size b)⟩

@[simp] theorem rootWeight_mk {T : Type*} (size : T → ℕ) (a b : Forest T) :
    rootWeight size (Sym2.mk a b) = weight size a + weight size b := rfl

theorem pack_weight {T : Type*} (size : T → ℕ)
    (root : T → RootForests T)
    (hsize : ∀ x a b, root x = Sym2.mk a b →
      size x = 1 + weight size a + weight size b)
    (input : Disconnected T) :
    1 + rootWeight size (pack size root input) = weight size input.1 := by
  let s := chooseSplit size root input
  change 1 + rootWeight size (Sym2.mk (s.light + s.rest) s.heavy) = weight size input.1
  have hi := congrArg (weight size) s.input_eq
  rw [weight_cons, hsize _ _ _ s.root_eq] at hi
  rw [rootWeight_mk, weight_add]
  omega

theorem large_side {T : Type*} (size : T → ℕ) (root : T → RootForests T)
    (hsize : ∀ x a b, root x = Sym2.mk a b →
      size x = 1 + weight size a + weight size b)
    (input : Disconnected T) :
    ∃ a b : Forest T, pack size root input = Sym2.mk a b ∧
      weight size b < weight size a ∧ ∃ x ∈ a, weight size b < size x := by
  let s := chooseSplit size root input
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero s.nonempty
  have hsize' := hsize _ _ _ s.root_eq
  have hl := s.least x hx
  have hw := size_le_weight size hx
  refine ⟨s.light + s.rest, s.heavy, rfl, ?_, x, ?_, by omega⟩
  · rw [weight_add]
    omega
  · exact Multiset.mem_add.mpr (Or.inr hx)

theorem pair_not_in_range_of_uniform_size {T : Type*} (size : T → ℕ)
    (root : T → RootForests T)
    (hsize : ∀ x a b, root x = Sym2.mk a b →
      size x = 1 + weight size a + weight size b)
    (a b : Forest T) (w : ℕ)
    (ha : w ≤ weight size a) (hb : w ≤ weight size b)
    (haa : ∀ x ∈ a, size x ≤ w) (hbb : ∀ x ∈ b, size x ≤ w) :
    Sym2.mk a b ∉ Set.range (pack size root) := by
  rintro ⟨input, heq⟩
  obtain ⟨p, q, hpq, _, x, hx, hw⟩ := large_side size root hsize input
  have same := (Sym2.mk_eq_mk_iff (p := (p, q)) (q := (a, b))).mp (hpq.symm.trans heq)
  rcases same with h | h
  · cases h
    exact (not_lt_of_ge ((haa x hx).trans hb)) hw
  · cases h
    exact (not_lt_of_ge ((hbb x hx).trans ha)) hw

end KimParkInjection
