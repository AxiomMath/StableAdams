module

public import StableAdams.Topology.CWComplex.Classical.AdjunctionSpace
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import StableAdams.Topology.CWComplex.Classical.Cylinder
public import StableAdams.Topology.CWComplex.Classical.ReducedMappingCylinder.Comparison
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The CW structure of the reduced mapping cylinder `M_f`

For `B = S` a CW complex in a Hausdorff space `X`, `A = E` a subcomplex (read as the subspace
`{s : S | s ∈ E}`), `C = T` a CW complex in a Hausdorff space `Y`, a zero-cell
basepoint `a₀` of `A` (`a₀ ∈ openCell 0 j₀`) and a based cellular map `f : A → C`, the actual
reduced mapping cylinder `M_f = Cyl a₀ f` is a Hausdorff CW complex (`cylCW`,
`t2Space_cyl`): it is the adjunction space `C ∪_φ (A × I)` of the product-cell CW complex
`A × I` (`StableAdams.ArithmeticFractureSquare.CWCylinder`) along the cellular map `φ` from the subcomplex
`L = A × {1} ∪ {a₀} × I` (`φ (a, 1) = f a`, `φ (a₀, t) = c₀`), so its cells are the cells of `C`
and the prisms `e × {0}`, `e × (0, 1)` of `A × I` outside `L` (`ReducedCylinderCWStructure.AdjCW.cwComplex`).

* the incoming copy of `A` (`range inc0`) is a subcomplex (`subA`, `coe_subA`);
* if the only zero-cell of `A` and of `C` is the basepoint and all other cells have dimension
  `≥ k`, every cell of `M_f` not contained in the copy of `A` has dimension `≥ k`
  (`relative_cells_ge`).

Hausdorffness: `M_f` injects continuously into the ordinary pushout `(A × I) ⊔_L C`, which is
Hausdorff because `L ⊆ A × I` is a closed HEP subcomplex
(`StableAdams.ArithmeticFractureSquare.NDR.Pushout.t2Space_pushout`).
-/

open scoped unitInterval
open Topology Set Metric

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.CylCW

open Topology.RelCWComplex StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CWCylinder StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison.RedCyl StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison.RedCyl.Cyl

variable {X : Type u} [TopologicalSpace X] [T2Space X] {S : Set X} [CWComplex S]
  {E : Subcomplex S}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] {T : Set Y} [CWComplex T]

variable (E) in
/-- The subcomplex `A = E`, as a subspace of `S`. -/
abbrev ASub : Set S := {s : S | (s : X) ∈ (E : Set X)}

variable (E) in
/-- `A × I ⊆ X × I`, with its product-cell CW structure. -/
abbrev KSet : Set (X × I) := (E : Set X) ×ˢ (univ : Set I)

variable (a₀ : ASub E) (f : C(ASub E, T))

/-- The basepoint in `X`. -/
abbrev aX : X := ((a₀ : S) : X)

open Classical in
/-- Reading a point of `X` in `A` (the basepoint off `E`). -/
def toA (x : X) : ASub E := if h : x ∈ (E : Set X) then ⟨⟨x, E.subset_complex h⟩, h⟩ else a₀

lemma toA_val {x : X} (h : x ∈ (E : Set X)) : ((toA a₀ x : S) : X) = x := by
  simp only [toA, dite_eq_left h]

lemma toA_coe (a : ASub E) : toA a₀ ((a : S) : X) = a := by
  apply Subtype.ext; apply Subtype.ext
  exact toA_val a₀ a.2

lemma continuousOn_toA : ContinuousOn (toA a₀) (E : Set X) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (E : Set X).domRestrict (toA a₀) = fun x => ⟨⟨x.1, E.subset_complex x.2⟩, x.2⟩ := by
    funext x
    exact dite_eq_left x.2
  rw [this]
  exact Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

/-- The gluing map `φ (x, t) = f x` (`= c₀` on `{a₀} × I`). -/
def φ (p : X × I) : Y := ((f (toA a₀ p.1) : T) : Y)

/-- `A × I → M_f`. -/
def πK (p : X × I) : Cyl a₀ f := inCyl a₀ f (toA a₀ p.1, p.2)

open Classical in
/-- `C → M_f`. -/
def πC (y : Y) : Cyl a₀ f := if h : y ∈ T then inC a₀ f ⟨y, h⟩ else inC a₀ f (f a₀)

lemma πC_mem {y : Y} (h : y ∈ T) : πC a₀ f y = inC a₀ f ⟨y, h⟩ := dite_eq_left h

/-! ### Comparison with the ordinary pushout -/

/-- `L` inside `A × I`. -/
def LCyl : Set (ASub E × I) := {p | p.2 = 1 ∨ p.1 = a₀}

/-- The gluing map `L → C`. -/
def gl : C(LCyl a₀, T) :=
  ⟨fun p => f p.1.1, f.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩

/-- The ordinary pushout `(A × I) ⊔_L C`. -/
abbrev PO := Pushout (gl a₀ f)

/-- `M_f → (A × I) ⊔_L C`. -/
def toP : Cyl a₀ f → PO a₀ f :=
  Cyl.desc (Pushout.inX (gl a₀ f)) (Pushout.inB (gl a₀ f))
    (fun a => Pushout.inB_eq_inX ⟨(a, 1), Or.inl rfl⟩)
    (fun t => Pushout.inB_eq_inX ⟨(a₀, t), Or.inr rfl⟩)

/-- `(A × I) ⊔_L C → M_f`. -/
def ofP : PO a₀ f → Cyl a₀ f :=
  Pushout.desc (inCyl a₀ f) (inC a₀ f) (by
    rintro ⟨⟨a, t⟩, h | h⟩
    · change t = 1 at h
      subst h
      exact inCyl_one a
    · change a = a₀ at h
      subst h
      exact inCyl_base t)

lemma ofP_toP (m : Cyl a₀ f) : ofP a₀ f (toP a₀ f m) = m := by
  induction m using Cyl.ind with
  | hC c => rfl
  | hA p => rfl

lemma toP_injective : Function.Injective (toP a₀ f) :=
  Function.LeftInverse.injective (ofP_toP a₀ f)

lemma continuous_toP : Continuous (toP a₀ f) :=
  Cyl.continuous_of (Pushout.inX (gl a₀ f)).continuous (Pushout.inB (gl a₀ f)).continuous

lemma toP_inC (c : T) : toP a₀ f (inC a₀ f c) = Pushout.inX (gl a₀ f) c := rfl

lemma toP_inCyl (p : ASub E × I) : toP a₀ f (inCyl a₀ f p) = Pushout.inB (gl a₀ f) p := rfl

lemma inC_injective : Function.Injective (inC a₀ f) := fun c c' h => by
  have := congrArg (toP a₀ f) h
  rw [toP_inC, toP_inC] at this
  exact Pushout.inX_injective this

lemma inCyl_eq_of_notMem {p p' : ASub E × I} (hp : p ∉ LCyl a₀)
    (h : inCyl a₀ f p' = inCyl a₀ f p) : p' = p := by
  have := congrArg (toP a₀ f) h
  rw [toP_inCyl, toP_inCyl] at this
  exact (Pushout.eq_of_inB_eq hp this.symm).symm

lemma inCyl_ne_inC {p : ASub E × I} (hp : p ∉ LCyl a₀) (c : T) : inCyl a₀ f p ≠ inC a₀ f c := by
  intro h
  have := congrArg (toP a₀ f) h
  rw [toP_inCyl, toP_inC] at this
  exact hp (Pushout.inB_eq_inX_iff.1 this).1

/-! ### The subcomplex `L = A × {1} ∪ {a₀} × I` -/

variable (j₀ : cell (E : Set X) 0) (hj₀ : aX a₀ ∈ openCell (C := (E : Set X)) 0 j₀)

include hj₀ in
lemma openCell_j₀ : openCell (C := (E : Set X)) 0 j₀ = {aX a₀} := by
  rw [openCell_zero_eq_singleton] at hj₀ ⊢
  rw [mem_singleton_iff.1 hj₀]

include hj₀ in
lemma closedCell_j₀ : closedCell (C := (E : Set X)) 0 j₀ = {aX a₀} := by
  rw [closedCell_zero_eq_singleton, ← openCell_zero_eq_singleton, openCell_j₀ a₀ j₀ hj₀]

/-- `A × {1} ∪ {a₀} × I`. -/
def LSet : Set (X × I) := (E : Set X) ×ˢ {1} ∪ {aX a₀} ×ˢ univ

/-- **`L = A × {1} ∪ {a₀} × I`**, a subcomplex of `A × I` (the cells `e × {1}` and the cells on
the zero-cell `a₀`). -/
def LSub : Subcomplex (KSet E) :=
  prodSubcomplex (E : Set X) (fun e k => k = some true ∨ e = ⟨0, j₀⟩) (LSet a₀)
    (fun ⟨x, t⟩ => by
      simp only [LSet, mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true]
      constructor
      · rintro (⟨hx, rfl⟩ | rfl)
        · obtain ⟨e, he⟩ := (mem_complex_iff x).1 hx
          exact ⟨e, some true, Or.inl rfl, he, rfl⟩
        · obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_kindSet ▸ mem_univ t)
          exact ⟨⟨0, j₀⟩, k, Or.inr rfl, hj₀, hk⟩
      · rintro ⟨e, k, (rfl | rfl), hx, ht⟩
        · exact Or.inl ⟨openCell_subset_complex _ _ hx, ht⟩
        · right
          have := hx
          rw [show (⟨0, j₀⟩ : Σ m, cell (E : Set X) m).2 = j₀ from rfl, openCell_j₀ a₀ j₀ hj₀]
            at this
          exact this)
    (by
      rintro e k (rfl | rfl)
      · rintro p ⟨hp1, hp2⟩
        exact Or.inl ⟨closedCell_subset_complex _ _ hp1, hp2⟩
      · rintro p ⟨hp1, -⟩
        right
        have : p.1 ∈ closedCell (C := (E : Set X)) 0 j₀ := hp1
        rw [closedCell_j₀ a₀ j₀ hj₀] at this
        exact ⟨this, mem_univ _⟩)

lemma coe_LSub : (LSub a₀ j₀ hj₀ : Set (X × I)) = LSet a₀ := rfl

lemma mem_LSub_I {n : ℕ} (c : ProdCell (E : Set X) n) :
    c ∈ (LSub a₀ j₀ hj₀).I n ↔ kind c = some true ∨ base c = ⟨0, j₀⟩ := Iff.rfl

lemma base_fst_of_kind {n : ℕ} {c : ProdCell (E : Set X) n} {b : Bool} (h : kind c = some b) :
    (base c).1 = n := by
  rcases c with ⟨j, b'⟩ | e
  · rfl
  · cases n with
    | zero => exact (e : PEmpty).elim
    | succ d => exact absurd h (by simp [kind])

/-! ### The gluing data -/

variable (hf : ∀ (n : ℕ) (a : ASub E), ((a : S) : X) ∈ (skeleton (E : Set X) n : Set X) →
  ((f a : T) : Y) ∈ (skeleton T n : Set Y))

include hf in
/-- **`φ` is cellular on `L`.** -/
theorem isCellularOn : AdjCW.IsCellularOn (LSub a₀ j₀ hj₀) (φ a₀ f) T := by
  intro n j hj p hp
  rw [closedCell_prod] at hp
  rcases (mem_LSub_I a₀ j₀ hj₀ j).1 hj with hk | hb
  · have hn := base_fst_of_kind hk
    have hx : p.1 ∈ (E : Set X) := closedCell_subset_complex _ _ hp.1
    have hsk := closedCell_subset_skeleton (C := (E : Set X)) _ _ hp.1
    rw [hn] at hsk
    change ((f (toA a₀ p.1) : T) : Y) ∈ _
    apply hf n
    rw [toA_val a₀ hx]
    exact hsk
  · rw [hb] at hp
    have h1 : p.1 ∈ closedCell (C := (E : Set X)) 0 j₀ := hp.1
    rw [closedCell_j₀ a₀ j₀ hj₀, mem_singleton_iff] at h1
    change ((f (toA a₀ p.1) : T) : Y) ∈ _
    rw [h1, toA_coe]
    have h0 := hf 0 a₀ (openCell_subset_skeleton (C := (E : Set X)) 0 j₀ hj₀)
    exact skeleton_mono (C := T) (by exact_mod_cast Nat.zero_le n) h0

/-! ### `A × I ≅ K` and the closed HEP of `L` -/

/-- `K = E × I` as a subspace of `X × I` is `A × I`. -/
def eK : (KSet E) ≃ₜ ASub E × I where
  toFun k := (⟨⟨k.1.1, E.subset_complex k.2.1⟩, k.2.1⟩, k.1.2)
  invFun p := ⟨(((p.1 : S) : X), p.2), ⟨p.1.2, mem_univ _⟩⟩
  left_inv k := rfl
  right_inv p := rfl
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_fst.comp continuous_subtype_val) _) _) (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_snd) _
    exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)

include hj₀ in
lemma isClosedHEP_LCyl : IsClosedHEP.{u} (LCyl a₀) := by
  refine CWHEP.isClosedHEP_of_homeomorph (eK (E := E))
    (T := {k : KSet E | (k : X × I) ∈ (LSub a₀ j₀ hj₀ : Set (X × I))}) ?_
    (CWHEP.isClosedHEP_subcomplex (LSub a₀ j₀ hj₀))
  ext ⟨⟨x, t⟩, hx, ht⟩
  change (t = 1 ∨ (⟨⟨x, E.subset_complex hx⟩, hx⟩ : ASub E) = a₀) ↔ (x, t) ∈ LSet a₀
  simp only [LSet, mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (congrArg (fun a : ASub E => ((a : S) : X)) h)
  · rintro (⟨-, h⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Subtype.ext (Subtype.ext h))

include hj₀ in
/-- **`M_f` is Hausdorff.** -/
theorem t2Space_cyl : T2Space (Cyl a₀ f) := by
  haveI : T2Space (PO a₀ f) := Pushout.t2Space_pushout (isClosedHEP_LCyl a₀ j₀ hj₀)
  exact T2Space.of_injective_continuous (toP_injective a₀ f) (continuous_toP a₀ f)

/-! ### The adjunction presentation -/

lemma mem_K (p : ASub E × I) : (((p.1 : S) : X), p.2) ∈ KSet E := ⟨p.1.2, mem_univ _⟩

lemma πK_mk (p : ASub E × I) : πK a₀ f (((p.1 : S) : X), p.2) = inCyl a₀ f p := by
  simp only [πK, toA_coe]

lemma notMem_LCyl {p : X × I} (hp : p ∈ KSet E \ LSet a₀) : (toA a₀ p.1, p.2) ∉ LCyl a₀ := by
  obtain ⟨⟨hx, -⟩, hL⟩ := hp
  rintro (h | h)
  · exact hL (Or.inl ⟨hx, h⟩)
  · have := congrArg (fun a : ASub E => ((a : S) : X)) h
    simp only [toA_val a₀ hx] at this
    exact hL (Or.inr ⟨this, mem_univ _⟩)

theorem isAdjunction :
    AdjCW.IsAdjunction (Cs := T) (LSub a₀ j₀ hj₀) (φ a₀ f) (πK a₀ f) (πC a₀ f) where
  contK := (inCyl a₀ f).continuous.comp_continuousOn
    (((continuousOn_toA a₀).comp continuousOn_fst fun p (hp : p ∈ KSet E) => hp.1).prodMk
      continuousOn_snd)
  contC := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : T.domRestrict (πC a₀ f) = fun y => inC a₀ f ⟨y.1, y.2⟩ := by
      funext y; exact πC_mem a₀ f y.2
    rw [this]
    exact (inC a₀ f).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  contφ := ((continuous_subtype_val.comp f.continuous).comp_continuousOn
    ((continuousOn_toA a₀).comp continuousOn_fst fun p (hp : p ∈ KSet E) => hp.1)).mono
      (LSub a₀ j₀ hj₀).subset_complex
  mapsφ := fun p _ => (f (toA a₀ p.1)).2
  glue := by
    rintro ⟨x, t⟩ (⟨hx, ht⟩ | ⟨hx, -⟩)
    · change t = 1 at ht
      subst ht
      change inCyl a₀ f (toA a₀ x, 1) = πC a₀ f ((f (toA a₀ x) : T) : Y)
      rw [inCyl_one, πC_mem a₀ f (f (toA a₀ x)).2]
    · change x = aX a₀ at hx
      subst hx
      change inCyl a₀ f (toA a₀ (aX a₀), t) = πC a₀ f ((f (toA a₀ (aX a₀)) : T) : Y)
      rw [toA_coe, inCyl_base, πC_mem a₀ f (f a₀).2]
  injC := by
    intro y hy y' hy' h
    rw [πC_mem a₀ f hy, πC_mem a₀ f hy'] at h
    exact congrArg Subtype.val (inC_injective a₀ f h)
  injK := by
    intro p hp p' hp' h
    have h' := inCyl_eq_of_notMem a₀ f (notMem_LCyl a₀ hp') h
    have h1 := congrArg (fun q : ASub E × I => ((q.1 : S) : X)) h'
    simp only [toA_val a₀ hp.1.1, toA_val a₀ hp'.1.1] at h1
    have h2 : p.2 = p'.2 := (Prod.ext_iff.1 h').2
    exact Prod.ext h1 h2
  disj := by
    intro p hp y hy h
    rw [πC_mem a₀ f hy] at h
    exact inCyl_ne_inC a₀ f (notMem_LCyl a₀ hp) _ h
  cover := by
    intro q
    induction q using Cyl.ind with
    | hC c => exact Or.inr ⟨c.1, c.2, πC_mem a₀ f c.2⟩
    | hA p => exact Or.inl ⟨_, mem_K p, πK_mk a₀ f p⟩
  closed := by
    intro F hK hC
    rw [← Cyl.isQuotientMap_mk.isClosed_preimage, isClosed_sum_iff]
    constructor
    · have : Sum.inl ⁻¹' (Cyl.mk ⁻¹' F) = Subtype.val ⁻¹' (πC a₀ f ⁻¹' F ∩ T) := by
        ext c
        change inC a₀ f c ∈ F ↔ πC a₀ f c.1 ∈ F ∧ c.1 ∈ T
        rw [πC_mem a₀ f c.2]
        exact ⟨fun h => ⟨h, c.2⟩, fun h => h.1⟩
      rw [this]
      exact hC.preimage continuous_subtype_val
    · let ι : ASub E × I → X × I := fun p => (((p.1 : S) : X), p.2)
      have hι : Continuous ι :=
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd
      have : Sum.inr ⁻¹' (Cyl.mk ⁻¹' F) = ι ⁻¹' (πK a₀ f ⁻¹' F ∩ KSet E) := by
        ext p
        change inCyl a₀ f p ∈ F ↔ πK a₀ f (ι p) ∈ F ∧ ι p ∈ KSet E
        rw [πK_mk]
        exact ⟨fun h => ⟨h, mem_K p⟩, fun h => h.1⟩
      rw [this]
      exact hK.preimage hι

/-! ### The CW structure on `M_f` -/

/-- **The CW structure on the reduced mapping cylinder `M_f`**: the cells of `C`, the cells
`e × {0}` of `A` at height zero, and the prisms `e × (0, 1)` on the non-basepoint cells of `A`. -/
@[instance_reducible]
def cylCW : CWComplex (univ : Set (Cyl a₀ f)) :=
  AdjCW.cwComplex (isAdjunction a₀ f j₀ hj₀) (isCellularOn a₀ f j₀ hj₀ hf)

/-! ### The copy of `A` is a subcomplex -/

variable (i₀ : cell T 0) (hi₀ : ((f a₀ : T) : Y) ∈ openCell (C := T) 0 i₀)

/-- The point subcomplex `{c₀}` of `T`. -/
def ptT : Subcomplex T :=
  CWComplex.Subcomplex.mk' T {((f a₀ : T) : Y)}
    (fun n => {j | n = 0 ∧ ((f a₀ : T) : Y) ∈ openCell n j})
    (by
      rintro n ⟨j, rfl, hj⟩ y hy
      rw [closedCell_zero_eq_singleton, mem_singleton_iff] at hy
      have hj' := hj
      rw [openCell_zero_eq_singleton, mem_singleton_iff] at hj'
      exact hy.trans hj'.symm)
    (by
      ext y
      simp only [mem_iUnion, mem_singleton_iff]
      constructor
      · rintro ⟨n, ⟨j, rfl, hj⟩, hy⟩
        rw [openCell_zero_eq_singleton, mem_singleton_iff] at hy
        have hj' := hj
        rw [openCell_zero_eq_singleton, mem_singleton_iff] at hj'
        exact hy.trans hj'.symm
      · rintro rfl
        exact ⟨0, ⟨i₀, rfl, hi₀⟩, hi₀⟩)

lemma coe_ptT : (ptT a₀ f i₀ hi₀ : Set Y) = {((f a₀ : T) : Y)} := rfl

/-- **The incoming copy of `A` (height zero) is a subcomplex of `M_f`.** -/
def subA : letI := cylCW a₀ f j₀ hj₀ hf; Subcomplex (univ : Set (Cyl a₀ f)) :=
  haveI := t2Space_cyl a₀ f j₀ hj₀
  AdjCW.imageSubcomplex (isAdjunction a₀ f j₀ hj₀) (isCellularOn a₀ f j₀ hj₀ hf)
    (bottomSubcomplex (E : Set X)) (ptT a₀ f i₀ hi₀) (by
      rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hL⟩
      change t = 0 at ht
      subst ht
      rcases hL with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd (congrArg Subtype.val (h : (0 : I) = 1)) (by norm_num)
      · change x = aX a₀ at h
        subst h
        change ((f (toA a₀ (aX a₀)) : T) : Y) ∈ ({((f a₀ : T) : Y)} : Set Y)
        rw [toA_coe]
        rfl)

lemma coe_subA : letI := cylCW a₀ f j₀ hj₀ hf
    (subA a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Cyl a₀ f)) = range (inc0 a₀ f) := by
  letI := cylCW a₀ f j₀ hj₀ hf
  haveI := t2Space_cyl a₀ f j₀ hj₀
  change πK a₀ f '' ((E : Set X) ×ˢ {0}) ∪ πC a₀ f '' {((f a₀ : T) : Y)} = _
  apply Subset.antisymm
  · rintro _ (⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ | ⟨y, hy, rfl⟩)
    · change t = 0 at ht
      subst ht
      exact ⟨toA a₀ x, rfl⟩
    · rw [mem_singleton_iff] at hy
      subst hy
      rw [πC_mem a₀ f (f a₀).2]
      exact ⟨a₀, inCyl_base 0⟩
  · rintro _ ⟨a, rfl⟩
    refine Or.inl ⟨(((a : S) : X), 0), ⟨a.2, rfl⟩, ?_⟩
    exact πK_mk a₀ f (a, 0)

/-! ### The relative cell-dimension bound -/

/-- **Relative cells of `(M_f, A)`**: if the only zero-cell of `A` and of `C` is the basepoint
and all their other cells have dimension `≥ k`, then every cell of `M_f` whose open cell is not
contained in the incoming copy of `A` has dimension `≥ k`. -/
theorem relative_cells_ge (k : ℕ)
    (hA0 : ∀ j : cell (E : Set X) 0, openCell (C := (E : Set X)) 0 j = {aX a₀})
    (hAk : ∀ (n : ℕ) (j : cell (E : Set X) n), n ≠ 0 → k ≤ n)
    (hC0 : ∀ j : cell T 0, openCell (C := T) 0 j = {((f a₀ : T) : Y)})
    (hCk : ∀ (n : ℕ) (j : cell T n), n ≠ 0 → k ≤ n) :
    letI := cylCW a₀ f j₀ hj₀ hf
    ∀ (n : ℕ) (c : cell (univ : Set (Cyl a₀ f)) n),
      ¬ openCell n c ⊆ (subA a₀ f j₀ hj₀ hf i₀ hi₀ : Set (Cyl a₀ f)) → k ≤ n := by
  letI := cylCW a₀ f j₀ hj₀ hf
  intro n c hc
  rw [coe_subA] at hc
  rcases c with c | ⟨c, hcL⟩
  · by_cases hn : n = 0
    · subst hn
      exfalso
      apply hc
      change AdjCW.qmap (isAdjunction a₀ f j₀ hj₀) 0 (.inl c) '' ball 0 1 ⊆ _
      rw [AdjCW.qmap_image_inl, show map 0 c '' ball 0 1 = openCell (C := T) 0 c from rfl, hC0 c,
        image_singleton, singleton_subset_iff, πC_mem a₀ f (f a₀).2]
      exact ⟨a₀, inCyl_base 0⟩
    · exact hCk n c hn
  · rcases c with ⟨e, b⟩ | e
    · cases b
      · exfalso
        apply hc
        change AdjCW.qmap (isAdjunction a₀ f j₀ hj₀) n (.inr ⟨.inl (e, false), hcL⟩) '' ball 0 1
          ⊆ _
        rw [AdjCW.qmap_image_inr]
        rintro _ ⟨p, hp, rfl⟩
        have hp' : p ∈ openCell (C := (E : Set X)) n e ×ˢ {endpt false} := by
          rw [← openCell_prod_inl]; exact hp
        obtain ⟨hx, ht⟩ := hp'
        refine ⟨toA a₀ p.1, ?_⟩
        change inCyl a₀ f (toA a₀ p.1, 0) = inCyl a₀ f (toA a₀ p.1, p.2)
        rw [show p.2 = 0 from ht]
      · exact absurd (Or.inl rfl) hcL
    · cases n with
      | zero => exact (e : PEmpty).elim
      | succ d =>
        by_cases hd : d = 0
        · subst hd
          exfalso
          have he : e = j₀ :=
            openCell_zero_injective (C := (E : Set X)) ((hA0 e).trans (hA0 j₀).symm)
          exact hcL (Or.inr (by subst he; rfl))
        · exact (hAk d e hd).trans (Nat.le_succ d)

end StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.CylCW
