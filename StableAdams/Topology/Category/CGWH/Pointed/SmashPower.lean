module

public import StableAdams.CategoryTheory.FiniteBijection.Basic
public import Mathlib.Basic.Finite.Sum
public import StableAdams.Topology.Category.CGWH.Pointed.Monoidal
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# Smash powers of a pointed CGWH space

For a pointed CGWH space `X` and a finite type `ι`, the smash power `X^∧ι` is the quotient of the
compact-test `k`-space `k((ι → X) × S⁰_flag)` (`S⁰_flag = ULift Bool`, discrete) collapsing the closed
set `W` of points whose flag is `false` or which have a basepoint coordinate. For `ι` nonempty this is
the fat-wedge quotient `X^ι / W` (the flag-`false` copy is collapsed onto `W`); for `ι = ∅` it is
`S⁰`. Bijections act by permuting coordinates and block concatenation gives
`X^∧ι ∧ X^∧κ → X^∧(ι ⊕ κ)`. On the finite-bijection groupoid this is a lax braided monoidal functor
`smashPowFunctor X : FiniteBijection ⥤ PtCGWH`, mirroring `PointedSSet.smashPowFunctor`.
-/

open CategoryTheory MonoidalCategory Limits Topology TopologicalSpace StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.SectionedFibrationClassification.TopSp

open PtCGWH StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

/-- The flag `S⁰ = {false, true}`, `true` the non-basepoint. -/
abbrev Flag : Type u := ULift.{u} Bool

section Pow

variable (X : PtCGWH.{u}) (ι κ : Type) [Finite ι] [Finite κ]

/-- The space `k((ι → X) × S⁰)`. -/
abbrev PowP : Type u := kify.{u} ((ι → X) × Flag.{u})

/-- The identity `PowP X ι ≃ (ι → X) × S⁰`. -/
def pe : PowP X ι ≃ (ι → X) × Flag.{u} := WithGeneratedByTopology.equiv (X := tests.{u})

theorem continuous_pe : Continuous (pe X ι) :=
  WithGeneratedByTopology.continuous_equiv (X := tests.{u}) (Y := (ι → X) × Flag.{u})

variable {X ι} in
theorem continuous_pe_symm {W : Type*} [TopologicalSpace W] [IsGeneratedBy tests.{u} W]
    {g : W → (ι → X) × Flag.{u}} (hg : Continuous g) : Continuous ((pe X ι).symm ∘ g) :=
  continuous_symm_comp (Y := (ι → X) × Flag.{u}) hg

/-- The collapsed set: flag `false` or some basepoint coordinate. -/
def powW : Set (PowP X ι) :=
  {p | (pe X ι p).2.down = false ∨ ∃ i, (pe X ι p).1 i = X.pt}

theorem isClosed_powW : IsClosed (powW X ι) := by
  have := X.wh.t1Space
  have h : powW X ι = ((fun p => (pe X ι p).2) ⁻¹' {⟨false⟩}) ∪
      ⋃ i, (fun p => (pe X ι p).1 i) ⁻¹' {X.pt} := by
    ext p
    simp only [powW, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_iUnion]
    constructor
    · rintro (h | h)
      · exact Or.inl (ULift.ext h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (congrArg ULift.down h)
      · exact Or.inr h
  rw [h]
  refine IsClosed.union ((isClosed_discrete _).preimage
    (continuous_snd.comp (continuous_pe X ι))) (isClosed_iUnion_of_finite fun i => ?_)
  exact isClosed_singleton.preimage
    ((continuous_apply (A := fun _ : ι => (X : Type u)) i).comp
      (continuous_fst.comp (continuous_pe X ι)))

theorem isWeakHausdorff_powP : IsWeakHausdorff (PowP X ι) :=
  isWeakHausdorff_kify ((isWeakHausdorff_pi₀ (fun _ : ι => (X : Type u)) fun _ => X.wh).prod
    isWeakHausdorff_of_t2)

/-- The smash power carrier `PowP / W`. -/
abbrev PowT : Type u := Collapse (powW X ι)

instance : UCompactlyGeneratedSpace.{u} (PowT X ι) := ucg_collapse

/-- **The smash power** `X^∧ι`. -/
def powObj : PtCGWH.{u} :=
  PtCGWH.of (PowT X ι) (isWeakHausdorff_collapse (isWeakHausdorff_powP X ι) (isClosed_powW X ι))
    (Quot.mk _ ((pe X ι).symm (fun _ => X.pt, ⟨false⟩)))

/-- The quotient map `PowP → X^∧ι`. -/
def powQ : C(PowP X ι, powObj X ι) := ⟨Quot.mk _, continuous_quot_mk⟩

theorem isQuotientMap_powQ : IsQuotientMap (powQ X ι) := isQuotientMap_quot_mk

variable {X ι κ}

/-- The class `x₁ ∧ ⋯ ∧ x_ι` of a family. -/
def powMk (x : ι → X) : powObj X ι := Quot.mk _ ((pe X ι).symm (x, ⟨true⟩))

theorem powQ_mem {p : PowP X ι} (hp : p ∈ powW X ι) : powQ X ι p = (powObj X ι).pt :=
  Quot.sound ⟨hp, Or.inl rfl⟩

theorem powQ_flag_false (x : ι → X) : powQ X ι ((pe X ι).symm (x, ⟨false⟩)) = (powObj X ι).pt :=
  powQ_mem (Or.inl rfl)

theorem powMk_eq_pt {x : ι → X} (h : ∃ i, x i = X.pt) : powMk x = (powObj X ι).pt :=
  powQ_mem (Or.inr h)

theorem powQ_true (x : ι → X) : powQ X ι ((pe X ι).symm (x, ⟨true⟩)) = powMk x := rfl

@[elab_as_elim]
theorem pow_ind {P : powObj X ι → Prop} (hpt : P (powObj X ι).pt) (hmk : ∀ x, P (powMk x))
    (z : powObj X ι) : P z := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨⟨x, ⟨b⟩⟩, rfl⟩ := (pe X ι).symm.surjective p
    cases b
    · change P (powQ X ι _)
      rw [powQ_flag_false]
      exact hpt
    · exact hmk x

/-- The flag multiplication `Z × S⁰ → Z`, `(z, true) ↦ z`, `(z, false) ↦ *`. -/
def flagMul (Z : PtCGWH.{u}) (z : Z) (b : Flag.{u}) : Z := if b.down then z else Z.pt

theorem continuous_flagMul (Z : PtCGWH.{u}) :
    Continuous fun q : Prod (Z : Type u) Flag.{u} => flagMul Z q.1 q.2 :=
  continuous_prod_of_discrete_right.2 fun b => by
    rcases b with ⟨b⟩
    cases b
    · exact continuous_const
    · exact continuous_id

/-- The family of a point of `PowP`. -/
def famOf (p : PowP X ι) : kify.{u} (ι → X) :=
  WithGeneratedByTopology.equiv.symm (pe X ι p).1

theorem continuous_famOf : Continuous (famOf (X := X) (ι := ι)) :=
  continuous_symm_comp (Y := ι → X) (continuous_fst.comp (continuous_pe X ι))

/-- Pointed maps out of `X^∧ι` from maps out of `k(ι → X)` vanishing on the fat wedge. -/
def powLift {Z : PtCGWH.{u}} (g : (ι → X) → Z)
    (hg : Continuous fun y : kify.{u} (ι → X) => g (WithGeneratedByTopology.equiv y))
    (h0 : ∀ x, (∃ i, x i = X.pt) → g x = Z.pt) : powObj X ι ⟶ Z :=
  homMk ⟨Quot.lift (fun p => flagMul Z (g (pe X ι p).1) (pe X ι p).2) (by
      have key : ∀ p ∈ powW X ι, flagMul Z (g (pe X ι p).1) (pe X ι p).2 = Z.pt := by
        rintro p (h | h)
        · simp [flagMul, h]
        · simp [flagMul, h0 _ h]
      exact fun p q h => (key p h.1).trans (key q h.2).symm),
    continuous_quot_lift _ ((continuous_flagMul Z).comp
      ((hg.comp continuous_famOf).prodMk (continuous_snd.comp (continuous_pe X ι))))⟩
    rfl

@[simp] theorem powLift_mk {Z : PtCGWH.{u}} (g : (ι → X) → Z) (hg) (h0) (x : ι → X) :
    powLift g hg h0 (powMk x) = g x := by
  simp [powLift, powMk, flagMul, pe]
  rfl

theorem pow_hom_ext {Z : PtCGWH.{u}} {f g : powObj X ι ⟶ Z} (h : ∀ x, f (powMk x) = g (powMk x)) :
    f = g :=
  hom_ext fun z => pow_ind (P := fun z => f z = g z) ((map_pt' f).trans (map_pt' g).symm) h z

theorem pow_hom_ext2 {Z : PtCGWH.{u}} {f g : smash (powObj X ι) (powObj X κ) ⟶ Z}
    (h : ∀ x y, f (sm (powMk x) (powMk y)) = g (sm (powMk x) (powMk y))) : f = g := by
  refine hom_ext2 fun a b => ?_
  induction a using pow_ind with
  | hpt => rw [mk_pt_left, map_pt', map_pt']
  | hmk x =>
    induction b using pow_ind with
    | hpt => rw [mk_pt_right, map_pt', map_pt']
    | hmk y => exact h x y

theorem pow_hom_ext3L {ι₃ : Type} [Finite ι₃] {Z : PtCGWH.{u}}
    {f g : smash (smash (powObj X ι) (powObj X κ)) (powObj X ι₃) ⟶ Z}
    (h : ∀ x y z, f (sm (sm (powMk x) (powMk y)) (powMk z)) =
      g (sm (sm (powMk x) (powMk y)) (powMk z))) : f = g := by
  refine hom_ext3L fun a b c => ?_
  induction a using pow_ind with
  | hpt => rw [mk_pt_left, mk_pt_left, map_pt', map_pt']
  | hmk x =>
    induction b using pow_ind with
    | hpt => rw [mk_pt_right, mk_pt_left, map_pt', map_pt']
    | hmk y =>
      induction c using pow_ind with
      | hpt => rw [mk_pt_right, map_pt', map_pt']
      | hmk z => exact h x y z

theorem unit_pow_hom_ext {Z : PtCGWH.{u}} {f g : smash sphereZero (powObj X ι) ⟶ Z}
    (h : ∀ x, f (sm one (powMk x)) = g (sm one (powMk x))) : f = g := by
  refine hom_ext2 fun s a => ?_
  rcases sphereZero_cases s with rfl | rfl
  · induction a using pow_ind with
    | hpt => rw [mk_pt_right, map_pt', map_pt']
    | hmk x => exact h x
  · rw [mk_pt_left, map_pt', map_pt']

theorem pow_unit_hom_ext {Z : PtCGWH.{u}} {f g : smash (powObj X ι) sphereZero ⟶ Z}
    (h : ∀ x, f (sm (powMk x) one) = g (sm (powMk x) one)) : f = g := by
  refine hom_ext2 fun a s => ?_
  rcases sphereZero_cases s with rfl | rfl
  · induction a using pow_ind with
    | hpt => rw [mk_pt_left, map_pt', map_pt']
    | hmk x => exact h x
  · rw [mk_pt_right, map_pt', map_pt']

/-- Continuity of `powMk` out of `k(ι → X)`. -/
theorem continuous_powMk :
    Continuous fun y : kify.{u} (ι → X) => powMk (X := X) (WithGeneratedByTopology.equiv y) :=
  continuous_quot_mk.comp (continuous_pe_symm
    ((WithGeneratedByTopology.continuous_equiv (X := tests.{u})).prodMk continuous_const))

variable (X) in
/-- Reindexing along a bijection: `(x ∘ e⁻¹)`. -/
def powReindex (e : ι ≃ κ) : powObj X ι ⟶ powObj X κ :=
  powLift (fun x => powMk (x ∘ e.symm))
    (continuous_powMk.comp (continuous_symm_comp (Y := κ → X)
      (continuous_pi fun k => (continuous_apply (A := fun _ : ι => (X : Type u)) (e.symm k)).comp
        (WithGeneratedByTopology.continuous_equiv (X := tests.{u})))))
    (fun x ⟨i, hi⟩ => powMk_eq_pt ⟨e i, by simpa using hi⟩)

@[simp] theorem powReindex_mk (e : ι ≃ κ) (x : ι → X) :
    powReindex X e (powMk x) = powMk (x ∘ e.symm) := powLift_mk _ _ _ _

theorem powMk_eq_comp_symm {f : κ → X} {g : ι → X} (e : ι ≃ κ) (h : ∀ i, f (e i) = g i) :
    powMk f = powMk (g ∘ e.symm) :=
  congrArg powMk ((Equiv.eq_comp_symm e f g).2 (funext h))

end Pow

/-! ### Block concatenation -/

section Append

variable {X : PtCGWH.{u}} {ι κ : Type} [Finite ι] [Finite κ]

/-- Pointed maps out of `X^∧ι ∧ X^∧κ` from maps out of `k(ι → X) ×ₖ k(κ → X)` vanishing on the fat
wedges. -/
def powLift2 {Z : PtCGWH.{u}} (g : (ι → X) → (κ → X) → Z)
    (hg : Continuous fun y : kProd.{u} (kify.{u} (ι → X)) (kify.{u} (κ → X)) =>
      g (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv y).1)
        (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv y).2))
    (h0 : ∀ x y, ((∃ i, x i = X.pt) ∨ ∃ j, y j = X.pt) → g x y = Z.pt) :
    smash (powObj X ι) (powObj X κ) ⟶ Z := by
  let G : PowP X ι → PowP X κ → Z := fun p q =>
    flagMul Z (g (pe X ι p).1 (pe X κ q).1) ⟨(pe X ι p).2.down && (pe X κ q).2.down⟩
  have key : ∀ p q, p ∈ powW X ι ∨ q ∈ powW X κ → G p q = Z.pt := by
    rintro p q ((h | h) | (h | h))
    · simp [G, flagMul, h]
    · simp [G, flagMul, h0 _ _ (Or.inl h)]
    · simp [G, flagMul, h]
    · simp [G, flagMul, h0 _ _ (Or.inr h)]
  let F : kProd.{u} (powObj X ι) (powObj X κ) → Z := fun z =>
    Quot.lift (fun p => Quot.lift (fun q => G p q)
        (fun q q' h => (key p q (Or.inr h.1)).trans (key p q' (Or.inr h.2)).symm)
        (WithGeneratedByTopology.equiv z).2)
      (fun p p' h => by
        induction (WithGeneratedByTopology.equiv z).2 using Quot.ind with
        | mk q => exact (key p q (Or.inl h.1)).trans (key p' q (Or.inl h.2)).symm)
      (WithGeneratedByTopology.equiv z).1
  have hF : Continuous F := by
    have hQ : IsQuotientMap (kProdMap.{u} (powQ X ι) (powQ X κ)) :=
      isQuotientMap_kProdMap (isQuotientMap_powQ X ι) (isQuotientMap_powQ X κ)
    refine hQ.continuous_iff.2 ?_
    change Continuous fun z : kProd.{u} (PowP X ι) (PowP X κ) =>
      G (WithGeneratedByTopology.equiv z).1 (WithGeneratedByTopology.equiv z).2
    have hfam : Continuous fun z : kProd.{u} (PowP X ι) (PowP X κ) =>
        g (WithGeneratedByTopology.equiv (famOf (WithGeneratedByTopology.equiv z).1))
          (WithGeneratedByTopology.equiv (famOf (WithGeneratedByTopology.equiv z).2)) :=
      hg.comp (kProdMap.{u} ⟨_, continuous_famOf⟩ ⟨_, continuous_famOf⟩).continuous
    have hflag : Continuous fun z : kProd.{u} (PowP X ι) (PowP X κ) =>
        (⟨(pe X ι (WithGeneratedByTopology.equiv z).1).2.down &&
          (pe X κ (WithGeneratedByTopology.equiv z).2).2.down⟩ : Flag.{u}) := by
      have h1 : Continuous fun z : kProd.{u} (PowP X ι) (PowP X κ) =>
          ((pe X ι (WithGeneratedByTopology.equiv z).1).2, (pe X κ (WithGeneratedByTopology.equiv z).2).2) :=
        (continuous_snd.comp ((continuous_pe X ι).comp continuous_kProd_fst)).prodMk
          (continuous_snd.comp ((continuous_pe X κ).comp continuous_kProd_snd))
      exact (continuous_of_discreteTopology (f := fun q : Flag.{u} × Flag.{u} =>
        (⟨q.1.down && q.2.down⟩ : Flag.{u}))).comp h1
    exact (continuous_flagMul Z).comp (hfam.prodMk hflag)
  exact desc ⟨F, hF⟩ (by
    rintro a b (rfl | rfl)
    · induction b using Quot.ind with
      | mk q => exact key ((pe X ι).symm (fun _ => X.pt, ⟨false⟩)) q (Or.inl (Or.inl rfl))
    · induction a using Quot.ind with
      | mk p => exact key p ((pe X κ).symm (fun _ => X.pt, ⟨false⟩)) (Or.inr (Or.inl rfl)))

@[simp] theorem powLift2_mk {Z : PtCGWH.{u}} (g : (ι → X) → (κ → X) → Z) (hg) (h0) (x : ι → X)
    (y : κ → X) : powLift2 g hg h0 (sm (powMk x) (powMk y)) = g x y := by
  simp [powLift2, powMk, flagMul, pe, sm]
  rfl

/-- The identity `k(ι → X) ≃ (ι → X)`. -/
abbrev ke (ι : Type) : kify.{u} (ι → X) ≃ (ι → X) := WithGeneratedByTopology.equiv (X := tests.{u})

variable (X ι κ) in
theorem continuous_sumElim2 :
    Continuous fun y : kProd.{u} (kify.{u} (ι → X)) (kify.{u} (κ → X)) =>
      (Sum.elim (ke ι (WithGeneratedByTopology.equiv y).1)
        (ke κ (WithGeneratedByTopology.equiv y).2) : ι ⊕ κ → X) := by
  have h1 : Continuous fun y : kProd.{u} (kify.{u} (ι → X)) (kify.{u} (κ → X)) =>
      ke ι (WithGeneratedByTopology.equiv y).1 :=
    (WithGeneratedByTopology.continuous_equiv (X := tests.{u}) (Y := ι → X)).comp continuous_kProd_fst
  have h2 : Continuous fun y : kProd.{u} (kify.{u} (ι → X)) (kify.{u} (κ → X)) =>
      ke κ (WithGeneratedByTopology.equiv y).2 :=
    (WithGeneratedByTopology.continuous_equiv (X := tests.{u}) (Y := κ → X)).comp continuous_kProd_snd
  refine continuous_pi fun k => ?_
  rcases k with i | j
  · simp only [Sum.elim_inl]
    exact (continuous_apply (A := fun _ : ι => (X : Type u)) i).comp h1
  · simp only [Sum.elim_inr]
    exact (continuous_apply (A := fun _ : κ => (X : Type u)) j).comp h2

variable (X ι κ) in
/-- Block concatenation `X^∧ι ∧ X^∧κ → X^∧(ι ⊕ κ)`. -/
def powAppend : smash (powObj X ι) (powObj X κ) ⟶ powObj X (ι ⊕ κ) :=
  powLift2 (fun x y => powMk (Sum.elim x y))
    (continuous_powMk.comp (continuous_symm_comp (Y := ι ⊕ κ → X) (continuous_sumElim2 X ι κ)))
    (by
      rintro x y (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact powMk_eq_pt ⟨Sum.inl i, hi⟩
      · exact powMk_eq_pt ⟨Sum.inr j, hj⟩)

@[simp] theorem powAppend_mk (x : ι → X) (y : κ → X) :
    powAppend X ι κ (sm (powMk x) (powMk y)) = powMk (Sum.elim x y) := powLift2_mk _ _ _ _ _

variable (X) in
/-- `S⁰ → X^∧∅`, the non-basepoint going to the empty family. -/
def powUnit (ι : Type) [Finite ι] [IsEmpty ι] : 𝟙_ PtCGWH.{u} ⟶ powObj X ι :=
  homMk ⟨fun s : Plus PUnit.{u + 1} => Sum.elim (fun _ => powMk isEmptyElim)
      (fun _ => (powObj X ι).pt) s,
    continuous_of_discreteTopology (α := Plus PUnit.{u + 1})⟩ rfl

@[simp] theorem powUnit_one (ι : Type) [Finite ι] [IsEmpty ι] :
    powUnit X ι one = powMk isEmptyElim := rfl

end Append

/-! ### The lax braided functor `n ↦ X^∧n` -/

section Functor

/-- Index bookkeeping for the finite-bijection groupoid. -/
macro "fbsimp" : tactic => `(tactic| simp only [FiniteBijection.toEquiv_whiskerRight_castAdd,
  FiniteBijection.toEquiv_whiskerRight_natAdd, FiniteBijection.toEquiv_whiskerLeft_castAdd,
  FiniteBijection.toEquiv_whiskerLeft_natAdd, FiniteBijection.toEquiv_associator_hom_castAdd_castAdd,
  FiniteBijection.toEquiv_associator_hom_castAdd_natAdd, FiniteBijection.toEquiv_associator_hom_natAdd,
  FiniteBijection.toEquiv_braiding_hom_castAdd, FiniteBijection.toEquiv_braiding_hom_natAdd,
  Fin.append_left, Fin.append_right, Function.comp_apply, Equiv.symm_apply_apply])

variable (X : PtCGWH.{u})

/-- **The smash-power symmetric sequence** `n ↦ X^∧n`, bijections permuting the factors. -/
def smashPowFunctor : FiniteBijection ⥤ PtCGWH.{u} where
  obj n := powObj X (Fin n.len)
  map e := powReindex X e.toEquiv
  map_id n := pow_hom_ext fun x => by
    rw [powReindex_mk]
    rfl
  map_comp e e' := pow_hom_ext fun x => by
    rw [comp_apply, powReindex_mk, powReindex_mk, powReindex_mk]
    rfl

@[simp] theorem smashPowFunctor_map_mk {n m : FiniteBijection} (e : n ⟶ m) (x : Fin n.len → X) :
    (smashPowFunctor X).map e (powMk x) = powMk (x ∘ e.toEquiv.symm) := powReindex_mk _ _

/-- The multiplication `X^∧k ∧ X^∧l → X^∧(k + l)`. -/
def powMu (k l : FiniteBijection) :
    (smashPowFunctor X).obj k ⊗ (smashPowFunctor X).obj l ⟶ (smashPowFunctor X).obj (k ⊗ l) :=
  powAppend X (Fin k.len) (Fin l.len) ≫ powReindex X finSumFinEquiv

theorem powMu_mk {k l : FiniteBijection} (x : Fin k.len → X) (y : Fin l.len → X) :
    powMu X k l (sm (powMk x) (powMk y)) = powMk (X := X) (ι := Fin (k ⊗ l).len) (Fin.append x y) := by
  change powReindex X finSumFinEquiv (powAppend X _ _ (sm (powMk x) (powMk y))) = _
  rw [powAppend_mk, powReindex_mk]
  exact congrArg powMk ((Equiv.eq_comp_symm finSumFinEquiv (Fin.append x y)
    (Sum.elim x y)).2 Fin.append_comp_sumElim).symm

theorem powMk_congr {n : ℕ} {f g : Fin n → X} (h : ∀ i, f i = g i) : powMk f = powMk g :=
  congrArg powMk (funext h)

instance smashPowLaxMonoidal : (smashPowFunctor X).LaxMonoidal where
  ε := powUnit X (Fin 0)
  μ := powMu X
  μ_natural_left {k k'} f l := pow_hom_ext2 fun x y => by
    change powMu X k' l (sm ((smashPowFunctor X).map f (powMk x)) (powMk y)) =
      (smashPowFunctor X).map (f ▷ l) (powMu X k l (sm (powMk x) (powMk y)))
    rw [smashPowFunctor_map_mk, powMu_mk, powMu_mk, smashPowFunctor_map_mk]
    refine powMk_eq_comp_symm _ fun i => ?_
    induction i using Fin.addCases <;> fbsimp
  μ_natural_right {l l'} k f := pow_hom_ext2 fun x y => by
    change powMu X k l' (sm (powMk x) ((smashPowFunctor X).map f (powMk y))) =
      (smashPowFunctor X).map (k ◁ f) (powMu X k l (sm (powMk x) (powMk y)))
    rw [smashPowFunctor_map_mk, powMu_mk, powMu_mk, smashPowFunctor_map_mk]
    refine powMk_eq_comp_symm _ fun i => ?_
    induction i using Fin.addCases <;> fbsimp
  associativity k l p := by
    refine pow_hom_ext3L fun x y z => ?_
    change (smashPowFunctor X).map (α_ k l p).hom
        (powMu X (k ⊗ l) p (sm (powMu X k l (sm (powMk x) (powMk y))) (powMk z))) =
      powMu X k (l ⊗ p) (sm (powMk x) (powMu X l p (sm (powMk y) (powMk z))))
    rw [powMu_mk, powMu_mk, powMu_mk, powMu_mk, smashPowFunctor_map_mk]
    refine (powMk_eq_comp_symm _ fun i => ?_).symm
    induction i using Fin.addCases with
    | left i => induction i using Fin.addCases <;> fbsimp
    | right i => fbsimp
  left_unitality k := by
    refine unit_pow_hom_ext fun x => ?_
    change powMk x = (smashPowFunctor X).map (λ_ k).hom
      (powMu X (𝟙_ FiniteBijection) k (sm (powMk (X := X) (ι := Fin 0) isEmptyElim) (powMk x)))
    rw [powMu_mk, smashPowFunctor_map_mk]
    refine powMk_eq_comp_symm _ fun i => ?_
    induction i using Fin.addCases with
    | left i => exact i.elim0
    | right i => simp only [FiniteBijection.toEquiv_leftUnitor_hom_natAdd, Fin.append_right]
  right_unitality k := by
    refine pow_unit_hom_ext fun x => ?_
    change powMk x = (smashPowFunctor X).map (ρ_ k).hom
      (powMu X k (𝟙_ FiniteBijection) (sm (powMk x) (powMk (X := X) (ι := Fin 0) isEmptyElim)))
    rw [powMu_mk, smashPowFunctor_map_mk]
    refine powMk_eq_comp_symm _ fun i => ?_
    induction i using Fin.addCases with
    | left i => simp only [FiniteBijection.toEquiv_rightUnitor_hom_castAdd, Fin.append_left]
    | right i => exact i.elim0

theorem smashPow_μ (k l : FiniteBijection) :
    Functor.LaxMonoidal.μ (smashPowFunctor X) k l = powMu X k l := rfl

theorem smashPow_ε : Functor.LaxMonoidal.ε (smashPowFunctor X) = powUnit X (Fin 0) := rfl

instance smashPowLaxBraided : (smashPowFunctor X).LaxBraided where
  braided k l := pow_hom_ext2 fun x y => by
    change (smashPowFunctor X).map (β_ k l).hom (powMu X k l (sm (powMk x) (powMk y))) =
      powMu X l k (sm (powMk y) (powMk x))
    rw [powMu_mk, powMu_mk, smashPowFunctor_map_mk]
    refine (powMk_eq_comp_symm _ fun i => ?_).symm
    induction i using Fin.addCases <;> fbsimp

end Functor

end StableAdams.SectionedFibrationClassification.TopSp

namespace StableAdams.SectionedFibrationClassification.TopSp

open PtCGWH

/-- `X^∧∅ → S⁰`, constant at the non-basepoint on the empty family. -/
def powCounit (X : PtCGWH.{u}) (ι : Type) [Finite ι] [IsEmpty ι] : powObj X ι ⟶ 𝟙_ PtCGWH.{u} :=
  powLift (X := X) (ι := ι) (Z := 𝟙_ PtCGWH.{u}) (fun _ => one) continuous_const
    fun _ ⟨i, _⟩ => isEmptyElim i

/-- **`S⁰ ≅ X^∧∅`.** -/
def powUnitIso (X : PtCGWH.{u}) (ι : Type) [Finite ι] [IsEmpty ι] : 𝟙_ PtCGWH.{u} ≅ powObj X ι where
  hom := powUnit X ι
  inv := powCounit X ι
  hom_inv_id := hom_ext fun s => by
    rcases sphereZero_cases s with rfl | rfl
    · change powCounit X ι (powMk isEmptyElim) = one
      exact powLift_mk (X := X) (ι := ι) _ _ _ _
    · exact map_pt' (powUnit X ι ≫ powCounit X ι)
  inv_hom_id := pow_hom_ext fun x => by
    change powUnit X ι (powCounit X ι (powMk x)) = powMk x
    rw [powCounit, powLift_mk, powUnit_one]
    exact congrArg powMk (funext fun i => isEmptyElim i)

end StableAdams.SectionedFibrationClassification.TopSp
