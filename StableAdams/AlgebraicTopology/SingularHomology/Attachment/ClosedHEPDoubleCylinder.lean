module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.CWComplex.Abstract.HomotopyPushout
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Set unitInterval
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.ClosedHEPAttachment

structure ClosedPair {A B : TopCat.{u}} (j : A ⟶ B) : Prop where
  embedding : IsClosedEmbedding j
  hep : HasHEP.{u} j.hom

theorem ClosedPair.rangeHEP {A B : TopCat.{u}} {j : A ⟶ B} (c : ClosedPair j) :
    IsClosedHEP.{w} (range j) :=
  (ndr_of_closed_hep ⟨c.embedding.isClosed_range,
    CWHEP.hasHEP_incl_range_seq j.hom c.hep⟩).some.isClosedHEP

theorem isEmbedding_of_closedPair {ι : Type u} {A B : ι → TopCat.{u}}
    {j : ∀ i, A i ⟶ B i} (c : ∀ i, ClosedPair (j i)) : ∀ i, IsEmbedding (j i) :=
  fun i ↦ (c i).embedding.isEmbedding

theorem catInBase_isClosedHEP {ι : Type u} {A B : ι → TopCat.{u}}
    {j : ∀ i, A i ⟶ B i} (c : ∀ i, ClosedPair (j i))
    {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X)) :
    IsClosedEmbedding (catInBase (isEmbedding_of_closedPair c) a) ∧
      HasHEP.{w} (catInBase (isEmbedding_of_closedPair c) a) ∧
      IsClosedHEP.{w} (range (catInBase (isEmbedding_of_closedPair c) a)) :=
  Pushout.pushout_isClosedHEP (CWHEP.isClosedHEP_sigma fun i ↦ (c i).rangeHEP)

section Generic

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, ClosedPair (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))
  {N : Type u} [TopologicalSpace N] (R : DefRetract X N) (e : ∀ i, C(A i, N))
  (he : ∀ i z, R.retr (e i z) = a i z)

local notation "hj" => isEmbedding_of_closedPair c

/-- The homotopy `(z, t) ↦ D_t (e_i z)` on `A_i`, in `M = N ∪_A B`. -/
def genPath (i : ι) : C(A i × I, CatAttach hj e) :=
  (catInBase hj e).comp (R.defo.toContinuousMap.comp
    ((ContinuousMap.snd).prodMk ((e i).comp ContinuousMap.fst)))

theorem genPath_apply (i : ι) (z : A i) (t : I) :
    genPath c R e i (z, t) = catInBase hj e (R.defo (t, e i z)) := rfl

theorem exists_genExt (i : ι) : ∃ G : C(B i × I, CatAttach hj e),
    (∀ b, G (b, 0) = catInCell hj e i b) ∧
      ∀ z t, G (j i z, t) = genPath c R e i (z, t) :=
  (c i).hep (CatAttach hj e) (catInCell hj e i)
    (genPath c R e i) fun z => by
      rw [genPath_apply, R.defo.apply_zero]
      exact (catInCell_j hj e i z).symm

/-- **The HEP extension** `h_i : B_i × I → M` with `h_i(b, 0) = b` and
`h_i(j z, t) = D_t (e_i z)`. -/
def genExt (i : ι) : C(B i × I, CatAttach hj e) := (exists_genExt c R e i).choose

theorem genExt_zero (i : ι) (b : B i) : genExt c R e i (b, 0) = catInCell hj e i b :=
  (exists_genExt c R e i).choose_spec.1 b

theorem genExt_j (i : ι) (z : A i) (t : I) :
    genExt c R e i (j i z, t) = catInBase hj e (R.defo (t, e i z)) :=
  (exists_genExt c R e i).choose_spec.2 z t

/-- `X → M`. -/
def genInX : C(X, CatAttach hj e) := (catInBase hj e).comp R.incl

include he in
theorem genCollapse_compat (i : ι) (z : A i) :
    catInCell hj a i (j i z) = ((catInBase hj a).comp R.retr) (e i z) := by
  rw [catInCell_j]; simp [he]

/-- **The collapse** `q : M → Y`: `ρ` on `N`, the identity on the cells. -/
def genCollapse : C(CatAttach hj e, CatAttach hj a) :=
  catAttachDesc hj e ((catInBase hj a).comp R.retr) (catInCell hj a) (genCollapse_compat c a R e he)

include he in
theorem genInv_compat (i : ι) (z : A i) :
    ((genExt c R e i).comp ((ContinuousMap.id (B i)).prodMk (ContinuousMap.const (B i) 1)))
      (j i z) = genInX c R e (a i z) := by
  change genExt c R e i (j i z, 1) = _
  rw [genExt_j, R.defo.apply_one]
  simp [genInX, he]

/-- **The inverse** `r : Y → M`: the inclusion on `X`, `h_i(-, 1)` on the cells. -/
def genInv : C(CatAttach hj a, CatAttach hj e) :=
  catAttachDesc hj a (genInX c R e)
    (fun i => (genExt c R e i).comp ((ContinuousMap.id (B i)).prodMk (ContinuousMap.const (B i) 1)))
    (genInv_compat c a R e he)

theorem genInv_cell (i : ι) (b : B i) :
    genInv c a R e he (catInCell hj a i b) = genExt c R e i (b, 1) := rfl

theorem genInv_base (x : X) : genInv c a R e he (catInBase hj a x) = genInX c R e x := rfl

theorem genCollapse_cell (i : ι) (b : B i) :
    genCollapse c a R e he (catInCell hj e i b) = catInCell hj a i b := rfl

theorem genCollapse_base (n : N) :
    genCollapse c a R e he (catInBase hj e n) = catInBase hj a (R.retr n) := rfl

/-- `q` restricts to the identity on `X`. -/
theorem genCollapse_comp_inX :
    (genCollapse c a R e he).comp (genInX c R e) = catInBase hj a := by
  ext x
  change catInBase hj a (R.retr (R.incl x)) = _
  rw [R.retr_incl]

/-- `r` restricts to the identity on `X`. -/
theorem genInv_comp_inBase : (genInv c a R e he).comp (catInBase hj a) = genInX c R e := rfl

theorem genRight_compat (i : ι) (z : A i) (t : I) :
    ((genCollapse c a R e he).comp (genExt c R e i)) (j i z, t) =
      ((catInBase hj a).comp ContinuousMap.fst) (a i z, t) := by
  change genCollapse c a R e he (genExt c R e i (j i z, t)) = catInBase hj a (a i z)
  rw [genExt_j, genCollapse_base, R.retr_defo, he]

/-- The map `Y × I → Y` of the homotopy `1_Y ≃ q r`: `1_X` on `X`, `q h_i(-, t)` on the cells. -/
def genRightMap : C(CatAttach hj a × I, CatAttach hj a) :=
  catAttachDescProd hj a ((catInBase hj a).comp ContinuousMap.fst)
    (fun i => (genCollapse c a R e he).comp (genExt c R e i)) (genRight_compat c a R e he)

/-- **The homotopy** `1_Y ≃ q r`, fixed on `X`. -/
def genRightHomotopy : ContinuousMap.HomotopyRel (ContinuousMap.id (CatAttach hj a))
    ((genCollapse c a R e he).comp (genInv c a R e he)) (range (catInBase hj a)) where
  toFun p := genRightMap c a R e he (p.2, p.1)
  continuous_toFun := (genRightMap c a R e he).continuous.comp continuous_swap
  map_zero_left y := by
    induction y using catAttach_induction with
    | hB i b =>
      change genCollapse c a R e he (genExt c R e i (b, 0)) = _
      rw [genExt_zero]; rfl
    | hX x => rfl
  map_one_left y := by
    induction y using catAttach_induction with
    | hB i b => rfl
    | hX x =>
      change catInBase hj a x = genCollapse c a R e he (genInX c R e x)
      exact (DFunLike.congr_fun (genCollapse_comp_inX c a R e he) x).symm
  prop' t := by
    rintro _ ⟨x, rfl⟩
    rfl

theorem genRightHomotopy_cell (t : I) (i : ι) (b : B i) :
    genRightHomotopy c a R e he (t, catInCell hj a i b) =
      genCollapse c a R e he (genExt c R e i (b, t)) := rfl

theorem genRightHomotopy_base (t : I) (x : X) :
    genRightHomotopy c a R e he (t, catInBase hj a x) = catInBase hj a x := rfl

theorem genLeft_compat (i : ι) (z : A i) (t : I) :
    genExt c R e i (j i z, t) =
      ((catInBase hj e).comp (R.defo.toContinuousMap.comp ContinuousMap.prodSwap)) (e i z, t) :=
  genExt_j c R e i z t

/-- The map `M × I → M` of the homotopy `1_M ≃ r q`: `D_t` on `N`, `h_i(-, t)` on the cells. -/
def genLeftMap : C(CatAttach hj e × I, CatAttach hj e) :=
  catAttachDescProd hj e ((catInBase hj e).comp (R.defo.toContinuousMap.comp ContinuousMap.prodSwap))
    (genExt c R e) (genLeft_compat c R e)

/-- **The homotopy** `1_M ≃ r q`, fixed on `X`. -/
def genLeftHomotopy : ContinuousMap.HomotopyRel (ContinuousMap.id (CatAttach hj e))
    ((genInv c a R e he).comp (genCollapse c a R e he)) (range (genInX c R e)) where
  toFun p := genLeftMap c R e (p.2, p.1)
  continuous_toFun := (genLeftMap c R e).continuous.comp continuous_swap
  map_zero_left y := by
    induction y using catAttach_induction with
    | hB i b => exact genExt_zero c R e i b
    | hX n =>
      change catInBase hj e (R.defo (0, n)) = _
      rw [R.defo.apply_zero]; rfl
  map_one_left y := by
    induction y using catAttach_induction with
    | hB i b => rfl
    | hX n =>
      change catInBase hj e (R.defo (1, n)) = _
      rw [R.defo.apply_one]; rfl
  prop' t := by
    rintro _ ⟨x, rfl⟩
    change catInBase hj e (R.defo (t, R.incl x)) = catInBase hj e (R.incl x)
    rw [R.defo.eq_fst t ⟨x, rfl⟩]; rfl

theorem genLeftHomotopy_cell (t : I) (i : ι) (b : B i) :
    genLeftHomotopy c a R e he (t, catInCell hj e i b) = genExt c R e i (b, t) := rfl

theorem genLeftHomotopy_base (t : I) (n : N) :
    genLeftHomotopy c a R e he (t, catInBase hj e n) = catInBase hj e (R.defo (t, n)) := rfl

/-- **The collapse is a homotopy equivalence** `M ≃ Y` with inverse `r`. -/
def genHomotopyEquiv : ContinuousMap.HomotopyEquiv (CatAttach hj e) (CatAttach hj a) where
  toFun := genCollapse c a R e he
  invFun := genInv c a R e he
  left_inv := ⟨(genLeftHomotopy c a R e he).toHomotopy.symm⟩
  right_inv := ⟨(genRightHomotopy c a R e he).toHomotopy.symm⟩

end Generic

section DoubleCyl

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, ClosedPair (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

local notation "hj" => isEmbedding_of_closedPair c

/-- **The double mapping cylinder** `M = X ∪_{A × {0}} (A × I) ∪_{A × {1}} B`. -/
abbrev DoubleCyl : Type u := CatAttach hj (cylTop a)

/-- `N → M`. -/
abbrev dcInN : C(Cyl a, DoubleCyl c a) := catInBase hj (cylTop a)

/-- **The collapse** `q : M → Y`. -/
def dcCollapse : C(DoubleCyl c a, CatAttach hj a) :=
  genCollapse c a (cylDR a) (cylTop a) (cylRetr_cylTop a)

/-- **The collapse is a homotopy equivalence** `M ≃ Y`. -/
def dcHomotopyEquiv : ContinuousMap.HomotopyEquiv (DoubleCyl c a) (CatAttach hj a) :=
  genHomotopyEquiv c a (cylDR a) (cylTop a) (cylRetr_cylTop a)

theorem dcInN_isClosedHEP :
    IsClosedEmbedding (dcInN c a) ∧ HasHEP.{w} (dcInN c a) ∧
      IsClosedHEP.{w} (range (dcInN c a)) :=
  catInBase_isClosedHEP.{u, w} c (cylTop a)

end DoubleCyl

end StableAdams.ArithmeticFractureSquare.ClosedHEPAttachment
