module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerve.ProperSimplicialSpace
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.RigidNerveRow
public import StableAdams.Topology.Homotopy.Cofibration.NDRCoordinateUnion
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.DegeneracyImageClopen
import StableAdams.Topology.Homotopy.Cofibration.PointClosedHEP
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.WellPointedMonoidBar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Properness of the actual analytic rigid nerves

For a block-presented `P` whose label groups are well pointed at `1`, the analytic points of the actual rigid
diagonal action nerve `rigN P I S` form a **proper** simplicial space: the degeneracy (latching) subspace is a
closed cofibration in every degree. The argument is on the actual degenerate subspace, in the actual
coordinates `rowPtHomeo` (comparison group `H_I(ℂ)`, labels `K_I(ℂ)^r`, singleton sphere coordinates):

* `rowPtHomeo_nerveσ`, `rigN_σ_coords`: the diagonal degeneracy `σ_j` fixes `H`, inserts the unit label at
  `j`, and acts by `σ_j` on every singleton sphere coordinate (the action term is `x · P_0 = x · 1 = x`);
* `range_rigN_σ`: hence `im σ_j = {ℓ_j = 1} × ∏_k im(σ_j on X^{I_k})`;
* `isClopen_range_opAn`: each `im(σ_j on X^i)` is clopen (block presentation `B.e` and
  `isClopen_range_dMap`);
* `ndrDegen`: NDR data for the degeneracy union in degree `m + 1` (glued over the locally constant set of
  `j` for which the sphere coordinates are `σ_j`-degenerate, with the coordinate-unit union of the labels, the
  unit of the topological group `K_I(ℂ)` being well pointed);
* **`isProper_rigN`**, **`isProper_nEN`**, **`isProper_nSN`**.

All `n`, all gradings (zero grades included: blocks of rank `0` are points), all `S` (including `∅`) and
all degrees (degree `0` has no degeneracies) are covered without case distinction beyond `degree = 0`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite Simplicial
  Topology Set StableAdams.SimplicialSpaceRealization StableAdams.SimplicialSpaceRealization.BarLatch StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Bar

namespace StableAdams.AlgebraicPermutativeCategories

namespace Proper

/-! ### Generic NDR support -/

/-- Transport of NDR data along an equality of subsets. -/
def NDRPair.congrSet {X : Type*} [TopologicalSpace X] {A B : Set X} (D : NDRPair A) (h : A = B) : NDRPair B :=
  h ▸ D

section group

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- In a topological group, well-pointedness at `1` gives it at every point. -/
theorem pointHEP_of_one (h : PointHEP.{0} G 1) (g : G) : PointHEP.{0} G g := by
  refine PointHEP.of_homeomorph (Homeomorph.mulLeft g⁻¹) (x := g) ?_
  have he : (Homeomorph.mulLeft g⁻¹) g = 1 := inv_mul_cancel g
  rw [he]
  exact h

end group

/-- **NDR data for the union of the coordinate subspaces `{ℓ_j = x₀}` over the coordinates satisfying
`p`** (empty when no coordinate satisfies `p`). -/
noncomputable def ndrUnitAt {Jx : Type*} [Fintype Jx] (p : Jx → Prop) [DecidablePred p] {X : Type*}
    [TopologicalSpace X] {x₀ : X} (D : NDRPair ({x₀} : Set X)) :
    NDRPair ({ℓ | ∃ j, p j ∧ ℓ j = x₀} : Set (Jx → X)) := by
  classical
  by_cases hp : ∃ j, p j
  · haveI : Nonempty {j // p j} := by obtain ⟨j, hj⟩ := hp; exact ⟨⟨j, hj⟩⟩
    let e := Homeomorph.piEquivPiSubtypeProd p (fun _ => X)
    refine NDRPair.congrSet (NDRPair.transfer (ndrProd (ndrCoordUnitUnion D :
      NDRPair (coordUnitUnion {x₀} : Set ({j // p j} → X))) (ndrUniv ({j // ¬ p j} → X))) e.symm) ?_
    ext ℓ
    simp only [mem_preimage, Homeomorph.symm_symm, mem_prod, mem_univ, and_true, mem_ofPred_eq]
    change (∃ i : {j // p j}, ℓ i.1 ∈ ({x₀} : Set X)) ↔ _
    simp only [mem_singleton_iff, Subtype.exists, exists_prop]
  · refine NDRPair.congrSet (ndrEmpty _) ?_
    ext ℓ
    simp only [mem_empty_iff_false, mem_ofPred_eq, false_iff, not_exists, not_and]
    exact fun j hj => absurd ⟨j, hj⟩ hp

/-! ### Well-pointedness of the label group -/

section KI

open BlockPres GradedPermCat

variable {P : GradedPermCat (Over SpecC)} [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (hep : ∀ i, PointHEP.{0} (P.GP i) 1)

include hep in
theorem nonempty_ndr_GP (i : ℕ) (g : P.GP i) : Nonempty (NDRPair ({g} : Set (P.GP i))) :=
  (pointHEP_of_one (hep i) g).nonempty_ndr

include hep in
/-- **Every point of `K_I(ℂ) = G^I(ℂ) × H_I(ℂ)` carries regular NDR data.** -/
theorem nonempty_ndr_KI {n : ℕ} (I : Fin n → ℕ) (x : Pt (P.KI I).hom) :
    Nonempty (NDRPair ({x} : Set (Pt (P.KI I).hom))) := by
  set y := kiPtHomeo (P := P) I x with hy
  have DA : NDRPair ({y.1} : Set (∀ t, P.GP (I t))) :=
    NDRPair.congrSet (NDRPair.pi fun t => (nonempty_ndr_GP hep _ (y.1 t)).some) (univ_pi_singleton _)
  have DB : NDRPair ({y.2} : Set (KH (P := P) I)) :=
    NDRPair.congrSet (NDRPair.pi fun t => (nonempty_ndr_GP hep _ (y.2 t)).some) (univ_pi_singleton _)
  refine ⟨NDRPair.congrSet (NDRPair.transfer (ndrProd DA DB) (kiPtHomeo (P := P) I).symm) ?_⟩
  ext z
  simp only [mem_preimage, Homeomorph.symm_symm, singleton_prod_singleton, Prod.mk.eta, mem_singleton_iff, hy]
  exact (kiPtHomeo (P := P) I).injective.eq_iff

end KI

/-! ### The diagonal degeneracies in the actual coordinates -/

section coords

open BlockPres GradedPermCat

variable {P : GradedPermCat (Over SpecC)} {n : ℕ} (I : Fin n → ℕ) (S : Finset (Fin n))

lemma ptE_symm_insertNth {m : ℕ} (j : Fin (m + 1)) (g : Fin m → (𝟙_ (Over SpecC) ⟶ P.KI I)) (k : Fin (m + 1)) :
    (ptE _).symm (Fin.insertNth (α := fun _ => 𝟙_ (Over SpecC) ⟶ P.KI I) j 1 g k) =
      Fin.insertNth (α := fun _ => Pt (P.KI I).hom) j 1 (fun k => (ptE _).symm (g k)) k := by
  obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove j k
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    exact (Equiv.symm_apply_eq _).2 (ptHomEquiv_one _).symm
  · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- **The action-nerve degeneracy `σ_j` in coordinates**: it inserts the unit label at `j` and fixes the
comparison-group and singleton coordinates. -/
theorem rowPtHomeo_nerveσ {m : ℕ} (j : Fin (m + 1)) (s : SimplexCategoryᵒᵖ)
    (y : Pt ((rowSO (P := P) I S m).obj s).hom) :
    rowPtHomeo I S (m + 1) s ((ptE (nerveObj (P.OIS I s S) (P.KI I) (m + 1))).symm
        (ptE (nerveObj (P.OIS I s S) (P.KI I) m) y ≫ nerveMap ((actSimp P I S).act s) (SimplexCategory.σ j))) =
      (((rowPtHomeo I S m s y).1.1, Fin.insertNth (α := fun _ => Pt (P.KI I).hom) j 1 (rowPtHomeo I S m s y).1.2),
        (rowPtHomeo I S m s y).2) := by
  have hN := (internal_right_action_nerve_faces ((actSimp P I S).act s) (q := m)
    (T := 𝟙_ (Over SpecC))).2.2.2 j (ptE (nerveObj (P.OIS I s S) (P.KI I) m) y)
  have h1 : (ptE (nerveObj (P.OIS I s S) (P.KI I) m) y ≫ nerveMap ((actSimp P I S).act s) (SimplexCategory.σ j)) ≫
      fst (P.OIS I s S) (∏ᶜ fun _ : Fin (m + 1) => P.KI I) =
        ptE (nerveObj (P.OIS I s S) (P.KI I) m) y ≫ fst (P.OIS I s S) (∏ᶜ fun _ : Fin m => P.KI I) :=
    congrArg Prod.fst hN
  have h2 : ∀ k, (ptE (nerveObj (P.OIS I s S) (P.KI I) m) y ≫ nerveMap ((actSimp P I S).act s)
      (SimplexCategory.σ j)) ≫ snd (P.OIS I s S) (∏ᶜ fun _ : Fin (m + 1) => P.KI I) ≫
        Pi.π (fun _ : Fin (m + 1) => P.KI I) k =
      Fin.insertNth (α := fun _ => 𝟙_ (Over SpecC) ⟶ P.KI I) j 1
        (fun k => ptE (nerveObj (P.OIS I s S) (P.KI I) m) y ≫ snd (P.OIS I s S) (∏ᶜ fun _ : Fin m => P.KI I) ≫
          Pi.π (fun _ : Fin m => P.KI I) k) k :=
    fun k => congrFun (congrArg Prod.snd hN) k
  refine Prod.ext (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) (funext fun k => ?_)
  · refine (rowPtHomeo_comp (m + 1) s _ k).trans ((congrArg (ptE _).symm ?_).trans (rowPtHomeo_comp m s y k).symm)
    rw [ptE_symm_apply]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.cc I s S ≫ finπ _ k) h1).trans (Category.assoc _ _ _))
  · refine (rowPtHomeo_label (m + 1) s _ k).trans ?_
    rw [ptE_symm_apply]
    refine ((congrArg (ptE _).symm (h2 k)).trans (ptE_symm_insertNth I j _ k)).trans ?_
    show _ = Fin.insertNth (α := fun _ => Pt (P.KI I).hom) j 1 (rowPtHomeo I S m s y).1.2 k
    congr 1
    funext k
    exact (rowPtHomeo_label m s y k).symm
  · refine (rowPtHomeo_sing (m + 1) s _ k).trans ((congrArg (ptE _).symm ?_).trans (rowPtHomeo_sing m s y k).symm)
    rw [ptE_symm_apply]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.xc I s S k) h1).trans (Category.assoc _ _ _))

set_option maxHeartbeats 1000000 in
/-- **The diagonal degeneracy `σ_j` of the actual rigid nerve in coordinates.** -/
theorem rigN_σ_coords {m : ℕ} (j : Fin (m + 1)) (x : (anSO (P.rigN I S)).obj (op ⦋m⦌)) :
    rowPtHomeo I S (m + 1) (op ⦋m + 1⦌) ((anSO (P.rigN I S)).map (SimplexCategory.σ j).op x) =
      (((rowPtHomeo I S m (op ⦋m⦌) x).1.1,
          Fin.insertNth (α := fun _ => Pt (P.KI I).hom) j 1 (rowPtHomeo I S m (op ⦋m⦌) x).1.2),
        fun k => opAn (P := P) (i := rS I S k) (s := op ⦋m⦌) (s' := op ⦋m + 1⦌) (SimplexCategory.σ j).op
          ((rowPtHomeo I S m (op ⦋m⦌) x).2 k)) := by
  have e1 : ptE (nerveObj (P.OIS I (op ⦋m + 1⦌) S) (P.KI I) (m + 1)) ((anSO (P.rigN I S)).map (SimplexCategory.σ j).op x :
        Pt ((rowSO (P := P) I S (m + 1)).obj (op ⦋m + 1⦌)).hom) =
      ptE (nerveObj (P.OIS I (op ⦋m⦌) S) (P.KI I) m) x ≫
        ((P.OISmap I S (SimplexCategory.σ j).op ▷ ∏ᶜ fun _ : Fin m => P.KI I) ≫
          nerveMap ((actSimp P I S).act (op ⦋m + 1⦌)) (SimplexCategory.σ j)) := rfl
  have e2 : ptE (nerveObj (P.OIS I (op ⦋m + 1⦌) S) (P.KI I) m)
        ((anSO (rowSO (P := P) I S m)).map (SimplexCategory.σ j).op x) =
      ptE (nerveObj (P.OIS I (op ⦋m⦌) S) (P.KI I) m) x ≫
        (P.OISmap I S (SimplexCategory.σ j).op ▷ ∏ᶜ fun _ : Fin m => P.KI I) := rfl
  have hx : ((anSO (P.rigN I S)).map (SimplexCategory.σ j).op x :
        Pt ((rowSO (P := P) I S (m + 1)).obj (op ⦋m + 1⦌)).hom) =
      (ptE (nerveObj (P.OIS I (op ⦋m + 1⦌) S) (P.KI I) (m + 1))).symm (ptE (nerveObj (P.OIS I (op ⦋m + 1⦌) S) (P.KI I) m)
        ((anSO (rowSO (P := P) I S m)).map (SimplexCategory.σ j).op x) ≫
        nerveMap ((actSimp P I S).act (op ⦋m + 1⦌)) (SimplexCategory.σ j)) := by
    exact (Equiv.eq_symm_apply _).2 (e1.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e2.symm)))
  have hy := rowPtHomeo_natural (P := P) (I := I) (S := S) m (SimplexCategory.σ j).op x
  rw [hx]
  refine (rowPtHomeo_nerveσ I S j _ _).trans ?_
  rw [hy]

/-- **The image of `σ_j`**: unit label at `j` and `σ_j`-degenerate singleton coordinates. -/
theorem range_rigN_σ {m : ℕ} (j : Fin (m + 1)) :
    (range ((anSO (P.rigN I S)).map (SimplexCategory.σ j).op) :
        Set (Pt ((rowSO (P := P) I S (m + 1)).obj (op ⦋m + 1⦌)).hom)) =
      rowPtHomeo I S (m + 1) (op ⦋m + 1⦌) ⁻¹'
        {z | z.1.2 j = 1 ∧ ∀ k, z.2 k ∈ range (opAn (P := P) (i := rS I S k) (s := op ⦋m⦌)
          (SimplexCategory.σ j).op)} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hc := rigN_σ_coords I S j x
    refine ⟨?_, fun k => ?_⟩
    · exact (congrArg (fun z => z.1.2 j) hc).trans
        (Fin.insertNth_apply_same (α := fun _ => Pt (P.KI I).hom) j 1 _)
    · exact ⟨_, (congrArg (fun z => z.2 k) hc).symm⟩
  · rintro ⟨h1, h2⟩
    choose c hc using h2
    refine ⟨(rowPtHomeo I S m (op ⦋m⦌)).symm (((rowPtHomeo I S (m + 1) (op ⦋m + 1⦌) y).1.1,
      Fin.removeNth j (rowPtHomeo I S (m + 1) (op ⦋m + 1⦌) y).1.2), c), ?_⟩
    apply (rowPtHomeo I S (m + 1) (op ⦋m + 1⦌)).injective
    refine (rigN_σ_coords I S j _).trans ?_
    simp only [Homeomorph.apply_symm_apply]
    refine Prod.ext (Prod.ext rfl ?_) (funext hc)
    have := Fin.insertNth_self_removeNth j (rowPtHomeo I S (m + 1) (op ⦋m + 1⦌) y).1.2
    rwa [h1] at this

/-- **The degeneracy images of the singleton sphere coordinates are clopen.** -/
theorem isClopen_range_opAn (B : BlockPres P) {i m : ℕ} (j : Fin (m + 1)) :
    IsClopen (range (opAn (P := P) (i := i) (s := op ⦋m⦌) (SimplexCategory.σ j).op)) := by
  let E := TopCat.homeoOfIso ((B.e i).app (op ⦋m + 1⦌))
  let E₀ := TopCat.homeoOfIso ((B.e i).app (op ⦋m⦌))
  have hcomm : ∀ x : P.XP i (op ⦋m⦌), E (opAn (SimplexCategory.σ j).op x) =
      dMap (B.f i) (SimplexCategory.σ j) (E₀ x) := fun x => by
    change (B.e i).hom.app _ ((anSO (P.X i)).map (SimplexCategory.σ j).op x) =
      (StableAdams.SimplicialSpaceRealization.coneSmash (B.f i)).map (SimplexCategory.σ j).op ((B.e i).hom.app _ x)
    exact congrArg (fun g => g x) (congrArg TopCat.Hom.hom ((B.e i).hom.naturality (SimplexCategory.σ j).op))
  have hθ : Function.Surjective (SimplexCategory.σ j).toOrderHom :=
    SimplexCategory.epi_iff_surjective.1 inferInstance
  have hset : range (opAn (P := P) (i := i) (s := op ⦋m⦌) (SimplexCategory.σ j).op) =
      E ⁻¹' range (dMap (B.f i) (SimplexCategory.σ j)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨E₀ x, (hcomm x).symm⟩
    · rintro ⟨d, hd⟩
      refine ⟨E₀.symm d, E.injective ((hcomm (E₀.symm d)).trans ?_)⟩
      rw [show E₀ (E₀.symm d) = d from E₀.apply_symm_apply d]
      exact hd
  rw [hset]
  exact (isClopen_range_dMap (B.f i) (SimplexCategory.σ j) hθ).preimage E.continuous

end coords

/-! ### NDR data for the actual degeneracy union -/

section assembly

open BlockPres GradedPermCat

variable {P : GradedPermCat (Over SpecC)} [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (B : BlockPres P)
  (hep : ∀ i, PointHEP.{0} (P.GP i) 1) {n : ℕ} (I : Fin n → ℕ) (S : Finset (Fin n))

/-- The `σ_j`-degenerate singleton coordinates. -/
def degSing (m : ℕ) (j : Fin (m + 1)) : Set (∀ k, P.XP (rS I S k) (op ⦋m + 1⦌)) :=
  {b | ∀ k, b k ∈ range (opAn (P := P) (i := rS I S k) (s := op ⦋m⦌) (SimplexCategory.σ j).op)}

include B in
theorem isClopen_degSing (m : ℕ) (j : Fin (m + 1)) : IsClopen (degSing (P := P) I S m j) := by
  rw [degSing, ofPred_forall]
  exact isClopen_iInter_of_finite fun k => (isClopen_range_opAn B j).preimage (continuous_apply k)

/-- The locally constant set of degeneracy directions of the singleton coordinates. -/
noncomputable def degIdx (m : ℕ) : C(∀ k, P.XP (rS I S k) (op ⦋m + 1⦌), Fin (m + 1) → Bool) :=
  ⟨fun b j => (degSing (P := P) I S m j).boolIndicator b,
    continuous_pi fun j => (continuous_boolIndicator_iff_isClopen _).2 (isClopen_degSing B I S m j)⟩

/-- The label part. -/
def labSet (m : ℕ) (q : Fin (m + 1) → Bool) : Set (KH (P := P) I × KL (P := P) I (m + 1)) :=
  {p | ∃ j, q j = true ∧ p.2 j = 1}

include hep in
/-- NDR data for the label part. -/
noncomputable def ndrLab (m : ℕ) (q : Fin (m + 1) → Bool) : NDRPair (labSet (P := P) I m q) :=
  NDRPair.congrSet (ndrProd (ndrUniv (KH (P := P) I))
      (ndrUnitAt (fun j => q j = true) (nonempty_ndr_KI hep I 1).some)) (by
    ext p
    simp only [labSet, mem_prod, mem_univ, true_and, mem_ofPred_eq]
    try exact Iff.rfl)

include hep in
/-- **NDR data for the actual degeneracy union in degree `m + 1`.** -/
noncomputable def ndrDegen (m : ℕ) : NDRPair (degenUnion (anSO (P.rigN I S)) (m + 1)) := by
  refine NDRPair.congrSet (NDRPair.transfer (NDRPair.glue (degIdx B I S m) (ndrLab hep I m))
    (rowPtHomeo I S (m + 1) (op ⦋m + 1⦌)).symm) ?_
  rw [degenUnion_succ]
  ext y
  refine Iff.trans ?_ mem_iUnion.symm
  refine exists_congr fun j => ?_
  change (degSing (P := P) I S m j).boolIndicator (rowPtHomeo I S (m + 1) (op ⦋m + 1⦌) y).2 = true ∧
    (rowPtHomeo I S (m + 1) (op ⦋m + 1⦌) y).1.2 j = 1 ↔ _
  rw [← mem_iff_boolIndicator]
  have hr := congrArg (fun A => y ∈ A) (range_rigN_σ I S j)
  refine Iff.trans ?_ (Iff.of_eq hr).symm
  exact and_comm

include B hep in
/-- **The actual analytic rigid nerve is a proper simplicial space.** -/
theorem isProper_rigN (hZ : IsCGWHSimplicial (anSO (P.rigN I S))) :
    IsProperSimplicialSpace (anSO (P.rigN I S)) :=
  isProper_of_isClosedHEP_degenUnion hZ fun m => by
    cases m with
    | zero => rw [degenUnion_zero]; exact (ndrEmpty _).isClosedHEP
    | succ m => exact (ndrDegen B hep I S m).isClosedHEP

end assembly

end Proper


end StableAdams.AlgebraicPermutativeCategories
