module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.BarModelComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLHigherLabels
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.RealizedMayModel
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.ComparisonWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.RegularBarKSpace
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Removing the free higher factor integrally; endpoints 2–3 reduced to `B(X_S^I, GL^I)`

* `rmulRegFun`, `rmulEo`, `rmulEm`, `isIso_rmulReg` (generic): the action category of `K` acting on itself by right
  multiplication is isomorphic to the regular bar `B(*, K, K)` (`k ↦ k⁻¹`, `(k, g) ↦ (g, g⁻¹k⁻¹)`);
* **`weq_rmulBar`** (generic): `B_sing(K ⋊ K) ⟶ Sing *` is a weak equivalence (`isWeak_barAug`);
* `subsingleton_singPt`, `toSingPt`, `hom_ext_singPt`, `isIso_fst_singPt`: `Sing *` is terminal;
* **`weq_higherFst`** (generic): `prodFst : B(G × K, X × K) ⟶ B(G, X)` is a Kan–Quillen weak equivalence
  (`prodActIso`), the integral strengthening of the rational `isIso_homologyMap_higherIncl`;
* `piGLU`, `glMayToPi`, **`weq_glMayToPi`**: `glMayU S ≃ ulift B(X_S^I, GL^I)` (`(rigidFam n (Iv I) (Sv S)).piβ`);
* **`sc_glMayU_of_pi`**, **`fin_glMayU_iff_pi`**: endpoints 2 and 3 from the singleton bar.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory MonoidalCategory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

section Free

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [TopologicalSpace.MetrizableSpace K]

open StableAdams.ConnectiveComplexKTheory.Principalization

/-- `K ⋊ K` (right multiplication) is the regular bar `B(*, K, K)`: `k ↦ k⁻¹`, `(k, g) ↦ (g, g⁻¹ k⁻¹)`. -/
def rmulRegFun : ContArrowFunctor (rmulAction K).actionCat (regBar (pointAction K)) where
  obMap k := show KSpace (PUnit.{1} × K) from (PUnit.unit, k⁻¹)
  morMap p := show KSpace (PUnit.{1} × (K × K)) from
    (PUnit.unit, ((show K × K from p).2, (show K × K from p).2⁻¹ * (show K × K from p).1⁻¹))
  continuous_obMap := by
    have := (rmulAction K).cgX
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff K (PUnit.{1} × K) _).1
      (continuous_const.prodMk continuous_inv)
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (K × K)) (PUnit.{1} × (K × K)) _).1
      (continuous_const.prodMk ((continuous_snd.comp continuous_kspace_val).prodMk
        ((continuous_inv.comp (continuous_snd.comp continuous_kspace_val)).mul
          (continuous_inv.comp (continuous_fst.comp continuous_kspace_val)))))
  src_morMap p := by
    change (show PUnit.{1} × K from (PUnit.unit, (show K × K from p).2 *
      ((show K × K from p).2⁻¹ * (show K × K from p).1⁻¹))) = show PUnit.{1} × K from (PUnit.unit, _)
    rw [mul_inv_cancel_left]
    rfl
  tgt_morMap p := by
    change (show PUnit.{1} × K from (PUnit.unit, (show K × K from p).2⁻¹ * (show K × K from p).1⁻¹)) =
      show PUnit.{1} × K from (PUnit.unit, (((show K × K from p).1 * (show K × K from p).2 : K))⁻¹)
    rw [mul_inv_rev]
  morMap_ident k := by
    change (show PUnit.{1} × (K × K) from (PUnit.unit, ((1 : K), (1 : K)⁻¹ * (show K from k)⁻¹))) =
      show PUnit.{1} × (K × K) from (PUnit.unit, (1, (show K from k)⁻¹))
    rw [inv_one, one_mul]
  morMap_comp f g h := by
    have h' : (show K × K from f).1 * (show K × K from f).2 = (show K × K from g).1 := h
    change (show PUnit.{1} × (K × K) from (PUnit.unit, ((show K × K from f).2 * (show K × K from g).2,
      ((show K × K from f).2 * (show K × K from g).2)⁻¹ * (show K × K from f).1⁻¹))) =
      show PUnit.{1} × (K × K) from (PUnit.unit, ((show K × K from f).2 * (show K × K from g).2,
        (show K × K from g).2⁻¹ * (show K × K from g).1⁻¹))
    rw [← h', mul_inv_rev, mul_inv_rev, mul_assoc]

/-- The objects homeomorphism `k ↦ (*, k⁻¹)`. -/
def rmulEo : K ≃ₜ KSpace (PUnit.{1} × K) where
  toFun k := show KSpace (PUnit.{1} × K) from (PUnit.unit, k⁻¹)
  invFun o := (show PUnit.{1} × K from o).2⁻¹
  left_inv k := inv_inv k
  right_inv _ := Prod.ext rfl (inv_inv _)
  continuous_toFun := (rmulRegFun K).continuous_obMap
  continuous_invFun := continuous_inv.comp (continuous_snd.comp continuous_kspace_val)

/-- The arrows homeomorphism `(k, g) ↦ (*, g, g⁻¹ k⁻¹)`, inverse `(*, g, y) ↦ ((g y)⁻¹, g)`. -/
def rmulEm : KSpace (K × K) ≃ₜ KSpace (PUnit.{1} × (K × K)) where
  toFun p := show KSpace (PUnit.{1} × (K × K)) from
    (PUnit.unit, ((show K × K from p).2, (show K × K from p).2⁻¹ * (show K × K from p).1⁻¹))
  invFun m := show KSpace (K × K) from
    (((show PUnit.{1} × (K × K) from m).2.1 * (show PUnit.{1} × (K × K) from m).2.2)⁻¹,
      (show PUnit.{1} × (K × K) from m).2.1)
  left_inv p := by
    change (show K × K from (((show K × K from p).2 * ((show K × K from p).2⁻¹ * (show K × K from p).1⁻¹))⁻¹,
      (show K × K from p).2)) = p
    rw [mul_inv_cancel_left, inv_inv]
    rfl
  right_inv m := by
    change (show PUnit.{1} × (K × K) from (PUnit.unit, ((show PUnit.{1} × (K × K) from m).2.1,
      (show PUnit.{1} × (K × K) from m).2.1⁻¹ * ((show PUnit.{1} × (K × K) from m).2.1 *
        (show PUnit.{1} × (K × K) from m).2.2)⁻¹⁻¹))) = m
    rw [inv_inv, inv_mul_cancel_left]
    rfl
  continuous_toFun := (rmulRegFun K).continuous_morMap
  continuous_invFun :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (PUnit.{1} × (K × K))) (K × K) _).1
      ((((continuous_fst.comp (continuous_snd.comp continuous_kspace_val)).mul
        (continuous_snd.comp (continuous_snd.comp continuous_kspace_val))).inv).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_kspace_val)))

theorem isIso_rmulReg : IsIso (rmulRegFun K).singNerveMap :=
  StableAdams.ConnectiveComplexKTheory.Graded.isIso_singNerveMap_of_homeomorph _ (rmulEo K) (rmulEm K) (fun _ => rfl) (fun _ => rfl)

/-- **`B(K ⋊ K)` is weakly contractible**: its map to `Sing *` (through the regular bar `B(*, K, K)` and the
augmentation `isWeak_barAug`) is a weak equivalence. -/
theorem weq_rmulBar :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((rmulRegFun K).singNerveMap ≫ (regSingCmp (pointAction K)).hom ≫
      kBarAug (pointAction K)) := by
  have := isIso_rmulReg K
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
    ((StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
      (@isWeak_barAug _ _ _ _ _ (pointAction K).cgX (kRight (pointAction K))))

end Free

instance subsingleton_singPt (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).obj k) :=
  ⟨fun _ _ => (TopCat.toSSetObjEquiv (TopCat.of PUnit.{1}) k).injective
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- The constant map to `Sing *`. -/
def toSingPt (Y : SSet.{0}) : Y ⟶ TopCat.toSSet.obj (TopCat.of PUnit.{1}) where
  app k := TypeCat.ofHom fun _ => (TopCat.toSSetObjEquiv _ k).symm (ContinuousMap.const _ PUnit.unit)
  naturality _ _ _ := by ext; exact Subsingleton.elim _ _

theorem hom_ext_singPt {Y : SSet.{0}} (f g : Y ⟶ TopCat.toSSet.obj (TopCat.of PUnit.{1})) : f = g := by
  ext k y; exact Subsingleton.elim _ _

/-- `fst : A ⊗ Sing * ⟶ A` is an isomorphism. -/
theorem isIso_fst_singPt (A : SSet.{0}) :
    IsIso (CartesianMonoidalCategory.fst A (TopCat.toSSet.obj (TopCat.of PUnit.{1}))) :=
  ⟨⟨CartesianMonoidalCategory.lift (𝟙 A) (toSingPt A),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (hom_ext_singPt _ _), by simp⟩⟩

section Higher

variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace.MetrizableSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [TopologicalSpace.MetrizableSpace K]
  {X : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
  (α : ContRightAction X G) (hα : Continuous fun p : X × G => α.act p.1 p.2)

/-- **Removing the freely transitive factor, integrally**: the projection
`B(G × K, X × K) ⟶ B(G, X)` is a Kan–Quillen weak equivalence. -/
theorem weq_higherFst :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (prodFst α (rmulAction K) hα continuous_rmulAction) := by
  have hc := weq_rmulBar K
  have h1 : prodFst α (rmulAction K) hα continuous_rmulAction =
      (prodActIso α (rmulAction K) hα continuous_rmulAction).hom ≫
        (_ ◁ ((rmulRegFun K).singNerveMap ≫ (StableAdams.ConnectiveComplexKTheory.Principalization.regSingCmp (pointAction K)).hom ≫
          StableAdams.ConnectiveComplexKTheory.Principalization.kBarAug (pointAction K))) ≫
        CartesianMonoidalCategory.fst _ (TopCat.toSSet.obj (TopCat.of PUnit.{1})) := by
    rw [CartesianMonoidalCategory.whiskerLeft_fst]
    exact (CartesianMonoidalCategory.lift_fst _ _).symm
  rw [h1]
  have := isIso_fst_singPt α.actionCat.singNerve
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
    ((StableAdams.SectionedFibrationClassification.ProdWeak.weq_whiskerLeft _ _ hc).comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

end Higher

open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.AlgebraicPermutativeCategories

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- The universe-one realization of the singleton action bar `B(X_S^I, GL^I)`. -/
abbrev piGLU : SSet.{1} := SSet.uliftFunctor.{1, 0}.obj (rigidFam n (Iv I) (Sv S)).piβ.actionCat.singNerve

/-- The composite comparison `glMayU S ⟶ ulift B(X_S^I, GL^I)` (`cmpDHFun`, then the projection off `GL_I^+`). -/
abbrev glMayToPi : StableAdams.ArithmeticFractureSquare.ModP.Et.glMayU (I := I) S ⟶ piGLU I S :=
  SSet.uliftFunctor.{1, 0}.map ((cmpDHFun I S).singNerveMap ≫
    prodFst (rigidFam n (Iv I) (Sv S)).piβ (rmulAction (GLPlus n (Iv I))) (continuous_piAction _ _)
      continuous_rmulAction)

set_option maxHeartbeats 4000000 in
/-- **`glMayU S` is weakly equivalent to the singleton action bar `B(X_S^I, GL^I)`** (higher labels removed
integrally). -/
theorem weq_glMayToPi : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (glMayToPi I S) :=
  StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _
    ((weq_cmpDHFun I S).comp (weq_higherFst (K := GLPlus n (Iv I)) (rigidFam n (Iv I) (Sv S)).piβ
      (continuous_piAction _ _)))

set_option maxHeartbeats 4000000 in
/-- **Endpoint 2 from the singleton bar.** -/
theorem sc_glMayU_of_pi [SimplyConnectedSpace (SSet.toTop.obj (piGLU I S))] :
    SimplyConnectedSpace (SSet.toTop.obj (StableAdams.ArithmeticFractureSquare.ModP.Et.glMayU (I := I) S)) :=
  simplyConnectedSpace_of_weq_rev (SSet.toTop.map (glMayToPi I S)).hom
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence (weq_glMayToPi I S))

set_option maxHeartbeats 4000000 in
/-- **Endpoint 3 ⇔ finite integral homology of the singleton bar**, degreewise. -/
theorem fin_glMayU_iff_pi (k : ℕ) :
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj (StableAdams.ArithmeticFractureSquare.ModP.Et.glMayU (I := I) S))) k) ↔
    Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ) (TopCat.of (SSet.toTop.obj (piGLU I S))) k) := by
  rw [Module.Finite.iff_addGroup_fg, Module.Finite.iff_addGroup_fg]
  exact StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fg_singH_iff_of_kanW (ULift.{1} ℤ)
    (SSet.toTop.map (glMayToPi I S)) (weq_glMayToPi I S) k

end StableAdams.ArithmeticFractureSquare.DiskSphere
