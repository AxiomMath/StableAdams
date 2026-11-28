module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Topological.PermutativeFunctor
public import StableAdams.AlgebraicTopology.GammaSpace.May.Functoriality
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Object
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.Topology.Compactness.CompactlyGenerated.Sigma
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic points of one simplex as discrete graded data, and its realization at a parameter

For a block-presented `P : GradedPermCat (Over SpecC)`, a simplex `s` and a parameter `t ∈ Δ^s`:

* `hasHEPk_of_discrete`: in a discrete space every point has the k-ified HEP;
* **`ptGData P s : GradedTopData`**: the analytic points `Xⁱ_s(ℂ)`, `G_i(ℂ)` of `P` in simplex `s`, with the
  discrete topologies and the pointwise operations `actAn`, `tXAn`, `tGAn`, `sigAn`, `ptAn`; every law
  is the pointwise equation (`PtData`);
* **`ptReal B s t : (ptGData P s).Hom (realizedData B hG)`**: `x ↦ [s, x, t]` on objects, the identity on labels
  (`ptR_eq`, `actR_mk`, `tXR_mk`, `sigR_mk`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-- In a discrete space every point has the k-ified HEP. -/
theorem hasHEPk_of_discrete {X : Type} [TopologicalSpace X] [DiscreteTopology X] (x : X) :
    HasHEPk ({x} : Set X) := by
  classical
  intro Y _ _ f H hf hH h0
  let H' : unitInterval → Y := fun t => H (⟨x, rfl⟩, t)
  have hH' : Continuous H' := @Continuous.comp _ _ _ _
    (TopologicalSpace.compactlyGenerated.{0} (({x} : Set X) × unitInterval)) _ _ _ hH
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_test_lift unitInterval _ _ (continuous_const.prodMk continuous_id))
  refine ⟨fun p => if p.1 = x then H' p.2 else f p.1, ?_, fun y => ?_, fun a t => ?_⟩
  · refine continuous_le_dom (KTest.cg_le_self _) ?_
    refine continuous_prod_of_discrete_left.2 fun y => ?_
    by_cases hy : y = x
    · simp only [hy, ite_true]; exact hH'
    · simp only [hy, ite_false]; exact continuous_const
  · by_cases hy : y = x
    · subst hy
      simp only [ite_true, H']
      exact h0 ⟨y, rfl⟩
    · simp only [hy, ite_false]
  · obtain ⟨a, ha⟩ := a
    have ha' : a = x := ha
    subst ha'
    simp only [ite_true, H']

variable {P : GradedPermCat (Over SpecC)}

/-- The analytic points of `Xⁱ_s`, discrete. -/
def XD (P : GradedPermCat (Over SpecC)) (s : SimplexCategoryᵒᵖ) (i : ℕ) : Type := P.XP i s

/-- The analytic points of `G_i`, discrete. -/
def GD (P : GradedPermCat (Over SpecC)) (i : ℕ) : Type := P.GP i

instance (s : SimplexCategoryᵒᵖ) (i : ℕ) : TopologicalSpace (XD P s i) := ⊥
instance (s : SimplexCategoryᵒᵖ) (i : ℕ) : DiscreteTopology (XD P s i) := ⟨rfl⟩
instance (i : ℕ) : Group (GD P i) := inferInstanceAs (Group (P.GP i))
instance (i : ℕ) : TopologicalSpace (GD P i) := ⊥
instance (i : ℕ) : DiscreteTopology (GD P i) := ⟨rfl⟩

theorem continuous_of_kspace_discrete {Y Z : Type} [TopologicalSpace Y] [DiscreteTopology Y] [TopologicalSpace Z]
    (f : KSpace Y → Z) : Continuous f :=
  (continuous_of_discreteTopology (f := fun y : Y => f y)).comp continuous_kspace_val

variable (P) in
/-- **The analytic points of one simplex as discrete graded data.** -/
def ptGData (s : SimplexCategoryᵒᵖ) : GradedTopData where
  X := XD P s
  G := GD P
  cgX i := haveI := isGeneratedBy_of_locallyCompact.{0} (XD P s i); inferInstance
  cgG i := haveI := isGeneratedBy_of_locallyCompact.{0} (GD P i); inferInstance
  t2X _ := inferInstance
  t2G _ := inferInstance
  pt i := P.ptAn i s
  hep_pt _ := hasHEPk_of_discrete _
  hep_one _ := hasHEPk_of_discrete _
  subsingleton_X_zero := BlockPres.subsingleton_XP_zero (P := P) s
  subsingleton_G_zero := BlockPres.subsingleton_GP_zero (P := P)
  continuous_mul _ := continuous_of_kspace_discrete _
  continuous_inv _ := continuous_of_discreteTopology
  act _ x g := actAn (P := P) (s := s) x g
  act_one _ x := actAn_one (P := P) x
  act_mul _ x g h := actAn_mul (P := P) x g h
  continuous_act _ := continuous_of_kspace_discrete _
  tX _ _ x y := tXAn (P := P) (s := s) x y
  tG _ _ g h := tGAn (P := P) g h
  sig _ _ x y := sigAn (P := P) (s := s) x y
  continuous_tX _ _ := continuous_of_kspace_discrete _
  continuous_tG _ _ := continuous_of_kspace_discrete _
  continuous_sig _ _ := continuous_of_kspace_discrete _
  tG_one := tGAn_one (P := P)
  tG_mul _ _ := tGAn_mul (P := P)
  tX_act _ _ := tXAn_act (P := P)
  collapse_left _ _ y hi hj := collapseA_left (P := P) hi hj y
  collapse_right _ _ x hi hj := collapseA_right (P := P) hi hj x
  tX_unit_left _ := tXAn_unit_left (P := P)
  tX_unit_right _ := tXAn_unit_right (P := P)
  tG_unit_left _ := tGAn_unit_left (P := P)
  tG_unit_right _ := tGAn_unit_right (P := P)
  tX_assoc _ _ _ := tXAn_assoc (P := P)
  tG_assoc _ _ _ := tGAn_assoc (P := P)
  sig_tgt _ _ := sigAn_tgt (P := P)
  sig_natural _ _ := sigAn_natural (P := P)
  sig_unit_left _ := sigAn_unit_left (P := P)
  sig_unit_right _ := sigAn_unit_right (P := P)
  sig_sig _ _ := sigAn_sig (P := P)
  hexagon _ _ _ := hexagonA (P := P)

variable [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (B : BlockPres P) (hG : GroupConds P)

/-- **The realization of the analytic points of a simplex at a parameter**, a morphism of graded data. -/
def ptReal (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    (ptGData (P := P) (op s)).Hom (realizedData B hG) where
  fX _ x := B.mkR s x t
  fG i := MonoidHom.id (P.GP i)
  continuous_fX i := (continuous_of_discreteTopology : Continuous fun x : XD P (op s) i => B.mkR s x t)
  continuous_fG i := continuous_of_discreteTopology (α := GD P i) (β := P.GP i) (f := MonoidHom.id (P.GP i))
  fX_pt i := (BlockPres.ptR_eq (B := B) i s t).symm
  fX_act _ x g := (BlockPres.actR_mk (B := B) s x t g).symm
  fX_tX _ _ x y := (BlockPres.tXR_mk (B := B) s x y t).symm
  fG_tG _ _ _ _ := rfl
  fG_sig _ _ x y := (BlockPres.sigR_mk (B := B) s x y t).symm

/-- The realization at `(s, t)` as a graded functor of graded topological permutative categories. -/
def ptRealGF (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    StableAdams.SectionedFibrationClassification.GradedContPermFunctor (ptGData (P := P) (op s)).toGradedTPC (B.RR hG) where
  F := (ptReal B hG s t).toContPermFunctor
  fX := (ptReal B hG s t).fX
  fG := (ptReal B hG s t).fG
  obEquiv_obMap _ := rfl
  morEquiv_morMap _ := rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
/-- **The realization at `(s, t)` acts on May coordinates by `[s, ·, t]` on singletons, labels unchanged.** -/
theorem ptReal_mayCoords (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) {n : ℕ}
    (a : StableAdams.SectionedFibrationClassification.MayObj (ptGData (P := P) (op s)).toGradedTPC.toPermCat (Fin (n + 1)) 0) :
    (B.RR hG).gradedMayObjEquiv n (((ptRealGF B hG s t).F.mayMap (Fin (n + 1)) 0).obMap a) =
      ⟨((ptGData (P := P) (op s)).toGradedTPC.gradedMayObjEquiv n a).1,
        fun u => B.mkR s (((ptGData (P := P) (op s)).toGradedTPC.gradedMayObjEquiv n a).2.1 u) t,
        fun T => Units.map (MonoidHom.id _) (((ptGData (P := P) (op s)).toGradedTPC.gradedMayObjEquiv n a).2.2 T)⟩ :=
  (ptRealGF B hG s t).gradedMayObjEquiv_mayMap a

end StableAdams.ArithmeticFractureSquare.Coherent
