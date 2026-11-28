module

public import StableAdams.Topology.Category.CGWH.Pointed.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Functor
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.CellAttachment
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Topology Set
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
open StableAdams.ArithmeticFractureSquare.StrictLocalization StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.LocalizationTelescopeStages.UnitTransport

local instance (X : PtCat.{0}) : TopologicalSpace X.carrier := (X : PtSp.{0}).top

def forget : PtCGWH.{0} ⥤ PtCat.{0} where
  obj A := PtCat.of { carrier := A, base := A.pt }
  map f := ⟨PtCGWH.Hom.toFun f, PtCGWH.map_pt' f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem isWeakHausdorff_stage (S : Submonoid ℤ) (A : PtCGWH.{0}) (r : ℕ) :
    IsWeakHausdorff (Xr S (forget.obj A) r) := by
  have : IsGeneratedBy tests.{0} (forget.obj A).carrier :=
    inferInstanceAs (IsGeneratedBy tests.{0} A)
  induction r with
  | zero => exact A.wh
  | succ r ih =>
    have : IsGeneratedBy tests.{0} (Xr S (forget.obj A) r) :=
      isGeneratedBy_Xr S (forget.obj A) r
    have : UCompactlyGeneratedSpace.{0} (Xr S (forget.obj A) r) :=
      (isGeneratedBy_iff_uCompactlyGeneratedSpace _).1 inferInstance
    exact (isCatAttachStep_stageIncl S (forget.obj A) r).isWeakHausdorff ih

theorem isWeakHausdorff_LS (S : Submonoid ℤ) (A : PtCGWH.{0}) :
    IsWeakHausdorff (LS S (forget.obj A)) := by
  intro K f
  obtain ⟨r, g, hg⟩ := exists_factor_lsStage S (forget.obj A) f
  have h := (isClosedEmbedding_lsStage S (forget.obj A) r).isClosedMap _
    (isWeakHausdorff_stage S A r K g)
  rw [← hg]
  simpa only [ContinuousMap.coe_comp, Set.range_comp] using h

def lsCGWH (S : Submonoid ℤ) (A : PtCGWH.{0}) : PtCGWH.{0} := by
  have : IsGeneratedBy tests.{0} (forget.obj A).carrier :=
    inferInstanceAs (IsGeneratedBy tests.{0} A)
  have : IsGeneratedBy tests.{0} (LS S (forget.obj A)) :=
    isGeneratedBy_LS S (forget.obj A)
  have : UCompactlyGeneratedSpace.{0} (LS S (forget.obj A)) :=
    (isGeneratedBy_iff_uCompactlyGeneratedSpace _).1 inferInstance
  exact PtCGWH.of (LS S (forget.obj A)) (isWeakHausdorff_LS S A)
    (lsBase S (forget.obj A))

theorem lsCGWH_carrier (S : Submonoid ℤ) (A : PtCGWH.{0}) :
    (lsCGWH S A).X.obj = TopCat.of (LS S (forget.obj A)) := rfl

theorem lsCGWH_point (S : Submonoid ℤ) (A : PtCGWH.{0}) :
    (lsCGWH S A).pt = lsBase S (forget.obj A) := rfl

def etaCGWH (S : Submonoid ℤ) (A : PtCGWH.{0}) : A ⟶ lsCGWH S A :=
  ⟨eta S (forget.obj A), eta_base S (forget.obj A)⟩

theorem etaCGWH_apply (S : Submonoid ℤ) (A : PtCGWH.{0}) (a : A) :
    etaCGWH S A a = eta S (forget.obj A) a := rfl

def lsCGWHMap (S : Submonoid ℤ) {A B : PtCGWH.{0}} (f : A ⟶ B) :
    lsCGWH S A ⟶ lsCGWH S B :=
  ⟨lsMap S (forget.map f), lsMap_base S (forget.map f)⟩

theorem etaCGWH_natural (S : Submonoid ℤ) {A B : PtCGWH.{0}} (f : A ⟶ B) :
    etaCGWH S A ≫ lsCGWHMap S f = f ≫ etaCGWH S B := by
  apply PtCGWH.hom_ext
  intro a
  exact DFunLike.congr_fun (lsMap_comp_eta S (forget.map f)) a

end StableAdams.LocalizationTelescopeStages.UnitTransport
