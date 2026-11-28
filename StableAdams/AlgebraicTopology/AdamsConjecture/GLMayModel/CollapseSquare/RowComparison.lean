module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.MayFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.CollapseSquare.CollapseQuotient
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidLiftNormalized
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The clause-(3) square of the realized May model of `(𝒟, GL)`, and its strict comparison with `glDiskRigidSections`

* `liftData` (generic): the collapsing data `C3Data d I U F` of any lift family `L_V : F(V) ⟶ F'(d_I V)` natural for
  the rigid inclusions and retractions (`rigSData` is the instance `F = X.sec m I`, `L = X.lift d I`);
* `glLiftU`: realized pointed May functor `realFdS` (`fdJ`) on `glMayU`, followed by the grading cast;
  **`glLiftU_raise`**, **`glLiftU_lower`**: it is natural for every rigid inclusion and retraction, for every pointed
  `d` (cp `fdJ_raise`, `fdJ_lowerG`);
* `glMayData d I U`: the collapsing data of the realized May diagram `glMayF`;
* `glMayToGUNat`: `glMayToGU` as a natural transformation `glMayF I ⟶ (glDiskRigidSections (singularAnalyticRealization 𝟭)).X.sec m I` (positive grade);
* **`clause3HC_glDiskRigidSections_iff_glMay`**: for positive `I` and `d_* I`, actual clause (3) of
  `glDiskRigidSections (singularAnalyticRealization 𝟭 SSet.{0})` at `(d, I, U)` holds iff the clause-(3) square of `glMayData d I U` is homotopy
  cartesian — a strict map of collapsing data (`glMayToGU_map`, `glMayToGU_lift`), weak at every section
  (`weq_glMayToGU`).
-/

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.Graded
  StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.FdCoord StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.GammaSpaceHomotopyTheory
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

universe u

section LiftData

variable {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)
  {F : RS m ⥤ SSet.{u}} {F' : RS n ⥤ SSet.{u}} (L : ∀ V : RS m, F.obj V ⟶ F'.obj (imageRS d I V))
  (hR : ∀ {T V : RS m} (h : T.carrier ⊆ V.carrier),
    F.map (incl h) ≫ L V = L T ≫ F'.map (incl (rigidImage_mono h)))
  (hLo : ∀ {T V : RS m} (h : T.carrier ⊆ V.carrier),
    L V ≫ F'.map (retr (rigidImage_mono h)) = F.map (retr h) ≫ L T)

include hR hLo in
theorem liftData_coll : Collapses d I U F (L U) (L (zeroRS m)) (F'.map (incl (rigidImage_mono (zeroRS_le m U)))) := by
  refine ⟨hR (zeroRS_le m U), fun T hT => ?_⟩
  rw [hR hT.1.1, ← Category.assoc, ← hLo (zeroRS_le m T), Category.assoc, ← F'.map_comp]
  refine congrArg _ (congrArg _ (RigidSubset.hom_ext ?_))
  change (imageRS d I T).carrier = (imageRS d I (zeroRS m)).carrier ∩ (imageRS d I (zeroRS m)).carrier
  rw [Finset.inter_self, hT.2, imageRS_zero]

/-- **The collapsing data of a lift family natural for rigid inclusions and retractions.** -/
def liftData : C3Data d I U F where
  E := F'.obj (imageRS d I U)
  B' := F'.obj (imageRS d I (zeroRS m))
  L := L U
  L0 := L (zeroRS m)
  σ := F'.map (incl (rigidImage_mono (zeroRS_le m U)))
  ρ := F'.map (retr (rigidImage_mono (zeroRS_le m U)))
  hcoll := liftData_coll d I U L hR hLo
  hσρ := by
    rw [← F'.map_comp]
    have e : (incl (rigidImage_mono (zeroRS_le m U)) : imageRS d I (zeroRS m) ⟶ imageRS d I U) ≫
        retr (rigidImage_mono (zeroRS_le m U)) = 𝟙 _ := RigidSubset.hom_ext (Finset.inter_self _)
    rw [e, CategoryTheory.Functor.map_id]
  hL := hLo (zeroRS_le m U)

end LiftData

section GlMay

variable {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)

theorem dobj_cast (U : RS m) :
    dobj (imgGrading (vecI I) (toPtMap d)) (dI (vecI I) (toPtMap d) (nz U.carrier)) =
      dobj (vecI (MonoidGamma.push d I)) (nz (imageRS d I U).carrier) :=
  congrArg₂ dobj (vecI_push d I) (nz_imageRS d I U)

/-- **The realized May lift** `glMayU(I, U) ⟶ glMayU(d_* I, d_I U)`: `realFdS` for `d`, then the cast. -/
def glLiftU (U : RS m) : glMayU (I := I) U ⟶ glMayU (I := MonoidGamma.push d I) (imageRS d I U) :=
  SSet.uliftFunctor.{1, 0}.map (dsing (fdJ (vecI I) (toPtMap d) (nz U.carrier)) ≫ eqToHom (dobj_cast d I U))

set_option maxHeartbeats 4000000 in
theorem glLift0_raise {T V : RS m} (h : T.carrier ⊆ V.carrier) :
    dsing (raiseJ (vecI I) (nz_mono h)) ≫ (dsing (fdJ (vecI I) (toPtMap d) (nz V.carrier)) ≫
        eqToHom (dobj_cast d I V)) =
      (dsing (fdJ (vecI I) (toPtMap d) (nz T.carrier)) ≫ eqToHom (dobj_cast d I T)) ≫
        dsing (raiseJ (vecI (MonoidGamma.push d I))
          (nz_mono (show (imageRS d I T).carrier ⊆ (imageRS d I V).carrier from rigidImage_mono h))) :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ eqToHom (dobj_cast d I V)) (dsing_comp _ _).symm).trans <|
    (congrArg (fun Φ => dsing Φ ≫ eqToHom (dobj_cast d I V)) (fdJ_raise (vecI I) (toPtMap d) (nz_mono h))).trans <|
    (congrArg (· ≫ eqToHom (dobj_cast d I V)) (dsing_comp _ _)).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (dsing (fdJ (vecI I) (toPtMap d) (nz T.carrier)) ≫ ·)
      (dsing_raise_cast (vecI_push d I) (nz_imageRS d I T) (nz_imageRS d I V) _ _ (dobj_cast d I T)
        (dobj_cast d I V))).trans (Category.assoc _ _ _).symm

set_option maxHeartbeats 4000000 in
/-- **The realized May lift is natural for rigid inclusions.** -/
theorem glLiftU_raise {T V : RS m} (h : T.carrier ⊆ V.carrier) :
    (glMayF I).map (incl h) ≫ glLiftU d I V =
      glLiftU d I T ≫ (glMayF (MonoidGamma.push d I)).map
        (incl (show (imageRS d I T).carrier ⊆ (imageRS d I V).carrier from rigidImage_mono h)) := by
  rw [glMayF_map, glMayF_map, mayMapU_incl, mayMapU_incl]
  exact (SSet.uliftFunctor.{1, 0}.map_comp _ _).symm.trans
    ((congrArg SSet.uliftFunctor.{1, 0}.map (glLift0_raise d I h)).trans (SSet.uliftFunctor.{1, 0}.map_comp _ _))

set_option maxHeartbeats 4000000 in
theorem glLift0_lower {T V : RS m} (h : T.carrier ⊆ V.carrier) :
    (dsing (fdJ (vecI I) (toPtMap d) (nz V.carrier)) ≫ eqToHom (dobj_cast d I V)) ≫
        dsing (lowerJ (vecI (MonoidGamma.push d I)) (nz (imageRS d I T).carrier) (nz (imageRS d I V).carrier)) =
      dsing (lowerJ (vecI I) (nz T.carrier) (nz V.carrier)) ≫
        (dsing (fdJ (vecI I) (toPtMap d) (nz T.carrier)) ≫ eqToHom (dobj_cast d I T)) :=
  (Category.assoc _ _ _).trans <|
    (congrArg (dsing (fdJ (vecI I) (toPtMap d) (nz V.carrier)) ≫ ·)
      (dsing_lower_cast (vecI_push d I) (nz_imageRS d I T) (nz_imageRS d I V) (dobj_cast d I T)
        (dobj_cast d I V)).symm).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ eqToHom (dobj_cast d I T)) (dsing_comp _ _).symm).trans <|
    (congrArg (fun Φ => dsing Φ ≫ eqToHom (dobj_cast d I T)) (fdJ_lowerG (vecI I) (toPtMap d) (nz_mono h)).symm).trans <|
    (congrArg (· ≫ eqToHom (dobj_cast d I T)) (dsing_comp _ _)).trans (Category.assoc _ _ _)

set_option maxHeartbeats 4000000 in
/-- **The realized May lift is natural for rigid retractions** (constant symmetry labels). -/
theorem glLiftU_lower {T V : RS m} (h : T.carrier ⊆ V.carrier) :
    glLiftU d I V ≫ (glMayF (MonoidGamma.push d I)).map
        (retr (show (imageRS d I T).carrier ⊆ (imageRS d I V).carrier from rigidImage_mono h)) =
      (glMayF I).map (retr h) ≫ glLiftU d I T := by
  rw [glMayF_map, glMayF_map, mayMapU_retr, mayMapU_retr]
  exact (SSet.uliftFunctor.{1, 0}.map_comp _ _).symm.trans
    ((congrArg SSet.uliftFunctor.{1, 0}.map (glLift0_lower d I h)).trans (SSet.uliftFunctor.{1, 0}.map_comp _ _))

/-- **The collapsing data of the realized May model of `(𝒟, GL)`.** -/
abbrev glMayData (U : RS m) : C3Data d I U (glMayF I) :=
  liftData d I U (F' := glMayF (MonoidGamma.push d I)) (glLiftU d I) (glLiftU_raise d I) (glLiftU_lower d I)

end GlMay

section RowGL

variable {m n : ℕ} (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

/-- `glMayToGU` as a natural transformation into the actual rigid sections of `glDiskRigidSections (singularAnalyticRealization 𝟭)`, at a positive
grade. -/
def glMayToGUNat {k : ℕ} (J : Vec k) (hc : ¬ J = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of k)) :
    glMayF J ⟶ (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec k J where
  app S := glMayToGU S hc
  naturality _ _ f := (glMayToGU_map J hc f).symm

set_option maxHeartbeats 4000000 in
/-- The strict map of collapsing data `glMayData ⟶ rigSData (glDiskRigidSections (singularAnalyticRealization 𝟭))`. -/
def glMayHom (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m)) (hc' : ¬ MonoidGamma.push d I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    C3Hom (glMayData d I U) (rigSData d I U (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X) where
  α := glMayToGUNat eT I hc
  β := glMayToGU (imageRS d I U) hc'
  γ := glMayToGU (imageRS d I (zeroRS m)) hc'
  hL0 := (glMayToGU_lift eT d I (zeroRS m) hc hc').symm
  hσ := (glMayToGU_map _ hc' _).symm
  hρ := (glMayToGU_map _ hc' _).symm

set_option maxHeartbeats 4000000 in
/-- **Clause (3) of `glDiskRigidSections (singularAnalyticRealization 𝟭)` is the clause-(3) square of the realized May model**, at positive `I` and
`d_* I`. -/
theorem clause3HC_glDiskRigidSections_iff_glMay (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m))
    (hc' : ¬ MonoidGamma.push d I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.Clause3HC (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X d I U ↔ C3HC (glMayData d I U) :=
  (clause3HC_iff_C3HC d I U _).trans
    (C3HC_iff_of_hom (glMayHom eT d I U hc hc') (glMayToGU_lift eT d I U hc hc').symm
      (fun V _ => weq_glMayToGU V hc) (weq_glMayToGU _ hc') (weq_glMayToGU _ hc')).symm

end RowGL

end StableAdams.SectionedFibrationClassification.FracQ
