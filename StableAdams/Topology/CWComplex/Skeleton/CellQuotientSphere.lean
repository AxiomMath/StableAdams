module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.CirclePower
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Connectivity
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.SphereLevel
public import Mathlib.Topology.CWComplex.Abstract.Basic
public import StableAdams.Topology.CWComplex.Abstract.RadialDiskComparison
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PointedCofiber
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.ModelStructure
import StableAdams.Topology.CWComplex.Abstract.PointSetTopology
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialSet.StdSimplexZero
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cell quotients are well-pointed spheres

* **`cellPt_closedHEP`**: for a categorical relative CW pair `j : A ⟶ B`, the collapsed point of the actual cell
  quotient `B/A` is a closed HEP point (`isClosedHEP_range`, `Pushout.pushout_isClosedHEP`).

For `N = n + 1`, with Mathlib's Euclidean disk pair `∂𝔻 N ⟶ 𝔻 N`:

* **`diskQToSphereDisk : 𝔻 N/∂𝔻 N ≃ₜ SphereDisk N`** (the sup-norm one-cell attachment, through the
  radial `diskHomeo`/`sphereHomeo`, `diskHomeo_incl`);
* **`cubeSphereCSph : CubeSphere N ≃ₜ CSph N`** (the two cube-sphere quotients `Iᴺ/∂Iᴺ`);
* **`diskQPow n : 𝔻 N/∂𝔻 N ≃ₜ (S¹)^{∧N}`**, the topological circle power
  (`cubeSphereHomeomorphDiskAttach`, `csphPow`), with **`diskQPow_pt`**: the collapsed point goes
  to the basepoint;
* **`sphH n : |(S¹)^{∧N}| ≃ₜ 𝔻 N/∂𝔻 N`**, from the realization of the pointed simplicial sphere
  `SphP n` (`portSphereLevelHomeo`);
* **`cellSphP n : (S¹)^{∧N} ⟶ Sing (𝔻 N/∂𝔻 N)`**, the pointed map given by the unit followed by
  `Sing` of `sphH n`, and **`cellSphP_weak`**: it is a weak equivalence
  (`isWeakEquivalence_unit`); `freeCellSph_levelW`: the induced map of free spectra in level `0`
  is a level weak equivalence.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set Metric
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.CWCat StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.StrictFibreGluing
open StableAdams.RetractiveCofiber.OrdinarySpanFibre StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

/-! ### Well-pointed cell quotients -/

theorem range_inX_punit {B : Type} [TopologicalSpace B] {S : Set B} :
    range (Pushout.inX (collapseAttach B S)) = {(Pushout.inX (collapseAttach B S) PUnit.unit :
      pushP (collapseAttach B S))} := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩; rfl
  · rintro rfl; exact ⟨_, rfl⟩

/-- **The collapsed point of a cell quotient is a closed HEP point.** -/
theorem cellPt_closedHEP {A B : TopCat.{0}} {j : A ⟶ B} (c : TopCat.RelativeCWComplex j) :
    IsClosedHEP.{0} ({quotPt B (range j)} : Set (quot B (range j))) := by
  have h := (Pushout.pushout_isClosedHEP (f := collapseAttach B (range j)) (isClosedHEP_range.{0, 0} c)).2.2
  rw [range_inX_punit] at h
  exact h

/-! ### The disk quotient is the realized simplicial sphere -/

variable (n : ℕ)

/-- `𝔻 N/∂𝔻 N`. -/
abbrev diskQ (N : ℕ) : TopCat.{0} := quot (TopCat.disk.{0} N) (range (TopCat.diskBoundaryInclusion.{0} N))

/-- The sup-norm attaching data of the one-cell attachment. -/
abbrev sdA (N : ℕ) : ∀ _ : PUnit.{1}, C(sphere (0 : Fin N → ℝ) 1, PUnit.{1}) := fun _ => ContinuousMap.const _ PUnit.unit

/-- The sup-norm inclusions. -/
abbrev sdH (N : ℕ) : ∀ _ : PUnit.{1}, sphere (0 : Fin N → ℝ) 1 ⊆ closedBall 0 1 := fun _ => sphere_subset_closedBall

/-- `𝔻 N/∂𝔻 N ⟶ SphereDisk N`. -/
def diskQToSD (N : ℕ) : C(diskQ N, SphereDisk N) :=
  ⟨Pushout.desc (fun x => inCell (sdH N) (sdA N) PUnit.unit ((diskHomeo.{0} N).symm x))
      (fun _ => inBase (sdH N) (sdA N) PUnit.unit) (by
        rintro ⟨_, s, rfl⟩
        have e : (diskHomeo.{0} N).symm (TopCat.diskBoundaryInclusion.{0} N s) =
            baseIncl (sdH N) PUnit.unit ((sphereHomeo.{0} N).symm s) := by
          apply (diskHomeo.{0} N).injective
          rw [Homeomorph.apply_symm_apply]
          exact (congrArg _ ((sphereHomeo.{0} N).apply_symm_apply s)).symm.trans (diskHomeo_incl N _).symm
        change inCell (sdH N) (sdA N) PUnit.unit ((diskHomeo.{0} N).symm (TopCat.diskBoundaryInclusion.{0} N s)) = _
        rw [e, inCell_eq_inBase]),
    Pushout.continuous_of ((inCell (sdH N) (sdA N) PUnit.unit).continuous.comp (diskHomeo.{0} N).symm.continuous)
      continuous_const⟩

/-- `SphereDisk N ⟶ 𝔻 N/∂𝔻 N`. -/
def sdToDiskQ (N : ℕ) : C(SphereDisk N, diskQ N) :=
  attachDesc (sdH N) (sdA N) (ContinuousMap.const _ (quotPt _ _))
    (fun _ => (quotMap (TopCat.disk.{0} N) (range (TopCat.diskBoundaryInclusion.{0} N))).hom.comp
      (diskHomeo.{0} N : C(_, _)))
    (fun _ z => by
      change quotMap _ _ (diskHomeo.{0} N ⟨z.1, sphere_subset_closedBall z.2⟩) = _
      rw [diskHomeo_incl]
      exact quotMap_mem _ _ _ ⟨_, rfl⟩)

/-- **`𝔻 N/∂𝔻 N ≃ₜ SphereDisk N`.** -/
def diskQToSphereDisk (N : ℕ) : diskQ N ≃ₜ SphereDisk N where
  toFun := diskQToSD N
  invFun := sdToDiskQ N
  left_inv x := by
    induction x using Pushout.ind with
    | hB b =>
      exact congrArg (Pushout.inB (collapseAttach (TopCat.disk.{0} N) (range (TopCat.diskBoundaryInclusion.{0} N))))
        ((diskHomeo.{0} N).apply_symm_apply b)
    | hX _ => rfl
  right_inv y := by
    induction y using Pushout.ind with
    | hB b =>
      obtain ⟨⟨⟩, b⟩ := b
      exact congrArg (inCell (sdH N) (sdA N) PUnit.unit) ((diskHomeo.{0} N).symm_apply_apply b)
    | hX _ => rfl
  continuous_toFun := (diskQToSD N).continuous
  continuous_invFun := (sdToDiskQ N).continuous

/-- **The two cube-sphere quotients agree.** -/
def cubeSphereCSph (N : ℕ) : CubeSphere N ≃ₜ StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable.CSph N where
  toFun := Quot.lift (StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable.qS N) (fun a b h => Quotient.sound (Or.inr h))
  invFun := Quotient.lift (sphereMk N) (fun a b h => h.elim (fun e => e ▸ rfl) (fun h => Quot.sound h))
  left_inv x := by induction x using Quot.ind; rfl
  right_inv x := by induction x using Quotient.inductionOn; rfl
  continuous_toFun := continuous_quot_lift _ (StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable.qS N).continuous
  continuous_invFun := continuous_quot_lift _ (sphereMk N).continuous

/-- The native simplicial sphere `C^{∧(n+1)}`, as a simplicial set. -/
abbrev sphS (n : ℕ) : SSet.{0} := PtSSet.toSSet.obj (StableAdams.SectionedFibrationClassification.RealizedSmashPower.circlePow.{0} (n + 1))

/-! ### The pointed cell-sphere comparison -/

/-- `𝔻 (n+1)/∂𝔻 (n+1) ≃ₜ (S¹)^{∧(n+1)}` (the topological circle power). -/
def diskQPow : diskQ (n + 1) ≃ₜ StableAdams.SectionedFibrationClassification.TopSp.powObj StableAdams.SectionedFibrationClassification.PtCGWH.circle.{0} (Fin (n + 1)) :=
  (diskQToSphereDisk (n + 1)).trans ((cubeSphereHomeomorphDiskAttach (n + 1)).symm.trans
    ((cubeSphereCSph (n + 1)).trans (StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable.csphPow n)))

theorem cubeSphere_corner_toDisk :
    cubeSphereHomeomorphDiskAttach (n + 1) (sphereMk (n + 1) (cubeCorner (n + 1))) =
      inBase (sdH (n + 1)) (sdA (n + 1)) PUnit.unit := by
  change diskCell (n := fun _ => n + 1) (sdA (n + 1)) PUnit.unit (ballPt (n + 1) (cubeCorner (n + 1))) = _
  rw [diskCell_of_norm_eq_one _ _ _ (norm_toBall_eq_one (n + 1) (cubeCorner_mem (n + 1)))]

/-- **The collapsed point goes to the basepoint of the circle power.** -/
theorem diskQPow_pt : diskQPow n (quotPt (TopCat.disk.{0} (n + 1)) (range (TopCat.diskBoundaryInclusion.{0} (n + 1)))) =
    (StableAdams.SectionedFibrationClassification.TopSp.powObj StableAdams.SectionedFibrationClassification.PtCGWH.circle.{0} (Fin (n + 1))).pt := by
  have h : (cubeSphereHomeomorphDiskAttach (n + 1)).symm (inBase (sdH (n + 1)) (sdA (n + 1)) PUnit.unit) =
      sphereMk (n + 1) (cubeCorner (n + 1)) :=
    (Homeomorph.symm_apply_eq _).2 (cubeSphere_corner_toDisk n).symm
  change StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable.csphPow n (cubeSphereCSph (n + 1)
    ((cubeSphereHomeomorphDiskAttach (n + 1)).symm (inBase (sdH (n + 1)) (sdA (n + 1)) PUnit.unit))) = _
  rw [h]
  exact (StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot.cubeQ_eq_pt_iff _).2 (cubeCorner_mem (n + 1))

/-- The pointed native simplicial sphere `(S¹)^{∧(n+1)}` (`SymSp.Sph (n+1)`). -/
abbrev SphP (n : ℕ) : PointedSSet.{0} := PointedSSet.circle.smashPow (Fin (n + 1))

/-- `|(S¹)^{∧(n+1)}| ≃ₜ 𝔻 (n+1)/∂𝔻 (n+1)`. -/
def sphH : SSet.toTop.obj (SphP n).right ≃ₜ diskQ (n + 1) :=
  (StableAdams.SectionedFibrationClassification.RealizedSmashPower.portSphereLevelHomeo (n + 1)).trans (diskQPow n).symm

theorem sphH_point {k : ℕ} (t : stdSimplex ℝ (Fin (k + 1))) :
    sphH n (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.simplex ((SphP n).point (Opposite.op ⦋k⦌)) t) =
      quotPt (TopCat.disk.{0} (n + 1)) (range (TopCat.diskBoundaryInclusion.{0} (n + 1))) := by
  rw [sphH, Homeomorph.trans_apply, StableAdams.SectionedFibrationClassification.RealizedSmashPower.portSphereLevelHomeo_simplex_point, ← diskQPow_pt,
    Homeomorph.symm_apply_apply]

/-- The pointed `Sing (𝔻 (n+1)/∂𝔻 (n+1))`. -/
abbrev sDiskQ (n : ℕ) : PointedSSet.{0} :=
  ptOf (pointSing (diskQ (n + 1)) (quotPt (TopCat.disk.{0} (n + 1)) (range (TopCat.diskBoundaryInclusion.{0} (n + 1)))))

/-- The underlying map `(S¹)^{∧(n+1)} ⟶ Sing (𝔻 (n+1)/∂𝔻 (n+1))`. -/
def cellSphMap : (SphP n).right ⟶ TopCat.toSSet.obj (diskQ (n + 1)) :=
  sSetTopAdj.unit.app (SphP n).right ≫ TopCat.toSSet.map (TopCat.ofHom (sphH n : C(_, _)))

theorem cellSphP_w : (SphP n).hom ≫ cellSphMap n = (sDiskQ n).hom := by
  unfold cellSphMap
  rw [← Adjunction.homEquiv_unit, ← Adjunction.homEquiv_naturality_left]
  change _ = sSetTopAdj.homEquiv _ _ (TopCat.ofHom (ContinuousMap.const _ _))
  congr 1
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro z
  obtain ⟨k, s, t, rfl⟩ := StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.exists_simplex z
  change sphH n (SSet.toTop.map (SphP n).hom (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.simplex s t)) = _
  rw [StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.simplex_naturality]
  have hs : s = SSet.stdSimplex.const 0 0 (Opposite.op ⦋k⦌) := Subsingleton.elim _ _
  subst hs
  exact sphH_point n t

/-- **The pointed cell-sphere map** `(S¹)^{∧(n+1)} ⟶ Sing (𝔻 (n+1)/∂𝔻 (n+1))`. -/
def cellSphP : SphP n ⟶ sDiskQ n := Under.homMk (cellSphMap n) (cellSphP_w n)

theorem cellSphP_weak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (cellSphP n).right := by
  change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (cellSphMap n)
  refine (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit _).comp ?_
  change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (sphH n))).hom
  unfold StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
  exact StableAdams.SimplicialSpaceRealization.isWeak_of_homeomorph
    (TopCat.homeoOfIso (SSet.toTop.mapIso (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (sphH n)))))

/-! ### Free-zero cell spheres -/

theorem freeCellSph_levelW :
    StableAdams.SectionedFibrationClassification.SymSp.ProjLevel.levelW ((StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).map (cellSphP n)) :=
  StableAdams.ConnectiveComplexKTheory.SymStab.freeMap_levelW_of_weak 0 _ (cellSphP_weak n)

end StableAdams.ConnectiveComplexKTheory.CWTransport
