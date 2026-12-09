module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.RankFiber
public import StableAdams.AlgebraicTopology.SingularHomology.FiberDecomposition
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.IntegralHomology
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.ArithmeticLocalization
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FiniteProduct
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.TelescopeLeg
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiber
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiberUniverseZero
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.RankFiberConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.ConeModel
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.HomologyFinitelyGenerated
import StableAdams.AlgebraicTopology.KTheory.BU.SimplyConnected
import StableAdams.AlgebraicTopology.KTheory.Telescope.HomologyDirectSum
import StableAdams.AlgebraicTopology.KTheory.Telescope.HomologyStableRange
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.WeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.RectificationHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual virtual rank fibres of `sGamma(𝟏)` are simply connected with finitely generated integral homology

* `SCFG K`: simply connected realization and finitely generated integral homology in every degree;
  `scfg_of_iso`, **`scfg_fwd`**, **`scfg_bwd`** (transfer along a weak equivalence in either direction:
  `simplyConnectedSpace_realization_of_weq`, `scRev`, `isIso_homologyMap_of_weak`);
* **`fgm_Ginf`**: `H_k(Sing G∞(n); ℤ)` is finitely generated (`classifyingComparison n` and the integral
  `fgm_BU`); **`scfg_BUst`**: `Sing BU_st` is `SCFG` (`sc_sing`, `simplyConnectedSpace_BUst`,
  `nonempty_hBUst_addEquiv_stage`);
* **`scfg_fib_sRank_one`**, **`hasGoodFib_sRank`**: every rank fibre of `sGamma(𝟏)` is `SCFG`, and
  every rank fibre of every `sGamma(X)` is in the `HasGoodFib` domain of the `𝒫_p` theorems.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

/-- Simply connected realization and finitely generated integral homology in every degree. -/
def SCFG (K : SSet.{0}) : Prop :=
  SimplyConnectedSpace (SSet.toTop.obj K) ∧ ∀ k, FGM (K.homology intCoeff k)

lemma fgm_of_weak {K L : SSet.{0}} (f : K ⟶ L) (hf : SSetW.IsWeakEquivalence f) (k : ℕ) :
    FGM (K.homology intCoeff k) ↔ FGM (L.homology intCoeff k) := by
  have := RectBar.isIso_homologyMap_of_weak f hf k
  exact fgm_iff_of_linearEquiv (asIso (SSet.homologyMap f intCoeff k)).toLinearEquiv

/-- **Forward transfer along a weak equivalence.** -/
theorem scfg_fwd {K L : SSet.{0}} (f : K ⟶ L) (hf : SSetW.IsWeakEquivalence f) (h : SCFG K) : SCFG L := by
  obtain ⟨hs, hg⟩ := h
  exact ⟨StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle.simplyConnectedSpace_realization_of_weq f hf,
    fun k => (fgm_of_weak f hf k).1 (hg k)⟩

/-- **Backward transfer along a weak equivalence.** -/
theorem scfg_bwd {K L : SSet.{0}} (f : K ⟶ L) (hf : SSetW.IsWeakEquivalence f) (h : SCFG L) : SCFG K := by
  obtain ⟨hs, hg⟩ := h
  exact ⟨StableAdams.ArithmeticFractureSquare.DiskSphere.scRev (SSet.toTop.map f).hom
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence hf),
    fun k => (fgm_of_weak f hf k).2 (hg k)⟩

theorem scfg_of_iso {K L : SSet.{0}} (e : K ≅ L) (h : SCFG L) : SCFG K :=
  scfg_bwd e.hom (SSetW.isWeakEquivalence_of_isIso _) h

/-- **`H_k(Sing G∞(n); ℤ)` is finitely generated.** -/
theorem fgm_Ginf (n k : ℕ) : FGM ((TopCat.toSSet.obj (TopCat.of (Ginf n))).homology intCoeff k) := by
  have h := fgm_BU n (Fin n) (Fintype.card_fin n) k
  have h1 := (fgm_of_weak (bundleProj (frameAction n)) (classifyingComparison n).1 k).2 h
  exact (fgm_of_weak (rightLeg n) (classifyingComparison n).2 k).1 h1

/-- **`Sing BU_st` is simply connected with finitely generated integral homology.** -/
theorem scfg_BUst : SCFG (TopCat.toSSet.obj (TopCat.of BUst)) := by
  refine ⟨StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop.sc_sing (TopCat.of BUst), fun k => ?_⟩
  obtain ⟨e⟩ := nonempty_hBUst_addEquiv_stage k k (by omega)
  exact (fg_iff_of_addEquiv e).2 (fgm_Ginf k k)

/-! ### The ranks along the zigzag `sGamma(𝟏) ≅ B_sing S⁻¹𝒰 ← B_sing 𝒯fr → Sing T` -/

/-- Level one of `sGamma`. -/
abbrev X0 : SSet.{0} := PtSSet.toSSet.obj (sGamma.obj.obj (FinPt.of 1))

/-- The actual integral rank of `sGamma(𝟏)`, as a locally constant map. -/
def rho0 : X0 ⟶ cst ℤ where
  app K := ↾fun σ => (rk sRank σ).1 1
  naturality K K' θ := by
    ext σ
    exact congrArg (fun v : Vec ℤ (FinPt.of 1) => v.1 1) (rk_map sRank θ σ)

/-- The identification `sGamma(𝟏) ≅ B_sing S⁻¹𝒰`. -/
abbrev I1 : X0 ≅ sContPermCat.toContArrowCat.singNerve := StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.oneSingIso sContPermCat

/-- The rank on `B_sing S⁻¹𝒰`. -/
abbrev rho1 : sContPermCat.toContArrowCat.singNerve ⟶ cst ℤ := I1.inv ≫ rho0

/-- The left leg `B_sing 𝒯fr ⟶ B_sing S⁻¹𝒰`. -/
abbrev gL : frCat.singNerve ⟶ sContPermCat.toContArrowCat.singNerve := (frForget.comp telValF).singNerveMap

/-- The rank on `B_sing 𝒯fr`. -/
abbrev rho2 : frCat.singNerve ⟶ cst ℤ := gL ≫ rho1

lemma rho1_vertex (τ : sContPermCat.toContArrowCat.singNerve _⦋0⦌) :
    rho1.app _ τ = sRho (vtx sContPermCat.toContArrowCat τ) := by
  have h := sPi0Rank_mk (I1.inv.app _ τ)
  rw [sPi0Rank, SSet.mapπ₀_mk] at h
  refine (show rho1.app _ τ = _ from h).trans ?_
  congr 2
  exact congrArg (fun φ => φ.app (op ⦋0⦌) τ) I1.inv_hom_id

/-- The `Sing` of the virtual-rank components of the telescope. -/
abbrev FT (z : ℤ) : SSet.{0} := TopCat.toSSet.obj (TopCat.of (Fibre vrankC z))

/-- `∐_z Sing(T_z) ⟶ Sing T`. -/
def jTHom : StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj.SigmaSS FT ⟶ TopCat.toSSet.obj (TopCat.of Tel) where
  app K := ↾fun e => (singFibreIncl vrankC e.1).app K e.2
  naturality K K' θ := by
    ext e
    exact NatTrans.naturality_apply (singFibreIncl vrankC e.1) θ e.2

instance : IsIso jTHom := by
  have : ∀ K, IsIso (jTHom.app K) := fun K => (isIso_iff_bijective _).2 (singFibre_bijective vrankC K)
  exact NatIso.isIso_of_isIso_app _

/-- **`Sing T = ∐_z Sing(T_z)`** (`singFibre_bijective`). -/
abbrev jT : StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj.SigmaSS FT ≅ TopCat.toSSet.obj (TopCat.of Tel) := asIso jTHom

/-- The index rank. -/
def rhoS : StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj.SigmaSS FT ⟶ cst ℤ where
  app K := ↾fun e => e.1
  naturality _ _ _ := rfl

/-- The virtual rank on `Sing T`. -/
abbrev rho3 : TopCat.toSSet.obj (TopCat.of Tel) ⟶ cst ℤ := jT.inv ≫ rhoS

lemma rho3_eval {K : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (TopCat.of Tel)).obj K)
    (t : stdSimplex ℝ (Fin (K.unop.len + 1))) : rho3.app K σ = vrank ((TopCat.of Tel).toSSetObjEquivSet K σ t) := by
  have e1 : σ = jTHom.app K (jT.inv.app K σ) := (congrFun (congrArg (fun φ => (φ.app K : _ → _)) jT.inv_hom_id) σ).symm
  generalize jT.inv.app K σ = e at e1 ⊢
  subst e1
  have h : rho3.app K (jTHom.app K e) = e.1 := by
    change rhoS.app K (jT.inv.app K (jT.hom.app K e)) = _
    rw [Iso.hom_inv_id_app_apply]
    rfl
  exact h.trans (((TopCat.of (Fibre vrankC e.1)).toSSetObjEquivSet K e.2 t).2).symm

/-- **The telescope leg preserves the rank.** -/
theorem frTelMap_rank : frTelMap ≫ rho3 = rho2 := by
  refine rank_ext _ _ fun x => ?_
  rw [eq_singBase frCat x]
  obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) := inferInstance
  change rho3.app _ (frTelMap.app _ _) = rho1.app _ (gL.app _ _)
  rw [rho3_eval _ t, rho1_vertex]
  rfl

/-! ### Restricting the zigzag to the rank fibres -/

section Iso

variable {D : Type} {X Y : SSet.{0}} {ρX : X ⟶ cst D} {ρY : Y ⟶ cst D}

/-- An isomorphism over the ranks restricts to isomorphisms of fibres. -/
def rfibIso (e : X ≅ Y) (h : e.hom ≫ ρY = ρX) (d : D) : rfib ρX d ≅ rfib ρY d where
  hom := rfibMap e.hom h d
  inv := rfibMap e.inv (by rw [← h, Iso.inv_hom_id_assoc]) d
  hom_inv_id := by
    ext K σ
    refine Subtype.ext ?_
    change e.inv.app K (e.hom.app K σ.1) = σ.1
    exact Iso.hom_inv_id_app_apply e K σ.1
  inv_hom_id := by
    ext K σ
    refine Subtype.ext ?_
    change e.hom.app K (e.inv.app K σ.1) = σ.1
    exact Iso.inv_hom_id_app_apply e K σ.1

end Iso

/-- The rank-`z` fibre of the index rank is the `Sing` of the virtual-rank component. -/
def rfibSIso (z : ℤ) : FT z ≅ rfib rhoS z where
  hom := { app := fun K => ↾fun τ => ⟨⟨z, τ⟩, rfl⟩, naturality := fun _ _ _ => rfl }
  inv := { app := fun K => ↾fun σ => (σ.2 ▸ σ.1.2 : (FT z).obj K)
           naturality := fun K K' θ => by
             ext ⟨⟨d, τ⟩, h⟩
             change d = z at h
             subst h
             rfl }
  hom_inv_id := rfl
  inv_hom_id := by
    ext K ⟨⟨d, τ⟩, h⟩
    change d = z at h
    subst h
    rfl

/-- **Every virtual-rank fibre of `Sing T` is `SCFG`** (`fibreStableHomeo`, `scfg_BUst`). -/
theorem scfg_rfib3 (z : ℤ) : SCFG (rfib rho3 z) := by
  have e1 : rfib rho3 z ≅ rfib rhoS z := rfibIso jT.symm (by rfl) z
  have e2 : FT z ≅ TopCat.toSSet.obj (TopCat.of BUst) :=
    TopCat.toSSet.mapIso (TopCat.isoOfHomeo (fibreStableHomeo z))
  exact scfg_of_iso (e1 ≪≫ (rfibSIso z).symm ≪≫ e2) scfg_BUst

/-- **Every rank fibre of `B_sing 𝒯fr` is `SCFG`** (weak `frTelMap`, `frTelMap_rank`). -/
theorem scfg_rfib2 (z : ℤ) : SCFG (rfib rho2 z) :=
  scfg_bwd (rfibMap frTelMap frTelMap_rank z) (rfibMap_weak frTelMap frTelMap_rank frZigzag_weak.1 z) (scfg_rfib3 z)

/-- **Every rank fibre of `B_sing S⁻¹𝒰` is `SCFG`** (weak `B_sing(𝒯fr → S⁻¹𝒰)`). -/
theorem scfg_rfib1 (z : ℤ) : SCFG (rfib rho1 z) :=
  scfg_fwd (rfibMap gL rfl z) (rfibMap_weak gL rfl frZigzag_weak.2 z) (scfg_rfib2 z)

/-- **Every rank fibre of `sGamma(𝟏)` under `rho0` is `SCFG`.** -/
theorem scfg_rfib0 (z : ℤ) : SCFG (rfib rho0 z) :=
  scfg_of_iso (rfibIso I1 (Iso.hom_inv_id_assoc _ _) z) (scfg_rfib1 z)

/-- The actual rank fibre `fib sRank 𝟏 v` as a `rho0`-fibre. -/
def fibSIso (v : Vec ℤ (FinPt.of 1)) : fib sRank (FinPt.of 1) v ≅ rfib rho0 (v.1 1) where
  hom := { app := fun K => ↾fun σ => ⟨σ.1, congrArg (fun w : Vec ℤ (FinPt.of 1) => w.1 1) σ.2⟩
           naturality := fun _ _ _ => rfl }
  inv := { app := fun K => ↾fun σ => ⟨σ.1, vec_one_ext ℤ σ.2⟩
           naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **Every actual rank fibre of `sGamma(𝟏)`, including the rank-zero virtual fibre, is `SCFG`.** -/
theorem scfg_fib_sRank_one (v : Vec ℤ (FinPt.of 1)) : SCFG (fib sRank (FinPt.of 1) v) :=
  scfg_of_iso (fibSIso v) (scfg_rfib0 _)

/-! ### All arities -/

/-- `SCFG` gives the universe-one `GoodU`. -/
theorem goodU_of_scfg (A : SSet.{0}) (h : SCFG A) : StableAdams.ArithmeticFractureSquare.DiskSphere.GoodU A := by
  obtain ⟨hs, hg⟩ := h
  exact ⟨(StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.realULiftHomeo.{1, 0} A).toHomotopyEquiv.simplyConnectedSpace,
    fun k => (finite_singH_ulift_iff A k).2 (hg k)⟩

/-- **Every rank fibre of every `sGamma(X)` is `GoodU`** (`segFib_sGamma_weak`, `goodU_PiS`). -/
theorem goodU_fib_sRank (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) (v : Vec ℤ X) : StableAdams.ArithmeticFractureSquare.DiskSphere.GoodU (fib sRank X v) := by
  obtain ⟨n⟩ := X
  have hP : StableAdams.ArithmeticFractureSquare.DiskSphere.GoodU (piFib sRank n v) :=
    goodU_PiS (fun j => fib sRank (FinPt.of 1) (push (FinPt.proj n j) v)) fun j =>
      goodU_of_scfg _ (scfg_fib_sRank_one _)
  exact StableAdams.ArithmeticFractureSquare.DiskSphere.goodU_of_weq (SSet.uliftFunctor.{1, 0}.map (segFib sRank n v))
    (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (segFib_sGamma_weak n v)) hP

/-- **Every actual rank fibre of every `sGamma(X)` is in the domain of the `𝒫_p` theorems.** -/
theorem hasGoodFib_sRank (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) (v : Vec ℤ X) : HasGoodFib (fib sRank X v) := by
  obtain ⟨x⟩ := vertex_fib_sRank X v
  exact hasGoodFib_of_goodU _ (goodU_fib_sRank X v) x

end StableAdams.AlgebraicPermutativeCategories.RankLocal
