module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.SmashToSphereBar
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.FaceComparison
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.ConeProductBar
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.WeakEquivalenceIso
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized normalizer action preserves analytic sphere homology

The two realized comparisons from the (E) sphere preserve the action.
On the compactified representation the action of each label belongs to
the path-connected complex general linear group.
-/

open CategoryTheory Simplicial StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel
open scoped Topology unitInterval

noncomputable section
set_option maxHeartbeats 2200000

namespace StableAdams.RankOneFiberDegree

private def compactGLAction (n : ℕ) (a : StableAdams.PolarDeformationRetraction.MatrixUnits n) :
    C(CS (Fin n), CS (Fin n)) :=
  ⟨compactAct a, (compactAct a).continuous⟩

private def compactGLAction_homotopy (n : ℕ) (a : StableAdams.PolarDeformationRetraction.MatrixUnits n) :
    (compactGLAction n a).Homotopy (ContinuousMap.id _) := by
  let γ : Path a 1 := PathConnectedSpace.somePath a 1
  let f : I × CS (Fin n) → StableAdams.PolarDeformationRetraction.MatrixUnits n × CS (Fin n) :=
    fun z => (γ z.1, z.2)
  have hf : Continuous f :=
    (γ.continuous.comp continuous_fst).prodMk continuous_snd
  let act : StableAdams.PolarDeformationRetraction.MatrixUnits n × CS (Fin n) → CS (Fin n) :=
    fun z => compactAct z.1 z.2
  have hact : Continuous act := continuous_compactAct_uncurry (ι := Fin n)
  refine
    { toFun := act ∘ f
      continuous_toFun := hact.comp hf
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }
  · change compactAct (γ 0) x = compactAct a x
    rw [γ.source]
  · change compactAct (γ 1) x = x
    rw [γ.target, compactAct_one]

/-- The pointwise action of a normalizer label on the compactified complex
representation. -/
def compactifiedNormalizerAction (m : ℕ) (g : Pt (NStr SpecC (m + 1))) :
    C(CS (Fin (m + 1)), CS (Fin (m + 1))) :=
  compactGLAction (m + 1) ((rhoN m g)⁻¹)

/-- The compactified normalizer action is homotopic to the identity through
the same complex linear group. -/
def compactifiedNormalizerAction_homotopic_id (m : ℕ) (g : Pt (NStr SpecC (m + 1))) :
    (compactifiedNormalizerAction m g).Homotopy (ContinuousMap.id _) :=
  compactGLAction_homotopy (m + 1) ((rhoN m g)⁻¹)

private theorem fixedParameterContinuous {X G Y : Type}
    [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [UCompactlyGeneratedSpace.{0} X]
    (f : KSpace (X × G) → Y) (hf : Continuous f) (g : G) :
    Continuous fun x : X => f (show KSpace (X × G) from (x, g)) := by
  have h := continuous_toKSpace (fun x : X => (x, g)) (continuous_id.prodMk continuous_const)
  exact hf.comp h

private def realizedSphereAction {P : GradedPermCat (Over SpecC)}
    (B : BlockPres P) (i : ℕ) (g : P.GP i) : C(B.Xr i, B.Xr i) :=
  ⟨fun x => B.actR i x g, fixedParameterContinuous _ (B.continuous_actR i) g⟩

/-- The actual compact realization of the analytic sphere with the
right action of one specified normalizer label. -/
def sphSNRealizedAction (m : ℕ) (g : PSN.GP (m + 1)) :
    C(snBlock.Xr (m + 1), snBlock.Xr (m + 1)) :=
  realizedSphereAction snBlock (m + 1) g

private def sphZ (m : ℕ) : C(enBlock.Xr (m + 1), snBlock.Xr (m + 1)) :=
  ⟨fXr (sphereZHom SpecC) enBlock snBlock (m + 1), continuous_fXr _ _⟩

private theorem sphZ_weak (m : ℕ) : IsCubicalWeakEquivalence (sphZ m) := by
  let e : ContinuousMap.HomotopyEquiv (enBlock.Xr (m + 1)) (snBlock.Xr (m + 1)) :=
    { toFun := (zPowRealEquiv m).toFun
      invFun := (zPowRealEquiv m).invFun
      left_inv := (zPowRealEquiv m).left_inv.map fun H => H.toHomotopy
      right_inv := (zPowRealEquiv m).right_inv.map fun H => H.toHomotopy }
  have h : e.toFun = sphZ m := by
    ext x
    exact zPowRealEquiv_toFun m x
  rw [← h]
  exact isCubicalWeakEquivalence_of_homotopyEquiv e

private def sphTau (m : ℕ) : C(enBlock.Xr (m + 1), CS (Fin (m + 1))) :=
  (xrToCS m).comp (fXrTau m)

private theorem sphTau_weak (m : ℕ) : IsCubicalWeakEquivalence (sphTau m) := by
  let e := (tauHE m).trans (xrToCS_he m)
  have h : e.toFun = sphTau m := by
    ext x
    change (xrToCS_he m).toFun ((tauHE m).toFun x) = _
    rw [xrToCS_he_toFun, tauHE_toFun]
    rfl
  rw [← h]
  exact isCubicalWeakEquivalence_of_homotopyEquiv e

/-- Every label acts as the identity on the normalized singular homology
of the actual realized analytic sphere, in all degrees. -/
theorem sphSNRealizedAction_homology_id (R : Type) [CommRing R] (n m : ℕ)
    (g : PSN.GP (m + 1)) :
    nH R n (TopCat.toSSet.map (TopCat.ofHom (sphSNRealizedAction m g))) = 𝟙 _ := by
  let gE : PEN.GP (m + 1) := g
  let gN : Pt (NStr SpecC (m + 1)) := gE
  let E := TopCat.of (enBlock.Xr (m + 1))
  let S := TopCat.of (snBlock.Xr (m + 1))
  let C₀ := TopCat.of (CS (Fin (m + 1)))
  let a : E ⟶ E := TopCat.ofHom (realizedSphereAction enBlock (m + 1) gE)
  let b : S ⟶ S := TopCat.ofHom (sphSNRealizedAction m g)
  let c : C₀ ⟶ C₀ := TopCat.ofHom (compactifiedNormalizerAction m gN)
  let z : E ⟶ S := TopCat.ofHom (sphZ m)
  let t : E ⟶ C₀ := TopCat.ofHom (sphTau m)
  have hz : a ≫ z = z ≫ b := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change fXr (sphereZHom SpecC) enBlock snBlock (m + 1) (enBlock.actR (m + 1) x gE) =
      snBlock.actR (m + 1) (fXr (sphereZHom SpecC) enBlock snBlock (m + 1) x) g
    have hg : fGAn (sphereZHom SpecC) gE = g := by
      apply (ptE _).injective
      rw [fGAn, Equiv.apply_symm_apply]
      change ptE _ gE ≫ 𝟙 _ = ptE _ g
      exact Category.comp_id _
    rw [fXr_actR, hg]
  have ht : a ≫ t = t ≫ c := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact xrTau_act m x gN
  have hc : nH R n (TopCat.toSSet.map c) = 𝟙 _ := by
    have h := TopCat.Homotopy.toSSet (f := c) (g := 𝟙 C₀)
      (compactifiedNormalizerAction_homotopic_id m gN)
    have h' := nH_eq_of_homologyMap_eq R n (h.congr_homologyMap (ModuleCat.of R R) n)
    change nH R n (TopCat.toSSet.map c) = nH R n (TopCat.toSSet.map (𝟙 C₀)) at h'
    rw [TopCat.toSSet.map_id, nH_id] at h'
    exact h'
  let eT := weakSingularHomologyIso R n t (sphTau_weak m)
  let eZ := weakSingularHomologyIso R n z (sphZ_weak m)
  have ha : nH R n (TopCat.toSSet.map a) = 𝟙 _ := by
    apply (cancel_mono eT.hom).mp
    change nH R n (TopCat.toSSet.map a) ≫ nH R n (TopCat.toSSet.map t) =
      𝟙 _ ≫ nH R n (TopCat.toSSet.map t)
    rw [← nH_comp, ← TopCat.toSSet.map_comp, ht, TopCat.toSSet.map_comp, nH_comp,
      hc, Category.comp_id, Category.id_comp]
  change nH R n (TopCat.toSSet.map b) = 𝟙 _
  apply (cancel_epi eZ.hom).mp
  change nH R n (TopCat.toSSet.map z) ≫ nH R n (TopCat.toSSet.map b) =
    nH R n (TopCat.toSSet.map z) ≫ 𝟙 _
  rw [← nH_comp, ← TopCat.toSSet.map_comp, ← hz, TopCat.toSSet.map_comp, nH_comp,
    ha, Category.id_comp, Category.comp_id]

end StableAdams.RankOneFiberDegree
