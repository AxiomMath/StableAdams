module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.FrameActionToGrassmannian
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stabilization of the classifying comparison

Prepending a unit line, on frames and on labels, is an internal functor `stabAct n : W_n → W_{n+1}` of the frame
action categories (`(V, u) ↦ (diag(1, V), diag(1, u))`). It is compatible with both legs of the classifying zigzag
`singBar U(n) ← W_n → Sing G∞(n)`:

* **`bundleProj_stab`**: over the left leg it is the bar map of `sU = diag(1, -)`;
* **`rightLeg_stab`**: over the right leg it is `Sing (sInf)`, the prepend-unit stabilization of `G∞`;
* `idMap f`, `idSingIso_natural`: the identity internal category is functorial and its singular-nerve
  identification is natural.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Topology StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable (n : ℕ)

/-- **Prepending a unit line on the frame action category.** -/
def stabAct : ContArrowFunctor (frameAction n).actionCat (frameAction (n + 1)).actionCat where
  obMap := sFinf
  morMap p := show Finf (n + 1) × UG (Fin (n + 1)) from
    (sFinf (show Finf n × UG (Fin n) from p).1, sU n (show Finf n × UG (Fin n) from p).2)
  continuous_obMap := continuous_sFinf
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (Finf n × UG (Fin n)))
      (Finf (n + 1) × UG (Fin (n + 1))) _).1
      ((continuous_sFinf.comp (continuous_fst.comp continuous_kspace_val)).prodMk
        ((continuous_sU n).comp (continuous_snd.comp continuous_kspace_val)))
  src_morMap _ := rfl
  tgt_morMap p := (actInf_sFinf _ _).symm
  morMap_ident a := by
    change ((sFinf a, sU n 1) : Finf (n + 1) × UG (Fin (n + 1))) = (sFinf a, 1)
    rw [map_one]
  morMap_comp f g _ := by
    change ((_, sU n ((show Finf n × UG (Fin n) from f).2 * (show Finf n × UG (Fin n) from g).2)) :
      Finf (n + 1) × UG (Fin (n + 1))) = (_, sU n _ * sU n _)
    rw [map_mul]
    rfl

/-- The stabilization lies over the bar map of `sU`. -/
theorem stab_actionProj :
    (stabAct n).comp (actionProj (frameAction (n + 1))) =
      (actionProj (frameAction n)).comp (barFunctor (sU n) (continuous_sU n)) :=
  ContArrowFunctor.ext' rfl rfl

/-- **Left leg**: `W_n → W_{n+1}` lies over `singBar (sU)`. -/
theorem bundleProj_stab :
    (stabAct n).singNerveMap ≫ bundleProj (frameAction (n + 1)) =
      bundleProj (frameAction n) ≫ singBarMap (sU n) (continuous_sU n) :=
  (ContArrowFunctor.singNerveMap_comp _ _).symm.trans
    ((congrArg ContArrowFunctor.singNerveMap (stab_actionProj n)).trans (ContArrowFunctor.singNerveMap_comp _ _))

/-! ### The identity internal category is functorial -/

section IdMap

variable {Y Y' : Type} [TopologicalSpace Y] [UCompactlyGeneratedSpace.{0} Y] [T2Space Y]
  [TopologicalSpace Y'] [UCompactlyGeneratedSpace.{0} Y'] [T2Space Y']

/-- The internal functor `idCat Y → idCat Y'` of a continuous map. -/
def idMap (f : C(Y, Y')) : ContArrowFunctor (idCat Y) (idCat Y') where
  obMap := f
  morMap := f
  continuous_obMap := f.continuous
  continuous_morMap := f.continuous
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- **The identification `Sing_nerve (idCat Y) ≅ Sing Y` is natural.** -/
theorem idSingIso_natural (f : C(Y, Y')) :
    (idMap f).singNerveMap ≫ (idSingIso (Y := Y')).hom =
      (idSingIso (Y := Y)).hom ≫ TopCat.toSSet.map (TopCat.ofHom f) := by
  ext K σ
  apply (TopCat.toSSetObjEquiv (TopCat.of Y') K).injective
  exact ContinuousMap.ext fun _ => rfl

end IdMap

/-- The stabilization lies over `sInf`. -/
theorem stab_qFunctor :
    (stabAct n).comp (qFunctor (n + 1)) = (qFunctor n).comp (idMap ⟨sInf, continuous_sInf⟩) :=
  ContArrowFunctor.ext' (funext qInf_sFinf) (funext fun p => qInf_sFinf (show Finf n × UG (Fin n) from p).1)

/-- **Right leg**: `W_n → W_{n+1}` lies over `Sing (sInf) : Sing G∞(n) → Sing G∞(n+1)`. -/
theorem rightLeg_stab :
    (stabAct n).singNerveMap ≫ rightLeg (n + 1) =
      rightLeg n ≫ TopCat.toSSet.map (TopCat.ofHom ⟨sInf, continuous_sInf⟩) := by
  rw [rightLeg, rightLeg, ← Category.assoc, ← ContArrowFunctor.singNerveMap_comp, stab_qFunctor,
    ContArrowFunctor.singNerveMap_comp, Category.assoc, idSingIso_natural, Category.assoc]

end StableAdams.ConnectiveComplexKTheory.KGeom
