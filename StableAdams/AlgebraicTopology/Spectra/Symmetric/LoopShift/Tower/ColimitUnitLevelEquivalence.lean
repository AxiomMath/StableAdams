module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitUnitHomotopyGroup
import Aesop.Main
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.RealizedLoopShift
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitLevelFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.LevelKan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `r_{R^∞ E}` is a level weak equivalence

* `loop_weak`: for a map `h : Y ⟶ Y'` of pointed Kan simplicial sets which is bijective on every
  positive realized homotopy group at the base point, `Map_*(C, h)` is a weak equivalence (`rEv1P_weak`, `rEv1_post`, `isWeakHomotopyEquivalence_pathPost`);
* `RInf_isLevelKan`: `R^∞` of a level-Kan spectrum is level-Kan (filtered colimits of level
  fibrations, `levelF_colimMap_filtered`);
* `PhiIso : R^∞ E ≅ R (R^∞ E)` (the shifted-colimit isomorphism `colimMap betaT` followed by the
  preservation isomorphism `kap`);
* `rMap_RInf_conj`: `r_{R^∞E} = Φ ≫ R(r_{R^∞E}) ≫ twist ≫ R(Φ⁻¹)` (naturality of `r`,
  `rMap_R_eq`);
* `levR_weak`: level `n` of `R(r_{R^∞E})` is weak (`Lc_natural`, `loop_weak` at level
  `n + 1` from `RInfLevel.rInf_level_bijective`);
* **`rMap_RInf_levelW`**: for the level-Kan `E` receiving a level weak `F_0 K ⟶ E`, `r_{R^∞ E}` is a
  level weak equivalence.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RInfOmega

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
open StableAdams.ConnectiveComplexKTheory.SymStab.RTwistIter StableAdams.ConnectiveComplexKTheory.SymStab.TowerPi
open StableAdams.ConnectiveComplexKTheory.SymStab.RInfLevel StableAdams.ConnectiveComplexKTheory.SymStab.RealizedLoopShiftTwist

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle

/-- **Loop maps of pointed Kan simplicial sets are detected on positive homotopy groups at the base
point.** -/
theorem loop_weak {Y Y' : PointedSSet.{0}} [SSet.KanComplex Y.right] [SSet.KanComplex Y'.right]
    (h : Y ⟶ Y')
    (hb : ∀ k : ℕ, Function.Bijective (hπMap (k + 1) (rmap (PointedSSet.toSimplicialPointed.map h)))) :
    SSetW.IsWeakEquivalence ((ihom C).map h).right := by
  let g : C(SSet.toTop.obj Y.right, SSet.toTop.obj Y'.right) := (SSet.toTop.map h.right).hom
  have hg : g (TwistCube.rbase Y) = TwistCube.rbase Y' := by
    have h0 := (rmap (PointedSSet.toSimplicialPointed.map h)).map_pt
    change g (PtSSet.realBase (PointedSSet.toSimplicialPointed.obj Y)) =
      PtSSet.realBase (PointedSSet.toSimplicialPointed.obj Y') at h0
    rwa [realBase_U, realBase_U] at h0
  have hpos : ∀ k : ℕ, Function.Bijective (homotopyGroupMap (Fin (k + 1)) g (TwistCube.rbase Y)) := by
    intro k
    have h1 := (StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak.bijective_hgMap_iff (N := Fin (k + 1))
      (rmap (PointedSSet.toSimplicialPointed.map h)).f
      (rmap (PointedSSet.toSimplicialPointed.map h)).map_pt).1 (hb k)
    change Function.Bijective (homotopyGroupMap (Fin (k + 1)) g
      (PtSSet.realBase (PointedSSet.toSimplicialPointed.obj Y))) at h1
    rwa [realBase_U] at h1
  have hP := StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak.isWeakHomotopyEquivalence_pathPost g hg hpos
  have hsq : (rEv1P Y').comp (SSet.toTop.map ((ihom C).map h).right).hom =
      (pathPost g hg).comp (rEv1P Y) := by
    ext w t
    exact TwistIter.rEv1_post h w t
  have hc : IsWeakHomotopyEquivalence ((rEv1P Y').comp (SSet.toTop.map ((ihom C).map h).right).hom) := by
    rw [hsq]
    exact hP.comp (rEv1P_weak Y)
  exact (IsWeakHomotopyEquivalence.comp_iff_left (rEv1P_weak Y')).1 hc

/-- Level fibrations are closed under composition. -/
lemma levelF_comp {X Y Z : SymmetricSpectrum} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : levelF f)
    (hg : levelF g) : levelF (f ≫ g) := fun n => by
  change SSet.modelCategoryQuillen.J.rlp ((levF n).map (f ≫ g))
  rw [Functor.map_comp]
  exact MorphismProperty.comp_mem _ _ _ (hf n) (hg n)

/-- Isomorphisms are level fibrations. -/
lemma levelF_of_isIso {X Y : SymmetricSpectrum} (f : X ⟶ Y) [IsIso f] : levelF f := fun _ =>
  MorphismProperty.rlp_of_isIso _ _

/-- **`R^∞` of a level-Kan spectrum is level-Kan.** -/
theorem RInf_isLevelKan {E : SymmetricSpectrum} (hE : IsLevelKan E) : IsLevelKan (RInf E) := by
  let T : ℕ ⥤ SymmetricSpectrum := (Functor.const ℕ).obj (⊤_ SymmetricSpectrum)
  let p : rTower E ⟶ T := { app := fun _ => terminal.from _ }
  have hp : levelF (colimMap p) :=
    levelF_colimMap_filtered p (fun j => Rpow_isLevelKan j hE)
  have hT : IsIso (terminal.from (colimit T)) := by
    refine ⟨colimit.ι T 0, colimit.hom_ext fun j => ?_, terminal.hom_ext _ _⟩
    have hw : colimit.ι T 0 = colimit.ι T j := by
      rw [← colimit.w T (homOfLE (Nat.zero_le j))]
      exact Category.id_comp _
    rw [Category.comp_id, ← Category.assoc,
      show colimit.ι T j ≫ terminal.from (colimit T) = 𝟙 _ from terminal.hom_ext _ _,
      Category.id_comp, hw]
  have e : terminal.from (RInf E) = colimMap p ≫ terminal.from (colimit T) := terminal.hom_ext _ _
  change levelF (terminal.from (RInf E))
  rw [e]
  exact levelF_comp hp (levelF_of_isIso _)

variable (E : SymmetricSpectrum)

theorem isIso_colimMap_betaT : IsIso (colimMap (betaT E)) :=
  isIso_colimMap_shift (rTower E) (betaT E) (fun i => by rw [betaT_app, rTower_map_succ])

/-- `Φ : R^∞ E ≅ R (R^∞ E)`. -/
def PhiIso : RInf E ≅ (ihom F1C).obj (RInf E) :=
  @asIso _ _ _ _ (colimMap (betaT E)) (isIso_colimMap_betaT E) ≪≫ kap (ihom F1C) (cmpT E)

/-- **`r_{R^∞ E} = Φ ≫ R(r_{R^∞ E}) ≫ twist ≫ R(Φ⁻¹)`.** -/
theorem rMap_RInf_conj :
    rMap (RInf E) = (PhiIso E).hom ≫ (ihom F1C).map (rMap (RInf E)) ≫
      (RTwist.twist (RInf E)).hom ≫ (ihom F1C).map (PhiIso E).inv := by
  calc rMap (RInf E) = rMap (RInf E) ≫ (ihom F1C).map ((PhiIso E).hom ≫ (PhiIso E).inv) := by
        rw [Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
    _ = (rMap (RInf E) ≫ (ihom F1C).map (PhiIso E).hom) ≫ (ihom F1C).map (PhiIso E).inv := by
        rw [Functor.map_comp, Category.assoc]
    _ = ((PhiIso E).hom ≫ rMap ((ihom F1C).obj (RInf E))) ≫ (ihom F1C).map (PhiIso E).inv := by
        rw [rMap_nat]
    _ = _ := by
        rw [RTwist.rMap_R_eq]
        simp only [Category.assoc]

/-- The underlying simplicial map of an isomorphism of pointed simplicial sets is weak. -/
lemma right_weak {X Y : PointedSSet.{0}} (e : X ≅ Y) : SSetW.IsWeakEquivalence e.hom.right :=
  @SSetW.isWeakEquivalence_of_isIso _ _ e.hom.right
    ⟨e.inv.right, by rw [← Under.comp_right, e.hom_inv_id]; rfl,
      by rw [← Under.comp_right, e.inv_hom_id]; rfl⟩

/-- Level `n` of an isomorphism is weak. -/
lemma lev_weak_of_isIso {X Y : SymmetricSpectrum} (f : X ⟶ Y) [IsIso f] (n : ℕ) :
    SSetW.IsWeakEquivalence (lev n f) :=
  SSetW.isWeakEquivalence_of_isIso _

/-- **Level `n` of `R(r_{R^∞E})` is weak.** -/
theorem levR_weak (K : PointedSSet.{0}) (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E)
    (hf : levelW f) (hE : IsLevelKan E) (n : ℕ) :
    SSetW.IsWeakEquivalence (lev n ((ihom F1C).map (rMap (RInf E)))) := by
  have hK := RInf_isLevelKan hE
  have : SSet.KanComplex ((evSpectrum (n + 1)).obj (RInf E)).right := kanComplex_of_isLevelKan hK (n + 1)
  have : SSet.KanComplex ((evSpectrum (n + 1)).obj ((ihom F1C).obj (RInf E))).right :=
    kanComplex_of_isLevelKan (R_isLevelKan hK) (n + 1)
  have hL := loop_weak ((evSpectrum (n + 1)).map (rMap (RInf E)))
    (fun k => rInf_level_bijective E K f hf hE (n + 1) k)
  have hsq := congrArg Under.Hom.right (Lc_natural n (rMap (RInf E)))
  rw [Under.comp_right, Under.comp_right] at hsq
  have hc : SSetW.IsWeakEquivalence ((Lc n (RInf E)).hom.right ≫
      (Ωs.map ((evSpectrum (n + 1)).map (rMap (RInf E)))).right) :=
    (right_weak (Lc n (RInf E))).comp hL
  rw [← hsq] at hc
  exact SSetW.IsWeakEquivalence.of_comp_left (right_weak (Lc n ((ihom F1C).obj (RInf E)))) hc

/-- **`r_{R^∞ E}` is a level weak equivalence**, for the level-Kan `E` receiving a level weak
`F_0 K ⟶ E`. -/
theorem rMap_RInf_levelW (K : PointedSSet.{0}) (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E)
    (hf : levelW f) (hE : IsLevelKan E) : levelW (rMap (RInf E)) := by
  intro n
  rw [rMap_RInf_conj, lev, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact (lev_weak_of_isIso _ n).comp ((levR_weak E K f hf hE n).comp
    ((lev_weak_of_isIso _ n).comp (lev_weak_of_isIso _ n)))

end StableAdams.ConnectiveComplexKTheory.SymStab.RInfOmega
