module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.PreservesSequentialColimit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitMapHomotopyGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `r_{R^∞ E}` on positive realized homotopy groups at the base point

* `rInf_factor` (generic): a map `colim T ⟶ R (colim T)` agreeing on coprojections with
  `ρ_i ≫ R(ι_i)` factors as `colimMap α ≫ κ` with `κ` the isomorphism of the preserved colimit;
* `map_colimMap_eq` (generic): a colimit-preserving functor carries `colimMap α` to
  `colimMap (α ▷ G)` up to the preservation isomorphisms;
* `cmpT`: the tower isomorphism `R^• E ⋙ R ≅ R^{•+1} E` given by `cmpR`;
* **`rMap_RInf_eq`**: `r_{R^∞E} = colimMap alphaT ≫ κ`, `κ` an isomorphism (`R` preserves
  sequential colimits, `RColim.R_preserves`);
* **`rInf_level_bijective`**: for the level-Kan `E` receiving a level weak `F_0K ⟶ E`, every level of
  `r_{R^∞E}` is bijective on every positive realized homotopy group at the base point (`colim_alpha_bijective`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RInfLevel

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
open StableAdams.ConnectiveComplexKTheory.SymStab.RTwistIter StableAdams.ConnectiveComplexKTheory.SymStab.TowerPi

attribute [-instance] CategoryTheory.catToReflQuiver

section Generic

variable {C : Type*} [Category C] (R : C ⥤ C) {T S : ℕ ⥤ C} [HasColimit T] [HasColimit S]
  [PreservesColimit T R]

/-- The comparison `colim S ≅ R (colim T)` for `w : T ⋙ R ≅ S` (generic). -/
def kap (w : T ⋙ R ≅ S) : colimit S ≅ R.obj (colimit T) :=
  (HasColimit.isoOfNatIso w).symm ≪≫ (preservesColimitIso R T).symm

theorem rInf_factor (w : T ⋙ R ≅ S) (α : T ⟶ S) (ρ : ∀ i, T.obj i ⟶ R.obj (T.obj i))
    (hα : ∀ i, α.app i = ρ i ≫ w.hom.app i) (rX : colimit T ⟶ R.obj (colimit T))
    (hr : ∀ i, colimit.ι T i ≫ rX = ρ i ≫ R.map (colimit.ι T i)) :
    rX = colimMap α ≫ (kap R w).hom := by
  apply colimit.hom_ext
  intro i
  rw [hr, kap, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ι_colimMap_assoc, hα, Category.assoc,
    HasColimit.isoOfNatIso_ι_inv_assoc]
  rw [← Category.assoc (w.hom.app i), Iso.hom_inv_id_app, Category.id_comp,
    ι_preservesColimitIso_inv]

end Generic

theorem map_colimMap_eq {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {T S : ℕ ⥤ C}
    [HasColimit T] [HasColimit S] [HasColimit (T ⋙ G)] [HasColimit (S ⋙ G)]
    [PreservesColimit T G] [PreservesColimit S G] (α : T ⟶ S) :
    G.map (colimMap α) = (preservesColimitIso G T).hom ≫
      colimMap (Functor.whiskerRight α G) ≫ (preservesColimitIso G S).inv := by
  rw [← Iso.inv_comp_eq]
  apply colimit.hom_ext
  intro i
  rw [ι_preservesColimitIso_inv_assoc, ← G.map_comp, ι_colimMap, ι_colimMap_assoc,
    Functor.whiskerRight_app, ι_preservesColimitIso_inv, G.map_comp]

variable (E : SymmetricSpectrum)

/-- The tower maps `cmpR i E : R (R^i E) ⟶ R^{i+1} E`. -/
def cmpTHom : rTower E ⋙ ihom F1C ⟶ sh E :=
  NatTrans.ofSequence (fun i => (cmpR i E).hom) (fun i => by
    rw [Functor.comp_map, rTower_map_succ, sh_map_succ]
    exact cmpR_natural i (rMap E))

lemma cmpTHom_app (i : ℕ) : (cmpTHom E).app i = (cmpR i E).hom :=
  NatTrans.ofSequence_app _ _ i

instance cmpTHom_isIso : IsIso (cmpTHom E) := by
  have : ∀ i, IsIso ((cmpTHom E).app i) := fun i => by
    rw [cmpTHom_app]; exact Iso.isIso_hom _
  exact NatIso.isIso_of_isIso_app _

/-- `R^• E ⋙ R ≅ R^{•+1} E`. -/
def cmpT : rTower E ⋙ ihom F1C ≅ sh E := asIso (cmpTHom E)

/-- **`r_{R^∞ E} = colimMap alphaT ≫ κ`** with `κ : colim R^{•+1} E ≅ R (R^∞ E)`. -/
theorem rMap_RInf_eq :
    rMap (RInf E) = colimMap (alphaT E) ≫ (kap (ihom F1C) (cmpT E)).hom :=
  rInf_factor (ihom F1C) (cmpT E) (alphaT E) (fun i => rMap ((rTower E).obj i))
    (fun i => by rw [alphaT_app]; rfl) (rMap (RInf E))
    (fun i => rMap_nat (colimit.ι (rTower E) i))

/-- **Every level of `r_{R^∞ E}` is bijective on positive realized homotopy groups at the base
point**, for the level-Kan `E` receiving a level weak `F_0 K ⟶ E`. -/
theorem rInf_level_bijective (K : PointedSSet.{0})
    (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E) (hf : levelW f) (hE : IsLevelKan E)
    (n r : ℕ) :
    Function.Bijective (hπMap (r + 1) (rmap ((Lv n).map (rMap (RInf E))))) := by
  have hc := colim_alpha_bijective E K f hf hE n r
  have hm : Function.Bijective (hπMap (r + 1) (rmap ((Lv n).map (colimMap (alphaT E))))) := by
    rw [map_colimMap_eq (Lv n) (alphaT E), rmap_comp, rmap_comp]
    have e1 : hπMap (r + 1) (rmap (preservesColimitIso (Lv n) (rTower E)).hom ≫
        rmap (colimMap (Functor.whiskerRight (alphaT E) (Lv n))) ≫
          rmap (preservesColimitIso (Lv n) (sh E)).inv) =
        hπMap (r + 1) (rmap (preservesColimitIso (Lv n) (sh E)).inv) ∘
          hπMap (r + 1) (rmap (colimMap (Functor.whiskerRight (alphaT E) (Lv n)))) ∘
            hπMap (r + 1) (rmap (preservesColimitIso (Lv n) (rTower E)).hom) := by
      funext a
      simp only [Function.comp_apply, hπMap_comp]
    rw [e1]
    exact (hπMap_bijective_of_iso _ _).comp (hc.comp (hπMap_bijective_of_iso _ _))
  have key : hπMap (r + 1) (rmap ((Lv n).map (rMap (RInf E)))) =
      hπMap (r + 1) (rmap ((Lv n).map (kap (ihom F1C) (cmpT E)).hom)) ∘
        hπMap (r + 1) (rmap ((Lv n).map (colimMap (alphaT E)))) := by
    funext a
    refine (hπMap_congr _ (congrArg (fun g => rmap ((Lv n).map g)) (rMap_RInf_eq E)) a).trans ?_
    exact (hπMap_congr _ (congrArg rmap (Functor.map_comp (Lv n) _ _)) a).trans
      ((hπMap_congr _ (rmap_comp _ _) a).trans (hπMap_comp _ _ _ a))
  rw [key]
  exact (hπMap_bijective_of_iso _ _).comp hm

end StableAdams.ConnectiveComplexKTheory.SymStab.RInfLevel
