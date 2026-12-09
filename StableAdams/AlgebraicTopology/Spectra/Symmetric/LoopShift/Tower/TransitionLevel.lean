module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.FreeEndomorphismRestriction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tower transition `r_Z` at level `n` in the `cotLevelIso` coordinates

With `cotLevelIso 1 C n : [F_1C, Z]_n ≅ Map_*(C, Z_{1+n})` (the rightAdjointUniq identification,
the coordinates of the twist computations):

* `σ1 Z n : C ∧ Z_n ⟶ Z_{1+n}`, the adjunct under `F_{1+n} ⊣ ev_{1+n}` of
  `freeFreeIso⁻¹ ≫ (λ₀' ▷ F_n Z_n) ≫ λ ≫ ε`;
* **`rMap_cot1`**: `(r_Z)_n ≫ cotLevelIso 1 C n = curry (σ1 Z n)`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotTwist

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle

/-- The level structure map `C ∧ Z_n ⟶ Z_{1+n}` of the `cotLevelIso` coordinates. -/
def σ1 (Z : SymmetricSpectrum) (n : ℕ) : C ⊗ (evSpectrum n).obj Z ⟶ (evSpectrum (1 + n)).obj Z :=
  (freeSpectrumAdj (1 + n)).homEquiv _ _ ((freeFreeIso 1 n C ((evSpectrum n).obj Z)).inv ≫
    (lam0' ▷ (freeSpectrum n).obj ((evSpectrum n).obj Z)) ≫ (λ_ _).hom ≫ (freeSpectrumAdj n).counit.app Z)

/-- Generic monoidal identity: `W ◁ c ≫ g ▷ B ≫ λ = g ▷ A ≫ λ ≫ c`. -/
lemma wx_lemma {D : Type*} [Category D] [MonoidalCategory D] {W A B : D} (g : W ⟶ 𝟙_ D) (c : A ⟶ B) :
    W ◁ c ≫ g ▷ B ≫ (λ_ B).hom = g ▷ A ≫ (λ_ A).hom ≫ c := by
  rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- `r_Z = unitHom ≫ pre λ₀'`, typed in this file's context. -/
abbrev rMap' (Z : SymmetricSpectrum) : Z ⟶ (ihom F1C).obj Z := IhomComp.unitHom Z ≫ (pre lam0').app Z

private lemma comp_app_congr {D : Type*} [Category D] {F G : D ⥤ D} {Z : D} {u u' : Z ⟶ F.obj Z}
    {t t' : F ⟶ G} (hu : u = u') (ht : t = t') : u ≫ t.app Z = u' ≫ t'.app Z := by rw [hu, ht]

lemma rMap_eq' (Z : SymmetricSpectrum) : rMap Z = rMap' Z := by
  unfold rMap rMap'
  with_reducible exact comp_app_congr rfl rfl

private lemma rMap'_eq (Z : SymmetricSpectrum) :
    rMap' Z = IhomComp.unitHom Z ≫ (pre lam0').app Z := by
  unfold rMap'
  with_reducible exact comp_app_congr rfl rfl

/-- The adjunct of `(r_Z)_n` under `adj1 1 C n` (concrete instances). -/
lemma adj1_symm_rMap (n : ℕ) (Z : SymmetricSpectrum) :
    ((adj1 1 C n).homEquiv ((evSpectrum n).obj Z) Z).symm ((evSpectrum n).map (rMap' Z)) =
      (lam0' ▷ (freeSpectrum n).obj ((evSpectrum n).obj Z)) ≫
        (λ_ ((freeSpectrum n).obj ((evSpectrum n).obj Z))).hom ≫ (freeSpectrumAdj n).counit.app Z := by
  have e1 : ((freeSpectrumAdj n).homEquiv ((evSpectrum n).obj Z) ((ihom F1C).obj Z)).symm
      ((evSpectrum n).map (rMap' Z)) = (freeSpectrumAdj n).counit.app Z ≫ rMap' Z := by
    rw [Adjunction.homEquiv_counit, Adjunction.counit_naturality]
  have e2 : uncurry (rMap' Z) = (lam0' ▷ Z) ≫ (λ_ Z).hom := by
    rw [rMap'_eq, MonoidalClosed.uncurry_pre_app, IhomComp.unitHom, uncurry_curry]
  rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply, e1, MonoidalClosed.homEquiv_symm_apply_eq,
    uncurry_natural_left, e2]
  exact wx_lemma _ _

/-- Generic: a map `g : T ⟶ G [W, Z]` transported through an iso equal to `rightAdjointUniq`. -/
lemma uniq_symm_i {D E : Type*} [Category D] [Category E] [MonoidalCategory D] [MonoidalClosed D]
    {F : E ⥤ D} {G : D ⥤ E} (adj : F ⊣ G) {W : D} {R : D ⥤ E} (adj' : F ⋙ tensorLeft W ⊣ R)
    (i : ihom W ⋙ G ≅ R) (hi : i = (adj.comp (ihom.adjunction W)).rightAdjointUniq adj')
    {T : E} {Z : D} (g : T ⟶ G.obj ((ihom W).obj Z)) :
    (adj'.homEquiv T Z).symm (g ≫ i.hom.app Z) = ((adj.comp (ihom.adjunction W)).homEquiv T Z).symm g := by
  subst hi
  exact uniq_symm (adj.comp (ihom.adjunction W)) adj' (T := T) (Z := Z) g

/-- **The tower transition at level `n`**: `(r_Z)_n ≫ cotLevelIso 1 C n = curry (σ1 Z n)`. -/
theorem rMap_cot1 (n : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum n).map (rMap' Z) ≫ (cotLevelIso 1 C n).hom.app Z = curry (σ1 Z n) := by
  have hL := (cot_symm_iso 1 C n ((evSpectrum n).obj Z) Z ((evSpectrum n).map (rMap' Z))).trans
    (adj1_symm_rMap n Z)
  have hR := cot_symm_right 1 C n ((evSpectrum n).obj Z) Z (curry (σ1 Z n))
  rw [uncurry_curry] at hR
  have hR' : ((freeSpectrumAdj (1 + n)).homEquiv _ _).symm (σ1 Z n) =
      (freeFreeIso 1 n C ((evSpectrum n).obj Z)).inv ≫
        (lam0' ▷ (freeSpectrum n).obj ((evSpectrum n).obj Z)) ≫ (λ_ _).hom ≫ (freeSpectrumAdj n).counit.app Z := by
    unfold σ1
    with_reducible exact Equiv.symm_apply_apply _ _
  have key := ((adj2 1 C n).homEquiv ((evSpectrum n).obj Z) Z).symm.injective
    (hL.trans (Eq.trans ((Iso.hom_inv_id_assoc (freeFreeIso 1 n C ((evSpectrum n).obj Z)) _).symm.trans
      (congrArg ((freeFreeIso 1 n C ((evSpectrum n).obj Z)).hom ≫ ·) hR'.symm)) hR.symm))
  exact key

end StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel
