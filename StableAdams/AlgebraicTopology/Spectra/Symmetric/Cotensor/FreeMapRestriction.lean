module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.FreeEndomorphismRestriction
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction along a map of free spectra on the levels of cotensors

For `w : F_aK ⟶ F_{a'}K'`, the actual level identifications `cotLevelIso` carry `[w, Z]_n`
to a map `u : Map_*(K', Z_{a'+n}) ⟶ Map_*(K, Z_{a+n})`, as soon as `w` is described through
`freeFreeIso` by `φ S : F_{a+n}(K ∧ S) ⟶ F_{a'+n}(K' ∧ S)` whose adjunct action is `u`:

* `comp_symm_pre2` (generic): restriction along `w : W ⟶ W'` on the right adjoint of `F ⋙ tensorLeft W`;
* `uniq_symm_pre2` (generic, iso-parameterized);
* **`cot_square_gen`**: `ev_n(pre w) ≫ cotLevelIso a K n = cotLevelIso a' K' n ≫ u`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.CotGen

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotTwist

attribute [-instance] CategoryTheory.catToReflQuiver

/-- Generic: restriction along `w : W ⟶ W'`. -/
lemma comp_symm_pre2 {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalClosed C]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {W W' : C} (w : W ⟶ W') (T : D) (Z : C)
    (f : T ⟶ G.obj ((ihom W').obj Z)) :
    ((adj.comp (ihom.adjunction W)).homEquiv T Z).symm (f ≫ G.map ((pre w).app Z)) =
      (w ▷ F.obj T) ≫ ((adj.comp (ihom.adjunction W')).homEquiv T Z).symm f := by
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Adjunction.homEquiv_naturality_right_symm, MonoidalClosed.homEquiv_symm_apply_eq,
    MonoidalClosed.homEquiv_symm_apply_eq]
  exact MonoidalClosed.uncurry_pre_app (f := (adj.homEquiv T ((ihom W').obj Z)).symm f) (g := w)

/-- Generic, iso-parameterized form of the left side. -/
lemma uniq_symm_pre2 {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalClosed C]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {W W' : C} (w : W ⟶ W') {R R' : C ⥤ D}
    (adj' : F ⋙ tensorLeft W ⊣ R) (adj'' : F ⋙ tensorLeft W' ⊣ R') (Z : C)
    (i : ihom W ⋙ G ≅ R) (hi : i = (adj.comp (ihom.adjunction W)).rightAdjointUniq adj')
    (i' : ihom W' ⋙ G ≅ R') (hi' : i' = (adj.comp (ihom.adjunction W')).rightAdjointUniq adj'') :
    (adj'.homEquiv ((ihom W' ⋙ G).obj Z) Z).symm (G.map ((pre w).app Z) ≫ i.hom.app Z) =
      (w ▷ F.obj ((ihom W' ⋙ G).obj Z)) ≫ (adj''.homEquiv _ Z).symm (i'.hom.app Z) := by
  subst hi hi'
  have h1 := uniq_symm (adj.comp (ihom.adjunction W)) adj' (T := (ihom W' ⋙ G).obj Z) (Z := Z)
    (G.map ((pre w).app Z))
  have h2 := uniq_symm (adj.comp (ihom.adjunction W')) adj'' (T := (ihom W' ⋙ G).obj Z) (Z := Z)
    (𝟙 ((ihom W' ⋙ G).obj Z))
  have h3 := comp_symm_pre2 adj w ((ihom W' ⋙ G).obj Z) Z (𝟙 ((ihom W' ⋙ G).obj Z))
  exact h1.trans ((congrArg _ (Category.id_comp _).symm).trans
    (h3.trans (congrArg (_ ≫ ·) (h2.symm.trans (congrArg _ (Category.id_comp _))))))

/-- The left side of `cot_square_gen`, in adjunct form. -/
lemma cot_lhs_gen (a a' : ℕ) (K K' : PointedSSet.{0}) (n : ℕ) (Z : SymmetricSpectrum)
    (w : (freeSpectrum a).obj K ⟶ (freeSpectrum a').obj K') :
    ((adj2 a K n).homEquiv ((ihom ((freeSpectrum a').obj K') ⋙ evSpectrum n).obj Z) Z).symm
        ((evSpectrum n).map ((pre w).app Z) ≫ (cotLevelIso a K n).hom.app Z) =
      (w ▷ (freeSpectrum n).obj ((ihom ((freeSpectrum a').obj K') ⋙ evSpectrum n).obj Z)) ≫ (cLeftIso a' K' n).hom.app ((ihom ((freeSpectrum a').obj K') ⋙ evSpectrum n).obj Z) ≫
        ((freeSpectrumAdj (a' + n)).homEquiv _ _).symm (uncurry ((cotLevelIso a' K' n).hom.app Z)) :=
  (uniq_symm_pre2 (freeSpectrumAdj n) w (adj2 a K n) (adj2 a' K' n) Z (cotLevelIso a K n) rfl
    (cotLevelIso a' K' n) rfl).trans
    (congrArg (_ ≫ ·) (cot_symm_right a' K' n _ Z ((cotLevelIso a' K' n).hom.app Z)))

/-- The right side of `cot_square_gen`, in adjunct form. -/
lemma cot_rhs_gen (a a' : ℕ) (K K' : PointedSSet.{0}) (n : ℕ) (Z : SymmetricSpectrum)
    (u : (ihom K').obj ((evSpectrum (a' + n)).obj Z) ⟶ (ihom K).obj ((evSpectrum (a + n)).obj Z))
    (φ : (freeSpectrum (a + n)).obj (K ⊗ ((ihom ((freeSpectrum a').obj K') ⋙ evSpectrum n).obj Z)) ⟶ (freeSpectrum (a' + n)).obj (K' ⊗ ((ihom ((freeSpectrum a').obj K') ⋙ evSpectrum n).obj Z)))
    (hφ : ∀ g : (freeSpectrum (a' + n)).obj (K' ⊗ ((ihom ((freeSpectrum a').obj K') ⋙ evSpectrum n).obj Z)) ⟶ Z,
      (freeSpectrumAdj (a + n)).homEquiv _ _ (φ ≫ g) =
        uncurry (curry ((freeSpectrumAdj (a' + n)).homEquiv _ _ g) ≫ u)) :
    ((adj2 a K n).homEquiv ((ihom ((freeSpectrum a').obj K') ⋙ evSpectrum n).obj Z) Z).symm ((cotLevelIso a' K' n).hom.app Z ≫ u) =
      (cLeftIso a K n).hom.app ((ihom ((freeSpectrum a').obj K') ⋙ evSpectrum n).obj Z) ≫ φ ≫
        ((freeSpectrumAdj (a' + n)).homEquiv _ _).symm (uncurry ((cotLevelIso a' K' n).hom.app Z)) := by
  have R1 := cot_symm_right a K n ((ihom ((freeSpectrum a').obj K') ⋙ evSpectrum n).obj Z) Z ((cotLevelIso a' K' n).hom.app Z ≫ u)
  have R2 : ((freeSpectrumAdj (a + n)).homEquiv _ _).symm (uncurry ((cotLevelIso a' K' n).hom.app Z ≫ u)) =
      φ ≫ ((freeSpectrumAdj (a' + n)).homEquiv _ _).symm (uncurry ((cotLevelIso a' K' n).hom.app Z)) := by
    rw [Equiv.symm_apply_eq, hφ, Equiv.apply_symm_apply, curry_uncurry]
  exact R1.trans (congrArg (_ ≫ ·) R2)

/-- **Restriction along a map of free spectra at level `n`.** -/
theorem cot_square_gen (a a' : ℕ) (K K' : PointedSSet.{0}) (n : ℕ) (Z : SymmetricSpectrum)
    (w : (freeSpectrum a).obj K ⟶ (freeSpectrum a').obj K')
    (u : (ihom K').obj ((evSpectrum (a' + n)).obj Z) ⟶ (ihom K).obj ((evSpectrum (a + n)).obj Z))
    (φ : ∀ S : PointedSSet.{0}, (freeSpectrum (a + n)).obj (K ⊗ S) ⟶ (freeSpectrum (a' + n)).obj (K' ⊗ S))
    (hw : ∀ S : PointedSSet.{0},
      (w ▷ (freeSpectrum n).obj S) ≫ (freeFreeIso a' n K' S).hom = (freeFreeIso a n K S).hom ≫ φ S)
    (hφ : ∀ (S : PointedSSet.{0}) (g : (freeSpectrum (a' + n)).obj (K' ⊗ S) ⟶ Z),
      (freeSpectrumAdj (a + n)).homEquiv _ _ (φ S ≫ g) =
        uncurry (curry ((freeSpectrumAdj (a' + n)).homEquiv _ _ g) ≫ u)) :
    (evSpectrum n).map ((pre w).app Z) ≫ (cotLevelIso a K n).hom.app Z =
      (cotLevelIso a' K' n).hom.app Z ≫ u := by
  apply ((adj2 a K n).homEquiv ((ihom ((freeSpectrum a').obj K') ⋙ evSpectrum n).obj Z) Z).symm.injective
  refine (cot_lhs_gen a a' K K' n Z w).trans (Eq.trans ?_ (cot_rhs_gen a a' K K' n Z u (φ _) (hφ _)).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hw _)).trans (Category.assoc _ _ _))

end StableAdams.ConnectiveComplexKTheory.SymStab.CotGen
