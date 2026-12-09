module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Level
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.BlockSwap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.BlockSwapWhisker
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.EnrichedAdjunction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction along a free endomorphism on the levels of the cotensor `[F_aK, Z]`

For the actual level identification `cotLevelIso a K n : [F_aK, Z]_n ≅ Map_*(K, Z_{a+n})`:

* `cot_symm_iso`, `comp_symm_pre` (generic), `cot_symm_right`: the three adjunct identities
  (variable objects);
* **`cot_square`** (generic): if an endomorphism `w` of `F_aK` satisfies, through `freeFreeIso a n K S`,
  `(w ▷ F_nS) ≫ ffi = ffi ≫ φ S` and `adj(φ S ≫ g) = (b ▷ S) ≫ adj g ≫ u` for all `S` and `g`, then
  `[w, Z]_n` corresponds to `Map_*(K, u) ≫ Map_*(b, Z_{a+n})`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.CotTwist

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

attribute [-instance] CategoryTheory.catToReflQuiver

/-- The adjunction whose right adjoint is `ihom (F_aK) ⋙ ev_n`. -/
abbrev adj1 (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) :=
  (freeSpectrumAdj n).comp (ihom.adjunction ((freeSpectrum a).obj K))

/-- The adjunction whose right adjoint is `ev_{a+n} ⋙ ihom K`. -/
abbrev adj2 (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) :
    freeSpectrum n ⋙ tensorLeft ((freeSpectrum a).obj K) ⊣ evSpectrum (a + n) ⋙ ihom K :=
  ((ihom.adjunction K).comp (freeSpectrumAdj (a + n))).ofNatIsoLeft (cLeftIso a K n).symm

lemma cot_symm_iso (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) (T : PointedSSet.{0}) (Z : SymmetricSpectrum)
    (f : T ⟶ (ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) :
    ((adj2 a K n).homEquiv T Z).symm (f ≫ (cotLevelIso a K n).hom.app Z) =
      ((adj1 a K n).homEquiv T Z).symm f := by
  have e : cotLevelIso a K n = (adj1 a K n).rightAdjointUniq (adj2 a K n) := rfl
  rw [Adjunction.homEquiv_naturality_left_symm, e, Adjunction.homEquiv_symm_rightAdjointUniq_hom_app,
    Adjunction.homEquiv_counit]

/-- Generic: restriction along `w` on the right adjoint of `F ⋙ tensorLeft W`. -/
lemma comp_symm_pre {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalClosed C]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {W : C} (w : W ⟶ W) (T : D) (Z : C)
    (f : T ⟶ G.obj ((ihom W).obj Z)) :
    ((adj.comp (ihom.adjunction W)).homEquiv T Z).symm (f ≫ G.map ((pre w).app Z)) =
      (w ▷ F.obj T) ≫ ((adj.comp (ihom.adjunction W)).homEquiv T Z).symm f := by
  rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Adjunction.homEquiv_naturality_right_symm, MonoidalClosed.homEquiv_symm_apply_eq,
    MonoidalClosed.homEquiv_symm_apply_eq]
  exact MonoidalClosed.uncurry_pre_app (f := (adj.homEquiv T ((ihom W).obj Z)).symm f) (g := w)

lemma cot_symm_right (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) (T : PointedSSet.{0}) (Z : SymmetricSpectrum)
    (h : T ⟶ (ihom K).obj ((evSpectrum (a + n)).obj Z)) :
    ((adj2 a K n).homEquiv T Z).symm h =
      (cLeftIso a K n).hom.app T ≫ ((freeSpectrumAdj (a + n)).homEquiv _ _).symm (uncurry h) := by
  rw [adj2, ofNatIsoLeft_homEquiv_symm', Adjunction.comp_homEquiv, Iso.symm_inv]
  rfl

/-- Inverting the adjunct hypothesis. -/
lemma symm_of_hφ (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) {Z : SymmetricSpectrum} (S : PointedSSet.{0})
    (b : K ⟶ K) (u : (evSpectrum (a + n)).obj Z ⟶ (evSpectrum (a + n)).obj Z)
    (φ : (freeSpectrum (a + n)).obj (K ⊗ S) ⟶ (freeSpectrum (a + n)).obj (K ⊗ S))
    (hφ : ∀ g : (freeSpectrum (a + n)).obj (K ⊗ S) ⟶ Z,
      (freeSpectrumAdj (a + n)).homEquiv _ _ (φ ≫ g) = (b ▷ S) ≫ (freeSpectrumAdj (a + n)).homEquiv _ _ g ≫ u)
    (v : K ⊗ S ⟶ (evSpectrum (a + n)).obj Z) :
    ((freeSpectrumAdj (a + n)).homEquiv _ _).symm ((b ▷ S) ≫ v ≫ u) =
      φ ≫ ((freeSpectrumAdj (a + n)).homEquiv _ _).symm v := by
  rw [Equiv.symm_apply_eq, hφ, Equiv.apply_symm_apply]

/-- Generic: a map into the right adjoint transported through `rightAdjointUniq`. -/
lemma uniq_symm {C D : Type*} [Category C] [Category D] {L : D ⥤ C} {R R' : C ⥤ D}
    (adj : L ⊣ R) (adj' : L ⊣ R') {T : D} {Z : C} (g : T ⟶ R.obj Z) :
    (adj'.homEquiv T Z).symm (g ≫ (adj.rightAdjointUniq adj').hom.app Z) = (adj.homEquiv T Z).symm g := by
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_symm_rightAdjointUniq_hom_app,
    Adjunction.homEquiv_counit]

/-- Generic left side: restriction along `w` transported through `rightAdjointUniq`. -/
lemma uniq_symm_pre {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalClosed C]
    {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {W : C} (w : W ⟶ W) {R : C ⥤ D}
    (adj' : F ⋙ tensorLeft W ⊣ R) (Z : C) (i : ihom W ⋙ G ≅ R)
    (hi : i = (adj.comp (ihom.adjunction W)).rightAdjointUniq adj') :
    (adj'.homEquiv ((ihom W ⋙ G).obj Z) Z).symm (G.map ((pre w).app Z) ≫ i.hom.app Z) =
      (w ▷ F.obj ((ihom W ⋙ G).obj Z)) ≫ (adj'.homEquiv _ Z).symm (i.hom.app Z) := by
  subst hi
  have h1 := uniq_symm (adj.comp (ihom.adjunction W)) adj' (T := (ihom W ⋙ G).obj Z) (Z := Z)
    (G.map ((pre w).app Z))
  have h2 := uniq_symm (adj.comp (ihom.adjunction W)) adj' (T := (ihom W ⋙ G).obj Z) (Z := Z)
    (𝟙 ((ihom W ⋙ G).obj Z))
  have h3 := comp_symm_pre adj w ((ihom W ⋙ G).obj Z) Z (𝟙 ((ihom W ⋙ G).obj Z))
  exact h1.trans ((congrArg _ (Category.id_comp _).symm).trans
    (h3.trans (congrArg (_ ≫ ·) (h2.symm.trans (congrArg _ (Category.id_comp _))))))

/-- The left side of `cot_square`, in adjunct form. -/
lemma cot_lhs (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) (Z : SymmetricSpectrum)
    (w : (freeSpectrum a).obj K ⟶ (freeSpectrum a).obj K) :
    ((adj2 a K n).homEquiv ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) Z).symm
        ((evSpectrum n).map ((pre w).app Z) ≫ (cotLevelIso a K n).hom.app Z) =
      (w ▷ (freeSpectrum n).obj ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z)) ≫ (cLeftIso a K n).hom.app ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) ≫
        ((freeSpectrumAdj (a + n)).homEquiv _ _).symm (uncurry ((cotLevelIso a K n).hom.app Z)) := by
  have h0 := uniq_symm_pre (freeSpectrumAdj n) w (adj2 a K n) Z
  have h := h0 (cotLevelIso a K n) rfl
  have h2 := cot_symm_right a K n ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) Z
    ((cotLevelIso a K n).hom.app Z)
  exact h.trans (congrArg (_ ≫ ·) h2)

/-- The right side of `cot_square`, in adjunct form. -/
lemma cot_rhs (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) (Z : SymmetricSpectrum) (b : K ⟶ K)
    (u : (evSpectrum (a + n)).obj Z ⟶ (evSpectrum (a + n)).obj Z)
    (φ : (freeSpectrum (a + n)).obj (K ⊗ ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z)) ⟶ (freeSpectrum (a + n)).obj (K ⊗ ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z)))
    (hφ : ∀ g : (freeSpectrum (a + n)).obj (K ⊗ ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z)) ⟶ Z,
      (freeSpectrumAdj (a + n)).homEquiv _ _ (φ ≫ g) = (b ▷ _) ≫ (freeSpectrumAdj (a + n)).homEquiv _ _ g ≫ u) :
    ((adj2 a K n).homEquiv ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) Z).symm
        ((cotLevelIso a K n).hom.app Z ≫ (ihom K).map u ≫ (pre b).app ((evSpectrum (a + n)).obj Z)) =
      (cLeftIso a K n).hom.app ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) ≫ φ ≫
        ((freeSpectrumAdj (a + n)).homEquiv _ _).symm (uncurry ((cotLevelIso a K n).hom.app Z)) := by
  have R1 := cot_symm_right a K n ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) Z
    ((cotLevelIso a K n).hom.app Z ≫ (ihom K).map u ≫ (pre b).app ((evSpectrum (a + n)).obj Z))
  have R2 : uncurry ((cotLevelIso a K n).hom.app Z ≫ (ihom K).map u ≫ (pre b).app ((evSpectrum (a + n)).obj Z)) =
      b ▷ _ ≫ uncurry ((cotLevelIso a K n).hom.app Z) ≫ u := by
    rw [← Category.assoc, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_right]
  have R3 := symm_of_hφ a K n ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) b u φ hφ (uncurry ((cotLevelIso a K n).hom.app Z))
  exact R1.trans (congrArg (_ ≫ ·) ((congrArg _ R2).trans R3))

/-- **Level-`n` restriction along a free endomorphism** (generic in `w`, `b`, `u`, `φ`). -/
theorem cot_square (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) (Z : SymmetricSpectrum)
    (w : (freeSpectrum a).obj K ⟶ (freeSpectrum a).obj K) (b : K ⟶ K)
    (u : (evSpectrum (a + n)).obj Z ⟶ (evSpectrum (a + n)).obj Z)
    (φ : ∀ S : PointedSSet.{0}, (freeSpectrum (a + n)).obj (K ⊗ S) ⟶ (freeSpectrum (a + n)).obj (K ⊗ S))
    (hw : ∀ S : PointedSSet.{0},
      (w ▷ (freeSpectrum n).obj S) ≫ (freeFreeIso a n K S).hom = (freeFreeIso a n K S).hom ≫ φ S)
    (hφ : ∀ (S : PointedSSet.{0}) (g : (freeSpectrum (a + n)).obj (K ⊗ S) ⟶ Z),
      (freeSpectrumAdj (a + n)).homEquiv _ _ (φ S ≫ g) =
        (b ▷ S) ≫ (freeSpectrumAdj (a + n)).homEquiv _ _ g ≫ u) :
    (evSpectrum n).map ((pre w).app Z) ≫ (cotLevelIso a K n).hom.app Z =
      (cotLevelIso a K n).hom.app Z ≫ (ihom K).map u ≫ (pre b).app ((evSpectrum (a + n)).obj Z) := by
  apply ((adj2 a K n).homEquiv ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) Z).symm.injective
  refine (cot_lhs a K n Z w).trans (Eq.trans ?_ (cot_rhs a K n Z b u (φ _) (hφ _)).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hw _)).trans (Category.assoc _ _ _))

section bsw

open StableAdams.ConnectiveComplexKTheory.SymStab.Relabel

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere
local notation "C" => PointedSSet.circle

/-- **`pre bsw` on `[F_2(C ∧ C), Z]_n`.** Through `cotLevelIso : [F_2(C∧C), Z]_n ≅ Map_*(C ∧ C, Z_{2+n})`,
restriction along the twist block swap `bsw` is postcomposition with the transposition
`τ n = β_{𝔪 1,𝔪 1} ▷ 𝔪 n ∈ Σ_{2+n}` acting on `Z_{2+n}` followed by precomposition with the circle swap
`β_{C,C}`. -/
theorem cot_bsw (n : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum n).map ((pre TwistBlock.bsw).app Z) ≫ (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z =
      (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z ≫
        (ihom (C ⊗ C)).map (Z.X.functor.map ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n)) ≫
          (pre (β_ C C).hom).app ((evSpectrum (1 + 1 + n)).obj Z) :=
  cot_square (1 + 1) (C ⊗ C) n Z TwistBlock.bsw (β_ C C).hom _
    (fun S => (freeSpectrum (1 + 1 + n)).map ((β_ C C).hom ▷ S) ≫
      (freeModuleFunctor 𝕊).map (relabel ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n) ((C ⊗ C) ⊗ S)))
    (fun S => TwistLevel.bsw_whisker n S)
    (fun S g => (congrArg _ (Category.assoc _ _ g)).trans (TwistLevel.homEquiv_bsw_level n S g))

end bsw

end StableAdams.ConnectiveComplexKTheory.SymStab.CotTwist
