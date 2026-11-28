module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.HammockConstruction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.PrefixMapWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.CanonicalPrefixFunctoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the smaller-word construction in the input functor

A natural transformation `τ : F ⟶ F'` of
functors into input diagrams induces a natural map of the smaller words of the canonical
prefixes (`Rnat`), by the canonical prefix maps (`ConstantCotensorPrefixCompletion.CotPre.canonMap`, strictly functorial
by `DegreewiseStandardLocalization.CanonFun`) and the maps of the retained tensor completions (`stM`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.RNat

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input.In StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Cons StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR
open StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.CotPre (canon canonMap)
open StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix (Run Prefix)
open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun (dg dg_comp)

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {q r₁ r₂ i j : ℕ} {X Y : McfS M} {𝒞 : Type u'} [Category.{v'} 𝒞]
  {F F' : 𝒞 ⥤ In M r₁ r₂ i j (ob X) (ob Y)} (π₁ : Push (M := M) r₁ q) (π₂ : Push (M := M) r₂ q)

lemma stM_congr {I I' : In M r₁ r₂ i j (ob X) (ob Y)} {φ ψ : I ⟶ I'} (h : φ = ψ) (l : ℕ)
    (hl : l ≤ j) : (stM D φ l hl).1 = (stM D ψ l hl).1 := by subst h; rfl

lemma canon_nat (τ : F ⟶ F') {c c' : 𝒞} (φ : c ⟶ c') (l : ℕ) (h : l ≤ i) :
    (canonMap (runHom D (F.map φ))).c l h ≫ (canonMap (runHom D (τ.app c'))).c l h =
      (canonMap (runHom D (τ.app c))).c l h ≫ (canonMap (runHom D (F'.map φ))).c l h := by
  rw [← DegreewiseStandardLocalization.CanonFun.canonMap_comp_c, ← DegreewiseStandardLocalization.CanonFun.canonMap_comp_c,
    ← runHom_comp, ← runHom_comp]
  exact canonMap_congr D (congrArg (runHom D) (τ.naturality φ)) l h

lemma st_nat (τ : F ⟶ F') {c c' : 𝒞} (φ : c ⟶ c') (l : ℕ) (h : l ≤ j) :
    (stM D (F.map φ) l h).1 ≫ (stM D (τ.app c') l h).1 =
      (stM D (τ.app c) l h).1 ≫ (stM D (F'.map φ) l h).1 := by
  rw [← stM_comp, ← stM_comp]
  exact stM_congr D (τ.naturality φ) l h

/-- **The smaller words of the canonical prefixes are natural in the input functor.** -/
def Rnat (τ : F ⟶ F') :
    CD1.Hom (Rcd D F π₁ π₂ (canonFP D F)) (Rcd D F' π₁ π₂ (canonFP D F')) where
  η c :=
    { vP := fun l h => ld q ((canonMap (runHom D (τ.app c))).c l h)
      vS := fun l h => ld q (stM D (τ.app c) l h).1
      hP := fun l h => Wq_ld (StrongCotensorPrefixRefinement.Prefix.Prefix.Hom.weak _ l h)
      hS := fun l h => Wq_ld (stM_weak D (τ.app c) l h)
      nP := fun l h => push_sq π₁ (oT_hg _ _ (canonMap (runHom D (τ.app c))) l h)
      nS := fun l h => push_sq π₂ (G_stM D (τ.app c) l h)
      nj := CD1.conj_of_heq _ _ (ld_heq (canon (run D (F.obj c))).top
        (canon (run D (F'.obj c))).top (by
          rw [(canonMap (runHom D (τ.app c))).htop]; exact Chain.heq_conj _ _ _))
      na := (congrArg (dg q) (na_aux _ _ (τ.app c) (canonMap (runHom D (τ.app c))))).trans
        (dg_comp _ _)
      nb := (dg_comp _ _).symm.trans (congrArg (dg q) (nb_aux D (τ.app c))) }
  nP φ l h := ld_sq (canon_nat D τ φ l h)
  nS φ l h := ld_sq (st_nat D τ φ l h)

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.RNat
