module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.StableEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankOneVertex
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RectifiedSpecial
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RankFiberHomology
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.DirectSum
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.CoproductCofan
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.HomologyTranslation.FoldAction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory
open StableAdams.McDuffSegalGroupCompletion StableAdams.McDuffSegalGroupCompletion.TranslationGlue

noncomputable section
set_option quotPrecheck false

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime]

local notation "R" => ULift.{1} ℤ
local notation "A" => sphereMayOperatorBarGamma p
local notation "B" => strictEvenRankGamma p
local notation "hA" => sphereMayOperatorBarGamma_isSpecial p
local notation "φ" => originalMayStrictEvenLeg p
local notation "v" => originalMayRankOneVertex p
local notation "H[" X "," n "]" => (SSet.homology X liftedIntegerCoefficient n : ModuleCat.{1} R)
local notation "Hmap[" f "," n "]" => SSet.homologyMap f liftedIntegerCoefficient n
local notation "ιA[" k "," n "]" => Hmap[originalMayUnaryFiberInclusion p k, n]
local notation "ιB[" i "," n "]" => Hmap[strictEvenRankUnaryFiberInclusion p i, n]
local notation "a[" n "]" => (actH R A hA v n).hom

/-- Kernel death on each source fibre implies eventual equality in total homology. -/
theorem originalMayStrictEven_translationInjective_of_fibres
    (kill : ∀ (n k : ℕ) (x : H[originalMayUnaryFiber p k, n]),
      Hmap[originalMayStrictEvenUnaryFiberMap p k, n].hom x = 0 →
        ∃ j : ℕ, (a[n] ^ j) (ιA[k, n].hom x) = 0) :
    translationInjective hA φ v := by
  classical
  apply translationInjective_of_ker hA φ v
  intro n
  let iA := fun k : ℕ => ιA[k, n]
  let iB := fun i : ULift.{1} ℤ => ιB[i, n]
  let eA := DirectSum.toModule R ℕ H[originalMayUnary p, n] fun k => (iA k).hom
  let eB := DirectSum.toModule R (ULift.{1} ℤ) H[strictEvenRankUnary p, n] fun i => (iB i).hom
  let index := fun k : ℕ => ULift.up.{1} (Int.ofNat k)
  have index_inj : Function.Injective index :=
    fun _ _ h => Int.ofNat.inj (ULift.up_injective h)
  have onto : Function.Surjective eA :=
    (cofan_toModule_bijective.{0, 1, 1} iA (originalMayUnaryHomology_isColimit p n)).2
  have into : Function.Injective eB :=
    (cofan_toModule_bijective.{1, 0, 1} iB (strictEvenRankUnaryHomology_isColimit p n)).1
  refine ker_killed_of_graded a[n] Hmap[originalMayStrictEvenUnary p, n].hom
    eA onto eB into index index_inj
    (fun k => Hmap[originalMayStrictEvenUnaryFiberMap p k, n].hom) ?_ ?_
  · intro k x
    simp only [eA, eB, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    exact LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (originalMayStrictEvenUnaryHomology_square p n k)) x
  · intro k x hx
    simp only [eA, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    exact kill n k x hx

end StableAdams.EvenPicardSpectrum.MayRectification
