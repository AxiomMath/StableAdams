module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonHypercoverCech
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.FiniteType
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.AffineStage
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.Analytification.PathComponentsFiniteType
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.CechPi0Bijective
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.Pi0Bijective
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Levelwise surjectivity of the actual component maps

* `Amap_surjective`, `pwMap_surjective`, `KMap_surjective`, `kStageMap_surjective`: the affine
  monad, its iterates, and the augmentation-kernel construction preserve levelwise surjections.
* **`analyticρh_app_surjective`**: for `X` with terms locally of finite type over `ℂ` and every
  rigid hypercover `V`, `ρ_V : S_h(V) ⟶ π₀(diag V)` is surjective in every simplicial degree (a
  Zariski component of `V_{k,k}` contains a complex point,
  and the constant singular `k`-simplex at it maps to that component).
* The same for the Čech side: `singCechComp_app_surjective`, `compMid_app_surjective`.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology AlgebraicGeometry HomotopicalAlgebra
  StableAdams.GammaSpaceHomotopyTheory Finsupp

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution HoLim

section surj

variable {R : Type u} [CommRing R]

lemma Amap_surjective {X Y : Type u} {f : X → Y} (hf : Function.Surjective f) :
    Function.Surjective (Amap (R := R) f) := by
  intro w
  refine ⟨Amap (Function.surjInv hf) w, Subtype.ext ?_⟩
  change mapDomain f (mapDomain (Function.surjInv hf) w.1) = w.1
  rw [← mapDomain_comp, Function.comp_def]
  simp only [Function.surjInv_eq hf]
  exact mapDomain_id

lemma pwMap_surjective {S S' : SSet.{u}} {g : S ⟶ S'} (hg : ∀ m, Function.Surjective (g.app m))
    (s : ℕ) (m : SimplexCategoryᵒᵖ) :
    Function.Surjective ((pwMap (simplicialMonad R) s g).app m) := by
  induction s generalizing m with
  | zero => exact hg m
  | succ s ih => exact Amap_surjective (ih m)

lemma KMap_surjective {S S' : SSet.{u}} {g : S ⟶ S'} (hg : ∀ m, Function.Surjective (g.app m))
    (m : SimplexCategoryᵒᵖ) : Function.Surjective ((KMap (R := R) g).app m).hom := by
  intro w
  refine ⟨⟨mapDomain (Function.surjInv (hg m)) w.1, mapDomain_mem_K R _ _ w.2⟩, Subtype.ext ?_⟩
  change mapDomain (g.app m) (mapDomain (Function.surjInv (hg m)) w.1) = w.1
  rw [← mapDomain_comp, Function.comp_def]
  simp only [Function.surjInv_eq (hg m)]
  exact mapDomain_id

lemma kStageMap_surjective {I : Type u₁} [Category.{v₁} I] {F G : I ⥤ SSet.{u}} (α : F ⟶ G)
    (hα : ∀ i m, Function.Surjective ((α.app i).app m)) (s : ℕ) (i : I) (m : SimplexCategoryᵒᵖ) :
    Function.Surjective (((kStageMap (R := R) α s).app i).app m).hom :=
  KMap_surjective (pwMap_surjective (hα i) s) m

end surj

section actual

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle Artin Generality LiftOver SimplicialZigzag Pi0
  StableAdams.ArithmeticFractureSquare.Totalization

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)

include hL in
/-- **The actual `ρ_V` is surjective in every simplicial degree.** -/
theorem analyticρh_app_surjective
    (V : (letI := isLocallyNoetherian_of_lft X hL; SimplicialRigidHypercover ℂ (Xs X)))
    (k : SimplexCategoryᵒᵖ) :
    letI := isLocallyNoetherian_of_lft X hL
    Function.Surjective (((analyticρh ℂ X).app V).app k) := by
  let := isLocallyNoetherian_of_lft X hL
  have := lft_diag X hL V k
  intro c
  obtain ⟨x, hx⟩ := (analyticPathComponents_lft ((bisimplicialDiag.obj (hypOverF.obj V)).obj k)).1 c
  refine ⟨(TopCat.toSSetObjEquiv _ k).symm (ContinuousMap.const _ x), ?_⟩
  change compOf (ptToScheme _ ((TopCat.toSSetObjEquiv _ k)
    ((TopCat.toSSetObjEquiv _ k).symm (ContinuousMap.const _ x))
    (Convexity.StdSimplex.single 0))) = c
  rw [Equiv.apply_symm_apply, ← hx]
  rfl

variable (p : ℕ)

include hL in
/-- **The Čech component map is surjective in every simplicial degree.** -/
theorem singCechComp_app_surjective (U : SimplicialRigidCover ℂ (Xs X)) (k : SimplexCategoryᵒᵖ) :
    Function.Surjective (((SimplicialRigidCover.singCechComp (Ω := ℂ) (Xo := X)).app U).app k) := by
  have := lft_cechOver X hL U k
  intro c
  obtain ⟨x, hx⟩ := (analyticPathComponents_lft ((SimplicialRigidCover.cechOver U).obj k)).1 c
  refine ⟨⟨TopCat.ofHom (ContinuousMap.const _ x)⟩, ?_⟩
  exact hx

include hL in
/-- **The actual `compMid` is surjective in every simplicial degree.** -/
theorem compMid_app_surjective
    (V : (letI := isLocallyNoetherian_of_lft X hL; SimplicialRigidHypercover ℂ (Xs X)))
    (k : SimplexCategoryᵒᵖ) :
    letI := isLocallyNoetherian_of_lft X hL
    Function.Surjective (((compMid X).app V).app k) := by
  let := isLocallyNoetherian_of_lft X hL
  exact singCechComp_app_surjective X hL _ k

end actual

end HolimTot

end StableAdams.EtaleHomotopyType
