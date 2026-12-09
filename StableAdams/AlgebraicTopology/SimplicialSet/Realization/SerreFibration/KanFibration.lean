module

public import Mathlib.AlgebraicTopology.SingularSet
public import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.Basic
public import StableAdams.Topology.Homotopy.SerreFibration.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.Existence
import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.TrivialOverSimplex
import StableAdams.Topology.Homotopy.SerreFibration.ClosureProperties
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.TrivialOverSimplices
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Pullback
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.RealizedHorn
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# theorem: realizations of Kan fibrations are Serre fibrations

* `isSerre_toTop_of_minimal`: minimal fibrations are trivial over simplices, hence realize to
  Serre fibrations (`QuillenFinite.isSerre_of_trivialOverSimplices`);
* `isSerre_toTop_of_rlp_I`: a trivial fibration `r : E ⟶ B` is a retract of the projection
  `E ⊗ B ⟶ B`, whose realization is (up to the CGWH product comparison) a product projection;
* `isSerre_toTop_of_fibration`: every Kan fibration factors as a trivial fibration followed by a
  minimal fibration (`KanQuillen.MinimalFibration.factorization`);
* `fibration_toSSet_toTop`: hence `Sing |p|` is a Kan fibration.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial HomotopicalAlgebra
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.Serre

open SSet.modelCategoryQuillen QuillenFinite QuillenPullback StableAdams.GammaSpaceHomotopyTheory.ProdSimplex

lemma toTop_map_comp_apply {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : |X|) :
    SSet.toTop.map g (SSet.toTop.map f x) = SSet.toTop.map (f ≫ g) x := by
  rw [Functor.map_comp]
  rfl

/-- **Realizations of minimal fibrations are Serre fibrations** (Gabriel–Zisman). -/
theorem isSerre_toTop_of_minimal {E B : SSet.{u}} (p : E ⟶ B) [KanQuillen.MinimalFibration p] :
    IsSerre (SSet.toTop.map p).hom :=
  isSerre_of_trivialOverSimplices p fun _ s => by
    obtain ⟨e, he⟩ := KanQuillen.MinimalFibration.trivial_over_simplex (p := p) s
    exact ⟨_, e, he⟩

/-- The realization of a product projection is a Serre fibration. -/
theorem isSerre_toTop_snd (W B : SSet.{u}) :
    IsSerre (SSet.toTop.map (CartesianMonoidalCategory.snd W B)).hom := by
  intro m g H _ h0
  let cg := cgwhProductHomeo W B
  have hk := continuous_toKSpace_of_compact (T := ULift.{u} (Cube m × I))
    ⟨fun y => (SSet.toTop.map (CartesianMonoidalCategory.fst W B) (g y.down.1), H y.down),
      by fun_prop⟩
  refine ⟨⟨fun y => cg.symm (toK (SSet.toTop.map (CartesianMonoidalCategory.fst W B) (g y.1), H y)),
    cg.symm.continuous.comp (hk.comp continuous_uliftUp)⟩, fun x => ?_, ?_⟩
  · change cg.symm (toK (_, H (x, 0))) = g x
    rw [h0]
    exact symm_coord (g x)
  · ext y
    exact congrArg Prod.snd (coord_symm (F := W) (M := B) _)

/-- **Realizations of trivial fibrations are Serre fibrations.** -/
theorem isSerre_toTop_of_rlp_I {E B : SSet.{u}} {r : E ⟶ B} (hr : I.rlp r) :
    IsSerre (SSet.toTop.map r).hom := by
  have hmono : Mono (lift (𝟙 E) r) := mono_of_mono_fac (lift_fst (𝟙 E) r)
  have hr' : (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
    rw [SSet.rlp_monomorphisms]
    exact hr
  have := hr' _ hmono
  have sqr : CommSq (𝟙 E) (lift (𝟙 E) r) r (CartesianMonoidalCategory.snd E B) :=
    ⟨by simp⟩
  have hs1 : lift (𝟙 E) r ≫ sqr.lift = 𝟙 E := sqr.fac_left
  have hs2 : sqr.lift ≫ r = CartesianMonoidalCategory.snd E B := sqr.fac_right
  refine IsSerre.of_retract (q := (SSet.toTop.map r).hom)
    (q' := (SSet.toTop.map (CartesianMonoidalCategory.snd E B)).hom)
    (SSet.toTop.map (lift (𝟙 E) r)).hom (SSet.toTop.map sqr.lift).hom (ContinuousMap.id _)
    (ContinuousMap.id _) (fun e => ?_) (fun b => rfl) (fun e => ?_) (fun e => ?_)
    (isSerre_toTop_snd E B)
  · change SSet.toTop.map sqr.lift (SSet.toTop.map (lift (𝟙 E) r) e) = e
    rw [toTop_map_comp_apply, hs1, SSet.toTop.map_id]
    rfl
  · change SSet.toTop.map (CartesianMonoidalCategory.snd E B) (SSet.toTop.map (lift (𝟙 E) r) e) =
      SSet.toTop.map r e
    rw [toTop_map_comp_apply, lift_snd]
  · change SSet.toTop.map r (SSet.toTop.map sqr.lift e) =
      SSet.toTop.map (CartesianMonoidalCategory.snd E B) e
    rw [toTop_map_comp_apply, hs2]

/-- **theorem**: the realization of a Kan fibration is a Serre fibration. -/
theorem isSerre_toTop_of_fibration {E B : SSet.{u}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] :
    IsSerre (SSet.toTop.map p).hom := by
  obtain ⟨E', r, p', hrp, hmin, hr⟩ := KanQuillen.MinimalFibration.factorization p
  have h := (isSerre_toTop_of_rlp_I hr).comp (isSerre_toTop_of_minimal p')
  rw [← hrp, Functor.map_comp]
  exact h

/-- **`Sing |p|` is a Kan fibration for every Kan fibration `p`.** -/
theorem fibration_toSSet_toTop {E B : SSet.{u}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] :
    HomotopicalAlgebra.Fibration (TopCat.toSSet.map (SSet.toTop.map p)) :=
  fibration_toSSet_toTop_of_isSerre p (isSerre_toTop_of_fibration p)

end StableAdams.GammaSpaceHomotopyTheory.Serre
