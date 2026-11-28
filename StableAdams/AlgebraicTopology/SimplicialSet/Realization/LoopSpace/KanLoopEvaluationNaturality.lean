module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluation
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.AdjunctionModels
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the realized Kan loop evaluation

* naturality of the realized evaluation `e_K` in pointed simplicial maps (`kanLoopEval_natural`);
* `isIso_of_bijective_app`: a pointed simplicial map bijective in every degree is an isomorphism;
* `legacy_toSSet_sing`: for a pointed space `W`, the legacy singular complex `R_o W` is the
  underlying simplicial set of the pointed singular complex `PtTop.sing W`.
-/

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure

open RealizationPiZero ProdSimplex PtSSet PtTop LoopComparison Spectrum

/-! ### Pointed simplicial bijections -/

/-- A pointed simplicial map bijective in every degree is an isomorphism. -/
lemma isIso_of_bijective_app {X Y : PtSSet.{u}} (f : X ⟶ Y)
    (hf : ∀ k, Function.Bijective (f.app k).toFun) : IsIso f := by
  have : ∀ k, IsIso (f.app k) := fun k => by
    refine ⟨⟨⟨Function.surjInv (hf k).2, ?_⟩, ?_, ?_⟩⟩
    · apply (hf k).1
      rw [Function.surjInv_eq (hf k).2]
      exact (f.app k).map_point.symm
    · exact Pointed.Hom.ext (funext fun x => Function.leftInverse_surjInv (hf k) x)
    · exact Pointed.Hom.ext (funext fun y => Function.surjInv_eq (hf k).2 y)
  exact NatIso.isIso_of_isIso_app f

/-! ### Naturality of the realized evaluation -/

lemma coordEquiv_symm_naturality {K K' M M' : SSet.{u}} (f : K ⟶ K') (g : M ⟶ M')
    (p : |K| × |M|) :
    (coordEquiv K' M').symm (Prod.map (SSet.toTop.map f) (SSet.toTop.map g) p) =
      SSet.toTop.map (f ⊗ₘ g) ((coordEquiv K M).symm p) := by
  rw [Equiv.symm_apply_eq, coordEquiv_apply, coord_naturality, ← coordEquiv_apply,
    Equiv.apply_symm_apply]

lemma evalSimplicial_naturality {K K' : PtSSet.{u}} (f : K ⟶ K') :
    (toSSet.map (PtSSet.mapObjMap (A := ptCircle) f) ⊗ₘ 𝟙 _) ≫ TwoSidedNerveBarComparison.evalSimplicial K' =
      TwoSidedNerveBarComparison.evalSimplicial K ≫ toSSet.map f := rfl

/-- **Naturality of `e_K`** in pointed simplicial maps `f : K ⟶ K'`:
`e_{K'}(|Ωₛ f| z) = |f| ∘ e_K(z)`. -/
theorem kanLoopEval_natural {K K' : PtSSet.{u}} (f : K ⟶ K')
    (z : |toSSet.obj (PtSSet.loop K)|) (τ : unitInterval) :
    TwoSidedNerveBarComparison.kanLoopEval K' (SSet.toTop.map (toSSet.map (PtSSet.mapObjMap f)) z) τ =
      SSet.toTop.map (toSSet.map f) (TwoSidedNerveBarComparison.kanLoopEval K z τ) := by
  rw [TwoSidedNerveBarComparison.kanLoopEval_apply, TwoSidedNerveBarComparison.kanLoopEval_apply, productHomeoOfCompact_symm_apply,
    productHomeoOfCompact_symm_apply]
  have h := coordEquiv_symm_naturality (toSSet.map (PtSSet.mapObjMap (A := ptCircle) f))
    (𝟙 (Δ[1] : SSet.{u})) (z, intervalHomeo τ)
  have h1 : Prod.map (SSet.toTop.map (toSSet.map (PtSSet.mapObjMap (A := ptCircle) f)))
      (SSet.toTop.map (𝟙 (Δ[1] : SSet.{u}))) (z, intervalHomeo τ) =
      (SSet.toTop.map (toSSet.map (PtSSet.mapObjMap f)) z, intervalHomeo τ) := by
    simp
  rw [h1] at h
  rw [h, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, evalSimplicial_naturality]

/-! ### The legacy adjunction `L_o ⊣ R_o` -/

/-- `R_o` underlies the pointed singular complex: `R_o (Ω Y) ≅ toSSet (Sing Ω Y)` (by the
coordinate identification `α : R_o ≅ R_b`). -/
noncomputable def legacy_toSSet_sing (W : PtTop.{u}) :
    Models.CoordinateSimplex.toSSet.obj W.X ≅ toSSet.obj (PtTop.sing W) := Models.alphaOB.app W.X

end StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure
