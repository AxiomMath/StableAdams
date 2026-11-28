module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Columns
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.SimplexComponent
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.CochainToProCohomology
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.SingularComplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `H⁰` component comparison from the path-component comparison

For a complex scheme `Z` (`Z : Over Spec ℂ`), `AnalyticPathComponents Z` is the geometric core
(**not proved here**):

* every Zariski component of `Z` contains a complex point;
* two complex points are joined by an analytic path iff they lie in the same Zariski component.

* `kerZero_joined`: a degree-`0` cocycle of `Sing T` takes equal values at the ends of a path;
* `compT_zero_apply`: on vertices the component map is `x ↦ [ptEval x]`;
* **`analyticPi0Coh_of_pathComponents`**: `AnalyticPathComponents Z → AnalyticPi0Coh k Z`, for
  every field `k`.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Simplicial StableAdams.AlgebraicPermutativeCategories TopCat

namespace StableAdams.EtaleHomotopyType

namespace Artin

open AnalyticMiddle SheafCech ConstCoh Realization

/-- **The analytic path-component comparison** of a complex scheme. -/
def AnalyticPathComponents (Z : Over SpecC) : Prop :=
  Function.Surjective (fun x : Pt Z.hom => ConnectedComponents.mk (ptEval Z.hom x)) ∧
    ∀ x y : Pt Z.hom, Joined x y ↔
      ConnectedComponents.mk (ptEval Z.hom x) = ConnectedComponents.mk (ptEval Z.hom y)

variable (k : Type) [Field k]

/-- **A degree-`0` cocycle of `Sing T` takes equal values at the ends of a path.** -/
lemma kerZero_joined {T : TopCat.{0}} (ψ : (toSSet.obj T) _⦋0⦌ → k)
    (hψ : simpD k (toSSet.obj T) 0 ψ = 0) {a b : T} (γ : Path a b) :
    ψ (toSSetObj₀Equiv.symm a) = ψ (toSSetObj₀Equiv.symm b) := by
  let e := edgeOfFun γ
  have h := congrFun hψ e
  rw [Diag.simpD_apply', Fin.sum_univ_two] at h
  have h0 : (toSSet.obj T).δ 0 e = toSSetObj₀Equiv.symm b := by
    rw [Equiv.eq_symm_apply]
    change pt ((toSSet.obj T).δ 0 e) = b
    rw [pt_δ, TopCat.toSSetObjEquiv_apply_eq, sing_edgeOfFun]
    exact (congrArg γ (congrArg hI (Convexity.StdSimplex.toStdSimplexSet_single _))).trans γ.target
  have h1 : (toSSet.obj T).δ 1 e = toSSetObj₀Equiv.symm a := by
    rw [Equiv.eq_symm_apply]
    change pt ((toSSet.obj T).δ 1 e) = a
    rw [pt_δ, TopCat.toSSetObjEquiv_apply_eq, sing_edgeOfFun]
    exact (congrArg γ (congrArg hI (Convexity.StdSimplex.toStdSimplexSet_single _))).trans γ.source
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Pi.zero_apply] at h
  rw [h0, h1] at h
  exact (sub_eq_zero.1 ((neg_add_eq_sub _ _).symm.trans ((add_comm _ _).trans h))).symm

/-- On vertices, the component map is `x ↦ [ptEval x]`. -/
lemma compT_zero_apply (Z : Over SpecC) (s : (toSSet.obj (ptFunctor.obj Z)) _⦋0⦌) :
    ((compT ptκ).app Z).app (op ⦋0⦌) s =
      ConnectedComponents.mk (ptEval Z.hom (toSSetObj₀Equiv s)) := by
  change compOf (ptToScheme Z (sing s (Convexity.StdSimplex.single 0))) = _
  rw [sing_zero]
  rfl

/-- **The `H⁰` component comparison from the path-component comparison.** -/
theorem analyticPi0Coh_of_pathComponents (Z : Over SpecC) (h : AnalyticPathComponents Z) :
    AnalyticPi0Coh k Z := by
  refine ⟨(injective_iff_map_eq_zero (Hmap k ((compT ptκ).app Z) 0)).2 fun c hc => ?_,
    fun d => ?_⟩
  · obtain ⟨φ, rfl⟩ := cls0_surj c
    rw [Hmap_cls0] at hc
    have hz := cls0_eq_zero hc
    refine cls0_zero (funext fun C => ?_)
    obtain ⟨x, hx⟩ := h.1 C
    have := congrFun hz ((toSSetObj₀Equiv (X := ptFunctor.obj Z)).symm x)
    change φ.1 (((compT ptκ).app Z).app (op ⦋0⦌) ((toSSetObj₀Equiv (X := ptFunctor.obj Z)).symm x)) = 0 at this
    rw [compT_zero_apply] at this
    erw [Equiv.apply_symm_apply] at this
    rw [← hx]
    exact this
  · obtain ⟨ψ, rfl⟩ := cls0_surj d
    let pick : _root_.ConnectedComponents Z.left → Pt Z.hom := fun C => (h.1 C).choose
    let φ0 : _root_.ConnectedComponents Z.left → k := fun C => ψ.1 ((toSSetObj₀Equiv (X := ptFunctor.obj Z)).symm (pick C))
    have hφ0 : φ0 ∈ (simpD k ((Functor.const SimplexCategoryᵒᵖ).obj
        (_root_.ConnectedComponents Z.left)) 0).ker := by
      change simpD k ((Functor.const SimplexCategoryᵒᵖ).obj (_root_.ConnectedComponents Z.left)) 0 φ0 = 0
      rw [simpD_const, alt_sum_fin]
      simp
    refine ⟨cls0 ⟨φ0, hφ0⟩, ?_⟩
    rw [Hmap_cls0]
    refine congrArg cls0 (Subtype.ext (funext fun s => ?_))
    change φ0 (((compT ptκ).app Z).app (op ⦋0⦌) s) = ψ.1 s
    rw [compT_zero_apply]
    have hj : Joined (pick (ConnectedComponents.mk (ptEval Z.hom (toSSetObj₀Equiv s))))
        (toSSetObj₀Equiv s) :=
      (h.2 _ _).2 (h.1 _).choose_spec
    refine (kerZero_joined k ψ.1 ψ.2 hj.somePath).trans ?_
    rw [Equiv.symm_apply_apply]

end Artin

end StableAdams.EtaleHomotopyType
