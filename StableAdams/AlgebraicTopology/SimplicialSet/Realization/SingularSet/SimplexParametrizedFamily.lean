module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Diagram
public import StableAdams.AlgebraicTopology.Spectra.Sequential.TensorAdjunction
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

abbrev simplexParameter (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

def simplexParameterHomeo (n : ℕ) : Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ simplexParameter n where
  toFun w := ⟨w.weights, fun i ↦ w.weights_nonneg i, w.total_of_fintype⟩
  invFun x :=
    { weights := Finsupp.equivFunOnFinite.symm x.1
      nonneg := fun i ↦ by simpa using x.2.1 i
      total := by simpa [Finsupp.sum_fintype] using x.2.2 }
  left_inv w := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun :=
    Continuous.subtype_mk (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous _
  continuous_invFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    exact continuous_subtype_val.congr fun x ↦ by ext; simp

@[simp]
theorem simplexParameterHomeo_apply {n : ℕ} (w : Convexity.StdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) : simplexParameterHomeo n w i = w.weights i := rfl

theorem simplexParameterHomeo_map {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (w : Convexity.StdSimplex ℝ (Fin (m + 1))) :
    simplexParameterHomeo n (Convexity.StdSimplex.map f w) =
      stdSimplex.map f (simplexParameterHomeo m w) := by
  classical
  ext y
  rw [simplexParameterHomeo_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Convexity.StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum,
    Finset.sum_apply, ← Finset.sum_eq_of_subset (s₁ := {x | f x = y}) (by simp)
      _ (fun x _ hx ↦ Finsupp.single_eq_of_ne' (by simpa using hx))]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain rfl : f x = y := by simpa using hx
  simp

variable {A B : PtTop.{u}} {n : ℕ}

def singularLabelValue (F : C(simplexParameter n × A.X, B.X)) (U : SimplexCategoryᵒᵖ)
    (α : U.unop ⟶ ⦋n⦌) (x : (PtTop.sing A).obj U) : (PtTop.sing B).obj U :=
  (B.X.toSSetObjEquiv U).symm ⟨
    fun z ↦ F (stdSimplex.map α.toOrderHom (simplexParameterHomeo _ z), A.X.toSSetObjEquiv U x z),
    F.continuous.comp (((stdSimplex.continuous_map α.toOrderHom).comp
      (simplexParameterHomeo _).continuous).prodMk (A.X.toSSetObjEquiv U x).continuous)⟩

theorem singularLabelValue_natural (F : C(simplexParameter n × A.X, B.X))
    {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (α : U.unop ⟶ ⦋n⦌)
    (x : (PtTop.sing A).obj U) :
    singularLabelValue F V (θ.unop ≫ α) (((PtTop.sing A).map θ).toFun x) =
      ((PtTop.sing B).map θ).toFun (singularLabelValue F U α x) := by
  apply (B.X.toSSetObjEquiv V).injective
  apply ContinuousMap.ext
  intro z
  change B.X.toSSetObjEquiv V (singularLabelValue F V (θ.unop ≫ α)
      ((TopCat.toSSet.obj A.X).map θ x)) z =
    B.X.toSSetObjEquiv V ((TopCat.toSSet.obj B.X).map θ (singularLabelValue F U α x)) z
  have hA := TopCat.toSSetObjEquiv_naturality_apply (X := A.X) θ.unop
    (show (TopCat.toSSet.obj A.X).obj U from x) z
  have hB := TopCat.toSSetObjEquiv_naturality_apply (X := B.X) θ.unop
    (show (TopCat.toSSet.obj B.X).obj U from singularLabelValue F U α x) z
  calc
    _ = F (stdSimplex.map (θ.unop ≫ α).toOrderHom (simplexParameterHomeo _ z),
        A.X.toSSetObjEquiv V ((TopCat.toSSet.obj A.X).map θ x) z) := by
      simp only [singularLabelValue, Equiv.apply_symm_apply, ContinuousMap.coe_mk]
    _ = F (stdSimplex.map α.toOrderHom
          (simplexParameterHomeo _ (Convexity.StdSimplex.map θ.unop.toOrderHom z)),
        A.X.toSSetObjEquiv U x (Convexity.StdSimplex.map θ.unop.toOrderHom z)) :=
      congrArg F (Prod.ext
        ((stdSimplex.map_comp_apply θ.unop.toOrderHom α.toOrderHom _).symm.trans
          (congrArg _ (simplexParameterHomeo_map θ.unop.toOrderHom z).symm)) hA)
    _ = _ := by
      have hval : Convexity.StdSimplex.map (ConcreteCategory.hom θ.unop) z =
          Convexity.StdSimplex.map θ.unop.toOrderHom z := rfl
      simpa only [Quiver.Hom.op_unop, Opposite.op_unop, singularLabelValue,
        Equiv.apply_symm_apply, ContinuousMap.coe_mk, hval] using hB.symm

/-- The pointed family with its original angular parameter, obtained by singular evaluation. -/
def singularLabelFamily (F : C(simplexParameter n × A.X, B.X))
    (hF : ∀ t, F (t, A.pt) = B.pt) :
    smash (plus.obj (Δ[n] : SSet.{u})) (PtTop.sing A) ⟶ PtTop.sing B where
  app U := PointedSmash.lift
    (fun t x ↦ Option.elim t ((PtTop.sing B).obj U).point
      (fun a ↦ singularLabelValue F U (SSet.stdSimplex.objEquiv a) x))
    (fun _ ↦ rfl)
    (fun t ↦ by
      cases t with
      | none => rfl
      | some t =>
        apply (B.X.toSSetObjEquiv U).injective
        apply ContinuousMap.ext
        intro z
        change F (stdSimplex.map (SSet.stdSimplex.objEquiv t).toOrderHom (simplexParameterHomeo _ z),
          A.X.toSSetObjEquiv U ((PtTop.sing A).obj U).point z) =
            B.X.toSSetObjEquiv U ((PtTop.sing B).obj U).point z
        simp only [PtTop.sing, Equiv.apply_symm_apply, ContinuousMap.const_apply]
        exact hF _)
  naturality {U V} θ := PointedSmash.hom_ext fun t x ↦ by
    cases t with
    | none => exact ((PtTop.sing B).map θ).map_point.symm
    | some t => exact singularLabelValue_natural F θ (SSet.stdSimplex.objEquiv t) x

end StableAdams.EvenPicardSpectrum.MayRectification
