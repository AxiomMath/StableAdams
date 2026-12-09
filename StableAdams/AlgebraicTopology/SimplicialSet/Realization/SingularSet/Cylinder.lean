module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-!
# The singular cylinder of a continuous homotopy

For continuous `f₀, f₁ : Y → Z` and a continuous homotopy `h : [0,1] × Y → Z` from `f₀` to `f₁`, the
formula `(u, a) ↦ [s ↦ h(λ_a(s), u(s))]`, `λ_a(s) = ∑_{j : a(j) = 1} s_j`, defines a simplicial homotopy
`Sing Y × Δ[1] → Sing Z` from `Sing f₀` to `Sing f₁`; it is constant on a basepoint fixed by `h`.
Naturality is the regrouping `λ_a(b_* t) = λ_{a b}(t)` of the affine simplex maps. `Sing` is the
coordinate-simplex singular functor `TopCat.toSSet` of the pinned Mathlib.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite unitInterval

namespace StableAdams.SectionedFibrationClassification

namespace SingCyl

universe u

/-! ### The weights `λ_a` -/

section Weights

variable {n : ℕ}

/-- The weight `λ_a(s) = ∑_{j : a(j) = 1} s_j`. -/
noncomputable def wt (a : Fin (n + 1) → Fin 2) (s : stdSimplex ℝ (Fin (n + 1))) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => a j = 1), s j

lemma wt_nonneg (a : Fin (n + 1) → Fin 2) (s : stdSimplex ℝ (Fin (n + 1))) : 0 ≤ wt a s :=
  Finset.sum_nonneg fun j _ => stdSimplex.zero_le s j

lemma wt_le_one (a : Fin (n + 1) → Fin 2) (s : stdSimplex ℝ (Fin (n + 1))) : wt a s ≤ 1 := by
  rw [← stdSimplex.sum_eq_one s]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => stdSimplex.zero_le s j

lemma continuous_wt (a : Fin (n + 1) → Fin 2) : Continuous (wt a) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val

/-- The weight as a point of `[0, 1]`. -/
noncomputable def wtI (a : Fin (n + 1) → Fin 2) (s : stdSimplex ℝ (Fin (n + 1))) : I :=
  ⟨wt a s, wt_nonneg a s, wt_le_one a s⟩

lemma continuous_wtI (a : Fin (n + 1) → Fin 2) : Continuous (wtI a) :=
  (continuous_wt a).subtype_mk _

/-- **Regrouping**: `λ_a(b_* t) = λ_{a b}(t)`. -/
lemma wt_map {m : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (a : Fin (n + 1) → Fin 2) (t : stdSimplex ℝ (Fin (m + 1))) :
    wt a (stdSimplex.map f t) = wt (a ∘ f) t := by
  classical
  unfold wt
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun i => (a ∘ f) i = 1))
    (t := Finset.univ.filter (fun j => a j = 1)) (g := f) (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : a j = 1 := (Finset.mem_filter.1 hj).2
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun h => ⟨h ▸ hj', h⟩, fun h => h.2⟩

lemma wt_const_zero (s : stdSimplex ℝ (Fin (n + 1))) : wt (fun _ => 0) s = 0 := by
  unfold wt
  rw [Finset.filter_false_of_mem (fun j _ => by simp), Finset.sum_empty]

lemma wt_const_one (s : stdSimplex ℝ (Fin (n + 1))) : wt (fun _ => 1) s = 1 := by
  unfold wt
  rw [Finset.filter_true_of_mem (fun j _ => rfl)]
  exact stdSimplex.sum_eq_one s

end Weights

/-! ### The cylinder -/

section Cylinder

variable {Y Z : TopCat.{u}} (H : C(I × Y, Z))

lemma toSSetObjEquiv_map {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (w : (TopCat.toSSet.obj Y).obj U) :
    TopCat.toSSetObjEquivSet Y V ((TopCat.toSSet.obj Y).map θ w) =
      (TopCat.toSSetObjEquivSet Y U w).comp ⟨stdSimplex.map θ.unop.toOrderHom, stdSimplex.continuous_map _⟩ :=
  ContinuousMap.ext fun z => TopCat.toSSetObjEquivSet_naturality_apply θ.unop w z

/-- The value `s ↦ h(λ_a(s), u(s))` of the cylinder on `(u, a)`. -/
noncomputable def cylVal {U : SimplexCategoryᵒᵖ} (w : (TopCat.toSSet.obj Y).obj U) (a : (Δ[1] : SSet.{u}).obj U) :
    (TopCat.toSSet.obj Z).obj U :=
  (TopCat.toSSetObjEquivSet Z U).symm ⟨fun s => H (wtI (SSet.stdSimplex.objEquiv a).toOrderHom s,
    TopCat.toSSetObjEquivSet Y U w s), H.continuous.comp ((continuous_wtI _).prodMk (ContinuousMap.continuous _))⟩

lemma cylVal_apply {U : SimplexCategoryᵒᵖ} (w : (TopCat.toSSet.obj Y).obj U) (a : (Δ[1] : SSet.{u}).obj U)
    (s : stdSimplex ℝ (Fin (U.unop.len + 1))) :
    TopCat.toSSetObjEquivSet Z U (cylVal H w a) s =
      H (wtI (SSet.stdSimplex.objEquiv a).toOrderHom s, TopCat.toSSetObjEquivSet Y U w s) := by
  unfold cylVal
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The singular cylinder** `Sing Y × Δ[1] → Sing Z` of `h`. -/
noncomputable def cyl : TopCat.toSSet.obj Y ⊗ Δ[1] ⟶ TopCat.toSSet.obj Z where
  app U := ↾fun p => cylVal H p.1 p.2
  naturality U V θ := by
    ext ⟨w, a⟩
    apply (TopCat.toSSetObjEquivSet Z V).injective
    ext s
    change TopCat.toSSetObjEquivSet Z V (cylVal H ((TopCat.toSSet.obj Y).map θ w) ((Δ[1] : SSet.{u}).map θ a)) s =
      TopCat.toSSetObjEquivSet Z V ((TopCat.toSSet.obj Z).map θ (cylVal H w a)) s
    rw [toSSetObjEquiv_map, ContinuousMap.comp_apply, cylVal_apply, cylVal_apply, toSSetObjEquiv_map,
      ContinuousMap.comp_apply]
    congr 2
    exact Subtype.ext (wt_map (n := U.unop.len) θ.unop.toOrderHom (SSet.stdSimplex.objEquiv a).toOrderHom s).symm

lemma cyl_apply {U : SimplexCategoryᵒᵖ} (w : (TopCat.toSSet.obj Y).obj U) (a : (Δ[1] : SSet.{u}).obj U)
    (s : stdSimplex ℝ (Fin (U.unop.len + 1))) :
    TopCat.toSSetObjEquivSet Z U ((cyl H).app U (w, a)) s =
      H (wtI (SSet.stdSimplex.objEquiv a).toOrderHom s, TopCat.toSSetObjEquivSet Y U w s) :=
  cylVal_apply H w a s

variable {H} {f₀ f₁ : Y ⟶ Z}

lemma cyl_ι₀ (hf₀ : ∀ y, H (0, y) = f₀ y) : SSet.ι₀ ≫ cyl H = TopCat.toSSet.map f₀ := by
  ext ⟨⟨m⟩⟩ w
  apply (TopCat.toSSetObjEquivSet Z _).injective
  ext s
  change TopCat.toSSetObjEquivSet Z _ ((cyl H).app _ ((SSet.ι₀.app _ w).1, (SSet.ι₀.app _ w).2)) s =
    TopCat.toSSetObjEquivSet Z _ ((TopCat.toSSet.map f₀).app _ w) s
  rw [cyl_apply, TopCat.toSSetObjEquivSet_toSSet_map]
  have h0 : wtI (SSet.stdSimplex.objEquiv (SSet.ι₀.app _ w).2).toOrderHom s = 0 :=
    Subtype.ext ((congrArg (fun g => wt g s) (funext (SSet.ι₀_app_snd_apply w))).trans (wt_const_zero s))
  rw [h0]
  exact hf₀ _

lemma cyl_ι₁ (hf₁ : ∀ y, H (1, y) = f₁ y) : SSet.ι₁ ≫ cyl H = TopCat.toSSet.map f₁ := by
  ext ⟨⟨m⟩⟩ w
  apply (TopCat.toSSetObjEquivSet Z _).injective
  ext s
  change TopCat.toSSetObjEquivSet Z _ ((cyl H).app _ ((SSet.ι₁.app _ w).1, (SSet.ι₁.app _ w).2)) s =
    TopCat.toSSetObjEquivSet Z _ ((TopCat.toSSet.map f₁).app _ w) s
  rw [cyl_apply, TopCat.toSSetObjEquivSet_toSSet_map]
  have h1 : wtI (SSet.stdSimplex.objEquiv (SSet.ι₁.app _ w).2).toOrderHom s = 1 :=
    Subtype.ext ((congrArg (fun g => wt g s) (funext (SSet.ι₁_app_snd_apply w))).trans (wt_const_one s))
  rw [h1]
  exact hf₁ _

variable (H) in
/-- **The simplicial homotopy** `Sing f₀ ≃ Sing f₁` of a continuous homotopy. -/
noncomputable def singHomotopy (hf₀ : ∀ y, H (0, y) = f₀ y) (hf₁ : ∀ y, H (1, y) = f₁ y) :
    SSet.Homotopy (TopCat.toSSet.map f₀) (TopCat.toSSet.map f₁) where
  h := cyl H
  h₀ := cyl_ι₀ hf₀
  h₁ := cyl_ι₁ hf₁
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **The cylinder fixes a basepoint fixed by `h`.** -/
lemma cyl_base {y₀ : Y} {z₀ : Z} (hH : ∀ t, H (t, y₀) = z₀) {U : SimplexCategoryᵒᵖ}
    (w : (TopCat.toSSet.obj Y).obj U) (hw : ∀ s, TopCat.toSSetObjEquivSet Y U w s = y₀) (a : (Δ[1] : SSet.{u}).obj U)
    (s : stdSimplex ℝ (Fin (U.unop.len + 1))) : TopCat.toSSetObjEquivSet Z U ((cyl H).app U (w, a)) s = z₀ := by
  rw [cyl_apply, hw]
  exact hH _

end Cylinder

end SingCyl

end StableAdams.SectionedFibrationClassification

namespace StableAdams.SectionedFibrationClassification

universe u

open CategoryTheory MonoidalCategory Simplicial unitInterval SingCyl

/-- **The singular cylinder of a continuous homotopy** (`R_b = TopCat.toSSet`, the coordinate-simplex
singular functor of the pinned Mathlib): for continuous `f₀, f₁ : Y → Z` and a continuous homotopy
`h : [0,1] × Y → Z` from `f₀` to `f₁` there is a simplicial homotopy `R_b Y × Δ[1] → R_b Z` from `R_b f₀`
to `R_b f₁`, given on `(u, a)` by `s ↦ h(λ_a(s), u(s))`, `λ_a(s) = ∑_{a(j)=1} s_j`; it sends constant
simplices at a basepoint fixed by `h` to constant simplices. -/
theorem continuous_homotopy_singular_cylinder {Y Z : TopCat.{u}} (f₀ f₁ : Y ⟶ Z) (h : C(I × Y, Z))
    (hf₀ : ∀ y, h (0, y) = f₀ y) (hf₁ : ∀ y, h (1, y) = f₁ y) :
    ∃ G : SSet.Homotopy (TopCat.toSSet.map f₀) (TopCat.toSSet.map f₁),
      (∀ (U : SimplexCategoryᵒᵖ) (w : (TopCat.toSSet.obj Y).obj U) (a : (Δ[1] : SSet.{u}).obj U)
          (s : stdSimplex ℝ (Fin (U.unop.len + 1))),
        TopCat.toSSetObjEquivSet Z U (G.h.app U (w, a)) s =
          h (wtI (SSet.stdSimplex.objEquiv a).toOrderHom s, TopCat.toSSetObjEquivSet Y U w s)) ∧
      ∀ (y₀ : Y) (z₀ : Z), (∀ t, h (t, y₀) = z₀) → ∀ (U : SimplexCategoryᵒᵖ) (w : (TopCat.toSSet.obj Y).obj U),
        (∀ s, TopCat.toSSetObjEquivSet Y U w s = y₀) → ∀ (a : (Δ[1] : SSet.{u}).obj U) s,
          TopCat.toSSetObjEquivSet Z U (G.h.app U (w, a)) s = z₀ :=
  ⟨singHomotopy h hf₀ hf₁, fun _ w a s => cyl_apply h w a s,
    fun _ _ hH _ w hw a s => cyl_base hH w hw a s⟩

end StableAdams.SectionedFibrationClassification
