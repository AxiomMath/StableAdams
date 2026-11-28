module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Diagram
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular loops versus simplicial loops

For a pointed space `W`, the natural map `ν : Sing (Ω W) → Ωₛ (Sing W) = M(C, Sing W)` sends a
singular `m`-simplex `Γ : Δᵐ → Ω W` to the natural family
`φₖ(α)(c) = (t ↦ Γ(α_* t)(ε_c t))`, where `ε_c : Δᵏ → I` is the edge coordinate of the
`k`-simplex `c` of the circle `C = Δ[1]/∂Δ[1]`.
-/

open CategoryTheory Opposite Simplicial Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace LoopComparison

/-- The edge coordinate `ε_c : Δᵏ → I` of a `k`-simplex `c` of the circle. -/
noncomputable def edgeCoord {k : ℕ} (c : Fin (k + 1)) : C(stdSimplex ℝ (Fin (k + 1)), unitInterval) :=
  ⟨fun t => stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut c) t),
    stdSimplexHomeomorphUnitInterval.continuous.comp (stdSimplex.continuous_map _)⟩

lemma map_eq_vertex_of_forall {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {f : X → Y}
    {y : Y} (h : ∀ x, f x = y) (t : stdSimplex ℝ X) : stdSimplex.map f t = stdSimplex.vertex y := by
  ext z
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases hz : z = y
  · subst hz
    simp only [h, Finset.filter_true, stdSimplex.vertex_coe, Pi.single_eq_same]
    exact stdSimplex.sum_eq_one t
  · simp only [h, stdSimplex.vertex_coe, Pi.single_apply, hz, ite_false]
    rw [Finset.filter_false_of_mem fun x _ => fun e => hz e.symm]
    simp

lemma edgeCoord_zero {k : ℕ} (t : stdSimplex ℝ (Fin (k + 1))) : edgeCoord (0 : Fin (k + 1)) t = 1 := by
  change stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut 0) t) = 1
  rw [map_eq_vertex_of_forall (y := 1) (fun x => by simp [Circle.uncut]) t]
  rfl

/-- Naturality of edge coordinates, after evaluation in a loop. -/
lemma loop_edgeCoord_naturality {W : Type*} [TopologicalSpace W] {w : W} (γ : Path w w)
    {k l : ℕ} (θ : Fin (l + 1) →o Fin (k + 1)) (c : Fin (k + 1)) (t : stdSimplex ℝ (Fin (l + 1))) :
    γ (edgeCoord (Circle.act θ c) t) = γ (edgeCoord c (stdSimplex.map θ t)) := by
  by_cases h : ∃ s, ((Circle.uncut c).comp θ) s ≠ 0
  · have e := Circle.uncut_act ((Circle.uncut c).comp θ) h
    rw [Circle.act_comp_uncut] at e
    congr 1
    change stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut (Circle.act θ c)) t) =
      stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut c) (stdSimplex.map θ t))
    rw [e, stdSimplex.map_comp_apply]
    rfl
  · push Not at h
    have h0 : Circle.act θ c = 0 := by
      rw [← Circle.act_comp_uncut]
      exact Circle.act_eq_zero_of_forall h
    rw [h0, edgeCoord_zero, γ.target]
    have : edgeCoord c (stdSimplex.map θ t) = 0 := by
      change stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut c)
        (stdSimplex.map θ t)) = 0
      rw [stdSimplex.map_comp_apply,
        map_eq_vertex_of_forall (f := ⇑(Circle.uncut c) ∘ ⇑θ) (y := 0) h]
      rfl
    rw [this, γ.source]

open PtTop

variable (W : PtTop.{u})

lemma continuous_loopEval {k m : ℕ}
    (Γ : C(stdSimplex ℝ (Fin (m + 1)), Path W.pt W.pt)) (α : Fin (k + 1) → Fin (m + 1))
    (c : Fin (k + 1)) :
    Continuous fun t : stdSimplex ℝ (Fin (k + 1)) => Γ (stdSimplex.map α t) (edgeCoord c t) :=
  continuous_eval.comp ((Γ.continuous.comp (stdSimplex.continuous_map _)).prodMk
    (edgeCoord c).continuous)

/-- The singular `k`-simplex `t ↦ Γ(α_* t)(ε_c t)`. -/
noncomputable def loopSimplex {k m : ℕ} (Γ : C(stdSimplex ℝ (Fin (m + 1)), Path W.pt W.pt))
    (α : Fin (k + 1) → Fin (m + 1)) (c : Fin (k + 1)) :
    C(stdSimplex ℝ (Fin (k + 1)), W.X) :=
  ⟨fun t => Γ (stdSimplex.map α t) (edgeCoord c t), continuous_loopEval W Γ α c⟩

lemma loopSimplex_zero {k m : ℕ} (Γ : C(stdSimplex ℝ (Fin (m + 1)), Path W.pt W.pt))
    (α : Fin (k + 1) → Fin (m + 1)) : loopSimplex W Γ α 0 = ContinuousMap.const _ W.pt := by
  ext t
  change Γ (stdSimplex.map α t) (edgeCoord 0 t) = W.pt
  rw [edgeCoord_zero, Path.target]

/-- The natural family `ν(Γ) ∈ M(C, Sing W)_m`. -/
noncomputable def nuFam {m : ℕ} (Γ : C(stdSimplex ℝ (Fin (m + 1)), Path W.pt W.pt)) :
    PtSSet.MapFam ptCircle (sing W) ⦋m⦌ where
  app k α := ⟨fun c => (W.X.toSSetObjEquivSet k).symm
      (loopSimplex W Γ α.toOrderHom c.down), by
    change (W.X.toSSetObjEquivSet k).symm (loopSimplex W Γ α.toOrderHom 0) = _
    rw [loopSimplex_zero]
    rfl⟩
  nat {k l} θ α a := by
    obtain ⟨⟨k⟩⟩ := k
    obtain ⟨⟨l⟩⟩ := l
    change (W.X.toSSetObjEquivSet _).symm (loopSimplex W Γ (θ.unop ≫ α).toOrderHom
        (Circle.act θ.unop.toOrderHom a.down)) =
      (TopCat.toSSet.obj W.X).map θ ((W.X.toSSetObjEquivSet _).symm
        (loopSimplex W Γ α.toOrderHom a.down))
    rw [show θ = θ.unop.op from rfl, TopCat.toSSetObjEquivSet_symm_naturality]
    congr 1
    ext t
    change Γ (stdSimplex.map (θ.unop ≫ α).toOrderHom t)
        (edgeCoord (Circle.act θ.unop.toOrderHom a.down) t) =
      Γ (stdSimplex.map α.toOrderHom (stdSimplex.map θ.unop.toOrderHom t))
        (edgeCoord a.down (stdSimplex.map θ.unop.toOrderHom t))
    rw [show stdSimplex.map (θ.unop ≫ α).toOrderHom t =
        stdSimplex.map α.toOrderHom (stdSimplex.map θ.unop.toOrderHom t) by
      rw [stdSimplex.map_comp_apply]; rfl]
    exact loop_edgeCoord_naturality _ θ.unop.toOrderHom a.down t

/-- The comparison `ν : Sing (Ω W) → Ωₛ (Sing W)`. -/
noncomputable def nu : sing (loop W) ⟶ PtSSet.mapObj ptCircle (sing W) where
  app K := ⟨fun γ => by
      obtain ⟨⟨m⟩⟩ := K
      exact nuFam W ((loop W).X.toSSetObjEquivSet _ γ), by
    obtain ⟨⟨m⟩⟩ := K
    apply PtSSet.MapFam.ext
    funext k α
    apply Pointed.Hom.ext
    funext c
    change (W.X.toSSetObjEquivSet k).symm (loopSimplex W ((loop W).X.toSSetObjEquivSet _
      ((TopCat.toSSetObjEquivSet _ _).symm (ContinuousMap.const _ (Path.refl W.pt))))
        α.toOrderHom c.down) = (W.X.toSSetObjEquivSet k).symm (ContinuousMap.const _ W.pt)
    rw [Equiv.apply_symm_apply]
    rfl⟩
  naturality K L ρ := by
    obtain ⟨⟨m⟩⟩ := K
    obtain ⟨⟨m'⟩⟩ := L
    apply Pointed.Hom.ext
    funext γ
    apply PtSSet.MapFam.ext
    funext k α
    apply Pointed.Hom.ext
    funext c
    change (W.X.toSSetObjEquivSet k).symm (loopSimplex W ((loop W).X.toSSetObjEquivSet _
        ((TopCat.toSSet.obj (loop W).X).map ρ γ)) α.toOrderHom c.down) =
      (W.X.toSSetObjEquivSet k).symm (loopSimplex W ((loop W).X.toSSetObjEquivSet _ γ)
        (α ≫ ρ.unop).toOrderHom c.down)
    congr 1
    ext t
    have key : ((loop W).X.toSSetObjEquivSet _ ((TopCat.toSSet.obj (loop W).X).map ρ.unop.op γ))
        (stdSimplex.map α.toOrderHom t) =
        ((loop W).X.toSSetObjEquivSet _ γ) (stdSimplex.map (α ≫ ρ.unop).toOrderHom t) := by
      refine (TopCat.toSSetObjEquivSet_naturality_apply ρ.unop γ _).trans ?_
      rw [stdSimplex.map_comp_apply]
      rfl
    exact congrArg (fun p : (loop W).X => (show Path W.pt W.pt from p) (edgeCoord c.down t)) key

end LoopComparison

end StableAdams.GammaSpaceHomotopyTheory
