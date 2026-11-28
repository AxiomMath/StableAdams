module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.LiftingFunction
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Base change and twisted naturality of fibre homotopy triviality; simplices

Continuation of
`StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.LiftingFunction`.  For a
fibration `p : E → B` with a lifting
function `L` and a map `σ : Δ → B` from a space contracted to a point, the maps
`Φ : Δ × F → σ* E` of fibre homotopy triviality depend on the contraction.

* `contrPhi_changeBase`: for two contractions `c₀` to `v₀` and `c₁` to `v₁` of `Δ`, such that
  `c₀ (x, ·)` is homotopic rel end-points, continuously in `x`, to the concatenation of the path
  `c₀ (v₁, ·)` with `c₁ (x, ·)`, the map `Φ` for `c₀` is homotopic over `Δ` to `Φ` for `c₁`
  composed with the transport `F_{σ v₀} → F_{σ v₁}` along `σ ∘ c₀ (v₁, ·)`.
* `contrPhi_natural_twisted`: the resulting twisted naturality of `Φ` for a map `j : Δ' → Δ`
  intertwining the contractions to `v₀'` and `v₁ = j v₀'` (the strict version, for `v₁ = v₀`, is
  `contrPhi_natural`).
* `stdSimplexContraction`: the straight-line contraction of the standard simplex
  `StdSimplex ℝ M` (`M` finite) to a point, natural for continuous affine maps
  (`stdSimplexContraction_natural`, e.g. for `StdSimplex.map g`), for which the hypotheses of the
  previous results hold (`stdSimplex_contrPhi_natural_twisted`: the twisted naturality for faces).
-/

@[expose] public section

noncomputable section

open scoped ContinuousMap

local notation "I" => unitInterval

namespace StableAdams.EtaleHomotopyType.OddSphere.Fibration

universe u v w w' uM uM'

variable {B : Type v} {E : Type u} [TopologicalSpace B] [TopologicalSpace E]

/-- Precomposition preserves homotopies over a base. -/
theorem HomotopicOver.precomp {Y : Type u} {Z : Type v} {Z' : Type w'} {A : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace A]
    {π : C(Y, A)} {ρ : C(Z, A)} {f₀ f₁ : C(Z, Y)} (h : HomotopicOver π ρ f₀ f₁) (g : C(Z', Z)) :
    HomotopicOver π (ρ.comp g) (f₀.comp g) (f₁.comp g) := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun y => H (y.1, g y.2)
           continuous_toFun := H.continuous.comp (continuous_fst.prodMk (g.continuous.comp
             continuous_snd))
           map_zero_left := fun z => H.apply_zero (g z)
           map_one_left := fun z => H.apply_one (g z)
           prop' := fun s => ContinuousMap.ext fun z => congrArg (fun k => k (g z)) (H.prop s) }⟩

/-- Replace the end maps and the base map of a homotopy over a base by equal ones. -/
theorem HomotopicOver.congr {Y : Type u} {Z : Type v} {A : Type w} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace A] {π : C(Y, A)} {ρ ρ' : C(Z, A)}
    {f₀ f₁ f₀' f₁' : C(Z, Y)} (h : HomotopicOver π ρ f₀ f₁) (h₀ : f₀ = f₀') (h₁ : f₁ = f₁')
    (hρ : ρ = ρ') : HomotopicOver π ρ' f₀' f₁' := by
  subst h₀ h₁ hρ
  exact h

section BaseChange

variable {p : C(E, B)} (L : LiftingFunction p) {Δ : Type w} {Δ' : Type w'} [TopologicalSpace Δ]
  [TopologicalSpace Δ'] {v₀ : Δ} {v₀' : Δ'} (c : Contraction Δ v₀) (c' : Contraction Δ' v₀')
  (σ : C(Δ, B)) (j : C(Δ', Δ))

/-- Change of the base point of the contraction.  Let `c₀` and `c₁` be contractions of `Δ` to
`v₀` and `v₁`.  Suppose the path `c₀ (x, ·)` is homotopic relative to its end-points, continuously
in `x`, to the concatenation `γ' (x, ·)` of the path `c₀ (v₁, ·)` from `v₀` to `v₁` with the path
`c₁ (x, ·)` (this is the data `γ'`, `K`).  Then `Φ` for `c₀` is homotopic over `Δ` to `Φ` for
`c₁` precomposed with the transport `F_{σ v₀} → F_{σ v₁}` along `σ ∘ c₀ (v₁, ·)`. -/
theorem contrPhi_changeBase {v₁ : Δ} (c₁ : Contraction Δ v₁)
    (γ' : C(Δ × I, Δ)) (K : C((I × Δ) × I, Δ))
    (hγ₁ : ∀ x (t u : I), (u : ℝ) = t / 2 → γ' (x, u) = c.toContinuousMap (v₁, t))
    (hγ₂ : ∀ x (t u : I), (u : ℝ) = (1 + t) / 2 → γ' (x, u) = c₁.toContinuousMap (x, t))
    (hK₀ : ∀ x t, K ((0, x), t) = c.toContinuousMap (x, t))
    (hK₁ : ∀ x t, K ((1, x), t) = γ' (x, t))
    (hKs : ∀ s x, K ((s, x), 0) = v₀) (hKt : ∀ s x, K ((s, x), 1) = x) :
    HomotopicOver (pullbackProj p σ) ContinuousMap.fst (contrPhi L c σ rfl)
      ((contrPhi L c₁ σ rfl).comp
        ((ContinuousMap.id Δ).prodMap (L.transport (Path.map (c.toPath v₁) σ.continuous)))) := by
  let e : C(Δ × fiber p (σ v₀), E) := (fiberIncl p (σ v₀)).comp ContinuousMap.snd
  let α : C((Δ × fiber p (σ v₀)) × I, B) :=
    ⟨fun y => σ (c.toContinuousMap (v₁, y.2)), by fun_prop⟩
  let β : C((Δ × fiber p (σ v₀)) × I, B) :=
    ⟨fun y => σ (c₁.toContinuousMap (y.1.1, y.2)), by fun_prop⟩
  let γ : C((Δ × fiber p (σ v₀)) × I, B) := ⟨fun y => σ (γ' (y.1.1, y.2)), by fun_prop⟩
  have hα : ∀ a, α (a, 0) = p (e a) := fun a => by
    show σ (c.toContinuousMap (v₁, 0)) = p a.2.1
    rw [c.map_zero]
    exact a.2.2.symm
  have hβ : ∀ a, β (a, 0) = α (a, 1) := fun a => by
    show σ (c₁.toContinuousMap (a.1, 0)) = σ (c.toContinuousMap (v₁, 1))
    rw [c₁.map_zero, c.map_one]
  have hγ : ∀ a, γ (a, 0) = p (e a) := fun a => by
    show σ (γ' (a.1, 0)) = p a.2.1
    rw [show γ' (a.1, 0) = c.toContinuousMap (v₁, 0) from hγ₁ a.1 0 0 (by simp), c.map_zero]
    exact a.2.2.symm
  have H1 := (L.homotopic_comp e α β γ hα hβ hγ
    (fun a t u h => by
      show σ (γ' (a.1, u)) = σ (c.toContinuousMap (v₁, t))
      rw [hγ₁ a.1 t u h])
    (fun a t u h => by
      show σ (γ' (a.1, u)) = σ (c₁.toContinuousMap (a.1, t))
      rw [hγ₂ a.1 t u h])).congr_g (fun a => by
        show σ (c₁.toContinuousMap (a.1, 1)) = σ a.1
        rw [c₁.map_one])
  let Q : C(I × (Δ × fiber p (σ v₀)), mapPath p) :=
    mapPathMk p ⟨fun x => e x.2, by fun_prop⟩
      ⟨fun y => σ (K ((y.1.1, y.1.2.1), y.2)), by fun_prop⟩
      (fun x => by
        show σ (K ((x.1, x.2.1), 0)) = p x.2.2.1
        rw [hKs]
        exact x.2.2.2.symm)
  have H2 := L.endMap_comp_homotopic Q (fun a => σ a.1) (fun s a => by
    show σ (K ((s, a.1), 1)) = σ a.1
    rw [hKt])
  have h0 : Q.curry 0 = contrPhiProb c σ rfl := by
    refine ContinuousMap.ext fun a => mapPath_ext rfl fun t => ?_
    show σ (K ((0, a.1), t)) = σ (c.toContinuousMap (a.1, t))
    rw [hK₀]
  have h1 : Q.curry 1 = mapPathMk p e γ hγ := by
    refine ContinuousMap.ext fun a => mapPath_ext rfl fun t => ?_
    show σ (K ((1, a.1), t)) = σ (γ' (a.1, t))
    rw [hK₁]
  obtain ⟨H⟩ := (H1.trans (H2.congr (congrArg _ h0) (congrArg _ h1)).symm).symm
  exact ⟨{ toFun := fun y => ⟨(y.2.1, H y), (H.prop y.1 y.2).symm⟩
           continuous_toFun := Continuous.subtype_mk
             ((continuous_fst.comp continuous_snd).prodMk H.continuous) _
           map_zero_left := fun a => pullbackSpace_ext p σ rfl (H.apply_zero a)
           map_one_left := fun a => pullbackSpace_ext p σ rfl (H.apply_one a)
           prop' := fun _ => rfl }⟩

/-- Twisted naturality of `Φ`.  Let `c₁` be a contraction of `Δ` to `v₁` and let `j : Δ' → Δ`
intertwine the contractions `c'` of `Δ'` and `c₁` (so `j v₀' = v₁`), and suppose the data `γ'`,
`K` of `contrPhi_changeBase` for the contractions `c` and `c₁`.  Then
`Φ_σ ∘ (j × id) ≃ (pullback map of j) ∘ Φ_{σ ∘ j} ∘ (id × T)` over `j ∘ fst`, where `T` is the
transport along `σ ∘ c (v₁, ·)` from the fibre over `σ v₀` to the fibre over `σ v₁`. -/
theorem contrPhi_natural_twisted {v₁ : Δ} (c₁ : Contraction Δ v₁)
    (hj : ∀ x t, j (c'.toContinuousMap (x, t)) = c₁.toContinuousMap (j x, t))
    (γ' : C(Δ × I, Δ)) (K : C((I × Δ) × I, Δ))
    (hγ₁ : ∀ x (t u : I), (u : ℝ) = t / 2 → γ' (x, u) = c.toContinuousMap (v₁, t))
    (hγ₂ : ∀ x (t u : I), (u : ℝ) = (1 + t) / 2 → γ' (x, u) = c₁.toContinuousMap (x, t))
    (hK₀ : ∀ x t, K ((0, x), t) = c.toContinuousMap (x, t))
    (hK₁ : ∀ x t, K ((1, x), t) = γ' (x, t))
    (hKs : ∀ s x, K ((s, x), 0) = v₀) (hKt : ∀ s x, K ((s, x), 1) = x) :
    HomotopicOver (pullbackProj p σ) (j.comp ContinuousMap.fst)
      ((contrPhi L c σ rfl).comp (j.prodMap (ContinuousMap.id _)))
      ((pullbackMap p σ j).comp ((contrPhi L c' (σ.comp j)
          (congrArg σ (Contraction.map_basepoint c₁ c' j hj))).comp
        ((ContinuousMap.id Δ').prodMap
          (L.transport (Path.map (c.toPath v₁) σ.continuous))))) := by
  have h := (contrPhi_changeBase L c σ c₁ γ' K hγ₁ hγ₂ hK₀ hK₁ hKs hKt).precomp
    (j.prodMap (ContinuousMap.id _))
  have hn := contrPhi_natural L c₁ c' σ rfl j hj
  refine h.congr rfl ?_ rfl
  refine ContinuousMap.ext fun a => ?_
  have := congrArg (fun f => f (a.1, L.transport (Path.map (c.toPath v₁) σ.continuous) a.2)) hn
  exact this

end BaseChange

/-! ### The standard simplex -/

section StdSimplex

open Convexity

variable {M : Type uM} [Finite M]

/-- Binary convex combinations of points of the standard simplex `StdSimplex ℝ M` (`M` finite)
depend continuously on the weight `s` and on the two points. -/
theorem continuous_convexCombPair_stdSimplex {T : Type*} [TopologicalSpace T] {s : T → I}
    {a b : T → StdSimplex ℝ M} (hs : Continuous s) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => convexCombPair (R := ℝ) (unitInterval.symm (s x)) (s x)
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (a x) (b x) := by
  refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous_iff.2
    (continuous_pi fun i => ?_)
  simp only [Function.comp_def, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
  have ha' := (StdSimplex.continuous_weights_apply (R := ℝ) (M := M) i).comp ha
  have hb' := (StdSimplex.continuous_weights_apply (R := ℝ) (M := M) i).comp hb
  have hs' : Continuous fun x => ((s x : I) : ℝ) := continuous_subtype_val.comp hs
  fun_prop

/-- The straight-line contraction `(x, t) ↦ (1 - t) • v₀ + t • x` of the standard simplex
`StdSimplex ℝ M` (`M` finite) to the point `v₀`. -/
def stdSimplexContraction (v₀ : StdSimplex ℝ M) : Contraction (StdSimplex ℝ M) v₀ where
  toContinuousMap :=
    ⟨fun y => convexCombPair (R := ℝ) (unitInterval.symm y.2) y.2 (unitInterval.nonneg _)
        (unitInterval.nonneg _) (by simp) v₀ y.1,
      continuous_convexCombPair_stdSimplex continuous_snd continuous_const continuous_fst⟩
  map_zero _ := StdSimplex.ext (by simp)
  map_one _ := StdSimplex.ext (by simp)

/-- The straight-line contractions of standard simplices are natural for continuous affine maps
`j` (for instance `StdSimplex.map g`, see `StdSimplex.isAffineMap_map`) sending the base point to
the base point: this is the hypothesis of `contrPhi_natural`. -/
theorem stdSimplexContraction_natural {N : Type uM'} [Finite N] {v₀' : StdSimplex ℝ M}
    {v₀ : StdSimplex ℝ N} (j : C(StdSimplex ℝ M, StdSimplex ℝ N)) (hj : IsAffineMap ℝ j)
    (hv : j v₀' = v₀) (x : StdSimplex ℝ M) (t : I) :
    j ((stdSimplexContraction v₀').toContinuousMap (x, t)) =
      (stdSimplexContraction v₀).toContinuousMap (j x, t) := by
  subst hv
  exact hj.map_convexCombPair _ _ _ _ _

/-- For the standard simplex, the data `γ'`, `K` of `contrPhi_changeBase` exist for the
straight-line contractions to any two points `v₀`, `v₁`: `γ'` is the concatenation of the segment
from `v₀` to `v₁` and the segment from `v₁` to `x`, and `K` is the straight-line homotopy
between the segment from `v₀` to `x` and this concatenation. -/
private theorem exists_baseChange_data (v₀ v₁ : StdSimplex ℝ M) :
    ∃ (γ' : C(StdSimplex ℝ M × I, StdSimplex ℝ M))
      (K : C((I × StdSimplex ℝ M) × I, StdSimplex ℝ M)),
      (∀ x (t u : I), (u : ℝ) = t / 2 →
        γ' (x, u) = (stdSimplexContraction v₀).toContinuousMap (v₁, t)) ∧
      (∀ x (t u : I), (u : ℝ) = (1 + t) / 2 →
        γ' (x, u) = (stdSimplexContraction v₁).toContinuousMap (x, t)) ∧
      (∀ x t, K ((0, x), t) = (stdSimplexContraction v₀).toContinuousMap (x, t)) ∧
      (∀ x t, K ((1, x), t) = γ' (x, t)) ∧
      (∀ s x, K ((s, x), 0) = v₀) ∧ (∀ s x, K ((s, x), 1) = x) := by
  let c₀ := stdSimplexContraction v₀
  let c₁ := stdSimplexContraction v₁
  have hcat : ∀ x : StdSimplex ℝ M, (c₀.path v₁) 1 = (c₁.path x) 0 := fun x =>
    (c₀.map_one v₁).trans (c₁.map_zero x).symm
  let γ' : C(StdSimplex ℝ M × I, StdSimplex ℝ M) :=
    ⟨fun y => pathConcat (c₀.path v₁) (c₁.path y.1) (2 * y.2),
      continuous_pathConcat (T := StdSimplex ℝ M × I) (γ := fun _ => c₀.path v₁)
        (δ := fun y => c₁.path y.1) (u := fun y => 2 * y.2) continuous_const
        (c₁.toContinuousMap.curry.continuous.comp continuous_fst) (by fun_prop)
        (fun y => hcat y.1)⟩
  let K : C((I × StdSimplex ℝ M) × I, StdSimplex ℝ M) :=
    ⟨fun y => convexCombPair (R := ℝ) (unitInterval.symm y.1.1) y.1.1 (unitInterval.nonneg _)
        (unitInterval.nonneg _) (by simp) (c₀.toContinuousMap (y.1.2, y.2))
        (γ' (y.1.2, y.2)),
      continuous_convexCombPair_stdSimplex (continuous_fst.comp continuous_fst)
        (c₀.toContinuousMap.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
          continuous_snd))
        (γ'.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  have h2 : ∀ (t u : I), (u : ℝ) = t / 2 → 2 * (u : ℝ) = t := fun t u h => by rw [h]; ring
  have h2' : ∀ (t u : I), (u : ℝ) = (1 + t) / 2 → 2 * (u : ℝ) = 1 + t := fun t u h => by
    rw [h]; ring
  refine ⟨γ', K, fun x t u h => ?_, fun x t u h => ?_, fun x t => ?_, fun x t => ?_,
    fun s x => ?_, fun s x => ?_⟩
  · show pathConcat (c₀.path v₁) (c₁.path x) (2 * (u : ℝ)) = c₀.path v₁ t
    rw [h2 t u h]
    exact pathConcat_apply_left _ _ t
  · show pathConcat (c₀.path v₁) (c₁.path x) (2 * (u : ℝ)) = c₁.path x t
    rw [h2' t u h]
    exact pathConcat_one_add _ _ (hcat x) t
  · exact StdSimplex.ext (by simp [K, c₀])
  · exact StdSimplex.ext (by simp [K, c₀])
  · show convexCombPair (R := ℝ) (unitInterval.symm s) s (unitInterval.nonneg _)
      (unitInterval.nonneg _) (by simp) (c₀.toContinuousMap (x, 0))
        (pathConcat (c₀.path v₁) (c₁.path x) (2 * ((0 : I) : ℝ))) = v₀
    rw [c₀.map_zero]
    have : pathConcat (c₀.path v₁) (c₁.path x) (2 * ((0 : I) : ℝ)) = v₀ := by
      have h0 : 2 * ((0 : I) : ℝ) = ((0 : I) : ℝ) := by simp
      rw [h0, pathConcat_apply_left]
      exact c₀.map_zero v₁
    rw [this]
    exact convexCombPair_same _ _ _
  · show convexCombPair (R := ℝ) (unitInterval.symm s) s (unitInterval.nonneg _)
      (unitInterval.nonneg _) (by simp) (c₀.toContinuousMap (x, 1))
        (pathConcat (c₀.path v₁) (c₁.path x) (2 * ((1 : I) : ℝ))) = x
    rw [c₀.map_one]
    have : pathConcat (c₀.path v₁) (c₁.path x) (2 * ((1 : I) : ℝ)) = x := by
      have h1 : 2 * ((1 : I) : ℝ) = 1 + ((1 : I) : ℝ) := by simp; norm_num
      rw [h1, pathConcat_one_add _ _ (hcat x)]
      exact c₁.map_one x
    rw [this]
    exact convexCombPair_same _ _ _

/-- Twisted naturality of `Φ` for faces of standard simplices.  Let `g : M' → M` and let `j` be
the induced affine map `StdSimplex ℝ M' → StdSimplex ℝ M`, with `j v₀' = v₁`.  Then
`Φ_σ ∘ (j × id) ≃ (pullback map of j) ∘ Φ_{σ ∘ j} ∘ (id × T)` over `j ∘ fst`, where `Φ_σ` is
taken for the straight-line contraction to `v₀`, `Φ_{σ ∘ j}` for the one to `v₀'`, and `T` is
the transport along the segment `σ ∘ [v₀, v₁]`.  (For `v₀ = v₁` this is the strict naturality
`contrPhi_natural`.) -/
theorem stdSimplex_contrPhi_natural_twisted {M' : Type uM'} [Finite M'] {p : C(E, B)}
    (L : LiftingFunction p) (g : M' → M) (v₀' : StdSimplex ℝ M') (v₀ v₁ : StdSimplex ℝ M)
    (hv : StdSimplex.map g v₀' = v₁) (σ : C(StdSimplex ℝ M, B)) :
    HomotopicOver (pullbackProj p σ)
      ((⟨StdSimplex.map g, StdSimplex.continuous_map ℝ g⟩ :
        C(StdSimplex ℝ M', StdSimplex ℝ M)).comp ContinuousMap.fst)
      ((contrPhi L (stdSimplexContraction v₀) σ rfl).comp
        ((⟨StdSimplex.map g, StdSimplex.continuous_map ℝ g⟩ :
          C(StdSimplex ℝ M', StdSimplex ℝ M)).prodMap (ContinuousMap.id _)))
      ((pullbackMap p σ ⟨StdSimplex.map g, StdSimplex.continuous_map ℝ g⟩).comp
        ((contrPhi L (stdSimplexContraction v₀')
            (σ.comp ⟨StdSimplex.map g, StdSimplex.continuous_map ℝ g⟩)
            (congrArg σ hv)).comp
          ((ContinuousMap.id (StdSimplex ℝ M')).prodMap
            (L.transport (Path.map ((stdSimplexContraction v₀).toPath v₁) σ.continuous))))) := by
  obtain ⟨γ', K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_baseChange_data v₀ v₁
  exact contrPhi_natural_twisted L (stdSimplexContraction v₀) (stdSimplexContraction v₀') σ
    ⟨StdSimplex.map g, StdSimplex.continuous_map ℝ g⟩ (stdSimplexContraction v₁)
    (fun x t => stdSimplexContraction_natural _ (StdSimplex.isAffineMap_map ℝ g) hv x t)
    γ' K h₁ h₂ h₃ h₄ h₅ h₆

end StdSimplex

end StableAdams.EtaleHomotopyType.OddSphere.Fibration
