module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.FiberwiseDiscRetraction
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Curve families are coverings at infinity over compact base regions

The covering hypothesis of the fibrewise disc
retraction for the actual curve family of a finite projection `G : ℂ[x₀, …, x_m] → A` whose coordinate map is a
covering off `{H = 0}`, `H` in Noether position in `x₀`: over a compact `C ⊆ ℂ^m`, with `R` beyond the uniform branch
bound (`exists_uniform_root_bound`), the map `x ↦ (x(G x₀), (x(G xᵢ₊₁))ᵢ)` from `{x | σ x ∈ C, ‖x(G x₀)‖ ≥ R}` to
`{‖z‖ ≥ R} × C` is a covering map.

* `famBaseSet`, `famP`, `famS`: the points over `C`, the fibre coordinate and the base map;
* **`isCoveringMap_famProj_curve`**.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
  (C : Set (Fin m → ℂ))

/-- The points over `C`. -/
def famBaseSet : Set (AffPt A) := {x | (fun i => x (G (X i.succ))) ∈ C}

/-- The fibre coordinate. -/
def famP (x : TopCat.of (famBaseSet G C)) : ℂ := x.1 (G (X 0))

/-- The base map. -/
def famS (x : TopCat.of (famBaseSet G C)) : C := ⟨fun i => x.1 (G (X i.succ)), x.2⟩

lemma continuous_famP : Continuous (famP G C) :=
  (AffPt.continuous_apply _).comp continuous_subtype_val

lemma continuous_famS : Continuous (famS G C) :=
  Continuous.subtype_mk (continuous_pi fun _ => (AffPt.continuous_apply _).comp continuous_subtype_val) _

variable {G C}

/-- **The curve family is a covering at infinity over `C`.** -/
theorem isCoveringMap_famProj_curve {H : MvPolynomial (Fin (m + 1)) ℂ}
    (hcov : IsCoveringMapOn (coordMap G) {z | MvPolynomial.eval z H ≠ 0}) {R : ℝ}
    (hR : ∀ z : Fin (m + 1) → ℂ, R ≤ ‖z 0‖ → Fin.tail z ∈ C → MvPolynomial.eval z H ≠ 0) :
    IsCoveringMap (famProj (famP G C) (famS G C) R) := by
  let T : Set (Fin (m + 1) → ℂ) := {z | R ≤ ‖z 0‖ ∧ Fin.tail z ∈ C}
  have hT : IsCoveringMapOn (coordMap G) T := hcov.mono fun z hz => hR z hz.1 hz.2
  have hc := hT.isCoveringMap_restrictPreimage
  let α : famOut (famP G C) R ≃ₜ (coordMap G ⁻¹' T) :=
    { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let β : T ≃ₜ famBase (Y := C) R :=
    { toFun := fun z => ⟨(z.1 0, ⟨Fin.tail z.1, z.2.2⟩), z.2.1⟩
      invFun := fun w => ⟨Fin.cons w.1.1 w.1.2.1, by
        refine ⟨?_, ?_⟩
        · show R ≤ ‖(Fin.cons w.1.1 w.1.2.1 : Fin (m + 1) → ℂ) 0‖
          rw [Fin.cons_zero]; exact w.2
        · show Fin.tail (Fin.cons w.1.1 w.1.2.1 : Fin (m + 1) → ℂ) ∈ C
          rw [Fin.tail_cons]; exact w.1.2.2⟩
      left_inv := fun z => Subtype.ext (Fin.cons_self_tail z.1)
      right_inv := fun w => by
        apply Subtype.ext
        show ((Fin.cons w.1.1 w.1.2.1 : Fin (m + 1) → ℂ) 0, (⟨Fin.tail (Fin.cons w.1.1 w.1.2.1 : Fin (m + 1) → ℂ),
          _⟩ : C)) = w.1
        rw [Fin.cons_zero]
        rfl
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ((_root_.continuous_apply 0).comp continuous_subtype_val)
          (Continuous.subtype_mk ?_ _)) _
        exact continuous_pi fun i => (_root_.continuous_apply i.succ).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cons_zero]
          exact continuous_fst.comp continuous_subtype_val
        · simp only [Fin.cons_succ]
          exact (_root_.continuous_apply i).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) }
  have heq : famProj (famP G C) (famS G C) R = β ∘ (T.restrictPreimage (coordMap G)) ∘ α := by
    funext x; rfl
  rw [heq]
  exact (hc.comp_homeomorph α).homeomorph_comp β

variable (G C)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
