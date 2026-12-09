module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The all-vertex fibre criterion over a common simplicial base

For maps `p : X ⟶ C`, `r : Y ⟶ C` and `f : X ⟶ Y` with `f ≫ r = p`:

* `vfib f hf y : fibre p y ⟶ fibre r y`, the actual map of strict vertex fibres (`vfib_ι`);
* `isPullback_fibre`: the strict fibre `fibre p y` with its inclusion is the strict pullback of `p` along the
  vertex `SSet.const y : Δ[0] ⟶ C`;
* `weak_vfib_of_isSharp`: a weak map between two sharp maps to `C` is weak on every strict vertex fibre;
* **`weak_of_vertexFibres`**: if `p` is sharp, `r` is a Kan fibration and `vfib f hf y` is weak for every vertex
  `y` of `C`, then `f` is weak.

The proof factors `f = q ∘ j` with `j` weak and `q` a Kan fibration (`sSetFact`). The map `q ≫ r` is a Kan fibration,
hence sharp, so `j` is weak on vertex fibres. By two-out-of-three the fibre maps of `q` over the vertices of `C`
are weak Kan fibrations, hence trivial fibrations. Every vertex fibre of `q` is a vertex fibre of one of them, so
`q` is a trivial fibration by `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_of_fibres`.

The base `C` is arbitrary: it may be empty or disconnected, and no fibre is assumed nonempty.
-/

noncomputable section

open CategoryTheory Limits Simplicial HomotopicalAlgebra Opposite
open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp

universe u

namespace StableAdams.ConnectiveComplexKTheory.BisimplicialSharpRows

/-! ### Strict vertex fibres -/

section Fibres

variable {X Y C : SSet.{u}} {p : X ⟶ C} {r : Y ⟶ C}

/-- The map of strict fibres over the vertex `y` induced by `f` over `C`. -/
def vfib (f : X ⟶ Y) (hf : f ≫ r = p) (y : C _⦋0⦌) :
    (fibre p y : SSet.{u}) ⟶ (fibre r y : SSet.{u}) :=
  liftFibre y ((fibre p y).ι ≫ f) (by rw [Category.assoc, hf, fibre_ι_comp])

@[reassoc (attr := simp)]
theorem vfib_ι (f : X ⟶ Y) (hf : f ≫ r = p) (y : C _⦋0⦌) :
    vfib f hf y ≫ (fibre r y).ι = (fibre p y).ι ≫ f := rfl

variable (p) in
/-- **The strict fibre is the strict pullback along the vertex.** -/
theorem isPullback_fibre (y : C _⦋0⦌) :
    IsPullback (fibre p y).ι (stdSimplex.isTerminalObj₀.from _) p (SSet.const y : Δ[0] ⟶ C) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by rw [fibre_ι_comp, SSet.comp_const])
    (fun s => liftFibre y s.fst (by rw [s.condition, SSet.comp_const])) (fun s => liftFibre_ι _ _ _)
    (fun s => stdSimplex.isTerminalObj₀.hom_ext _ _) (fun s m h₁ _ => ?_))
  rw [← cancel_mono (fibre p y).ι, h₁, liftFibre_ι]

end Fibres

attribute [local instance] KanQuillen.modelCategory

/-- **A weak map between sharp maps to `C` is weak on every strict vertex fibre.** -/
theorem weak_vfib_of_isSharp {X X' C : SSet.{u}} {p : X ⟶ C} {p' : X' ⟶ C} (w : X ⟶ X') (hw : w ≫ p' = p)
    (hW : weakEquivalences SSet.{u} w) (hp : IsSharp p) (hp' : IsSharp p') (y : C _⦋0⦌) :
    weakEquivalences SSet.{u} (vfib w hw y) := by
  have hb := weak_baseChange_of_isSharp p p' w hw hW hp hp' (SSet.const y : Δ[0] ⟶ C)
  let e₁ := (isPullback_fibre p y).isoPullback
  let e₂ := (isPullback_fibre p' y).isoPullback
  have key : vfib w hw y ≫ e₂.hom =
      e₁.hom ≫ pullback.map p (SSet.const y) p' (SSet.const y) w (𝟙 _) (𝟙 _) (by simp [hw]) (by simp) := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, vfib_ι, Category.assoc, pullback.lift_fst,
        IsPullback.isoPullback_hom_fst_assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (W_of_iso_arrow e₁ e₂ key).2 hb

/-- The fibre map of a Kan fibration over a common base is a Kan fibration. -/
theorem rlp_J_vfib {W Y C : SSet.{u}} {r : Y ⟶ C} (q : W ⟶ Y) (hq : J.{u}.rlp q) (y : C _⦋0⦌) :
    J.{u}.rlp (vfib (p := q ≫ r) q rfl y) := by
  have sq : IsPullback (fibre (q ≫ r) y).ι (vfib (p := q ≫ r) q rfl y) q (fibre r y).ι := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (vfib_ι q rfl y).symm
      (fun s => liftFibre y s.fst (by rw [← Category.assoc, s.condition, Category.assoc, fibre_ι_comp,
        SSet.comp_const])) (fun s => liftFibre_ι _ _ _) (fun s => ?_) (fun s m h₁ _ => ?_))
    · rw [← cancel_mono (fibre r y).ι, Category.assoc, vfib_ι, liftFibre_ι_assoc, s.condition]
    · rw [← cancel_mono (fibre (q ≫ r) y).ι, h₁, liftFibre_ι]
  exact (J.{u}.rlp).of_isPullback sq hq

/-- **The all-vertex fibre criterion.** If `p : X ⟶ C` is sharp, `r : Y ⟶ C` is a Kan fibration, and `f : X ⟶ Y`
over `C` is weak on the strict fibres over every vertex of `C`, then `f` is weak. -/
theorem weak_of_vertexFibres {X Y C : SSet.{u}} {p : X ⟶ C} {r : Y ⟶ C} (f : X ⟶ Y) (hf : f ≫ r = p)
    (hp : IsSharp p) (hr : J.{u}.rlp r) (hfib : ∀ y : C _⦋0⦌, SSetW.IsWeakEquivalence (vfib f hf y)) :
    SSetW.IsWeakEquivalence f := by
  let j := fibRepI sSetFact f
  let q := fibRepP sSetFact f
  have hjq : j ≫ q = f := fibRep_fac sSetFact f
  have hq : J.{u}.rlp q := fibRepP_rlp f
  have hj : weakEquivalences SSet.{u} j := fibRepI_weak f
  have hqr : J.{u}.rlp (q ≫ r) := (J.{u}.rlp).comp_mem _ _ hq hr
  have hjp : j ≫ (q ≫ r) = p := by rw [← Category.assoc, hjq, hf]
  -- the fibre maps of `q` over the vertices of `C` are trivial fibrations
  have hqy : ∀ y : C _⦋0⦌, I.{u}.rlp (vfib (p := q ≫ r) q rfl y) := by
    intro y
    have h1 : weakEquivalences SSet.{u} (vfib j hjp y) :=
      weak_vfib_of_isSharp j hjp hj hp (isSharp_of_kanFibration _ hqr) y
    have h2 : vfib f hf y = vfib j hjp y ≫ vfib (p := q ≫ r) q rfl y := by
      rw [← cancel_mono (fibre r y).ι, vfib_ι, Category.assoc, vfib_ι, vfib_ι_assoc, hjq]
    have h3 : weakEquivalences SSet.{u} (vfib j hjp y ≫ vfib (p := q ≫ r) q rfl y) := by
      rw [← h2]; exact hfib y
    exact keyFacts.trivialFibration_of_fibration _ (rlp_J_vfib q hq y)
      ((weakEquivalences SSet.{u}).of_precomp _ _ h1 h3)
  -- hence `q` is a trivial fibration
  have : Fibration q := (SSet.modelCategoryQuillen.fibration_iff q).2 hq
  have hqI : I.{u}.rlp q := by
    refine rlp_I_of_fibres q fun n t e ht => ?_
    let y : C _⦋0⦌ := r.app _ e
    let t' := liftFibre (p := q ≫ r) y t (by rw [← Category.assoc, ht, SSet.const_comp])
    let b := liftFibre (p := r) y (SSet.const e : Δ[n] ⟶ Y) (by rw [SSet.const_comp])
    have sq : CommSq t' (∂Δ[n]).ι (vfib (p := q ≫ r) q rfl y) b := ⟨by
      rw [← cancel_mono (fibre r y).ι, Category.assoc, vfib_ι, liftFibre_ι_assoc, Category.assoc,
        liftFibre_ι, ht, SSet.comp_const]⟩
    have := hqy y _ (boundary_ι_mem_I n)
    refine ⟨sq.lift ≫ (fibre (q ≫ r) y).ι, ?_, ?_⟩
    · rw [sq.fac_left_assoc, liftFibre_ι]
    · rw [Category.assoc, ← vfib_ι (p := q ≫ r) q rfl y, sq.fac_right_assoc, liftFibre_ι]
  rw [← hjq]
  exact SSetW.IsWeakEquivalence.comp hj (rlp_I_le_weakEquivalences _ hqI)

end StableAdams.ConnectiveComplexKTheory.BisimplicialSharpRows
