module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Prism
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.PathFibration
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedCurry
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedReplete
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.FunComplex
open StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.MarkedFun

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {K E : SSet.{u}} [E.Quasicategory]
  {f g : K ⟶ (core E : SSet.{u})}
  (H : K ⊗ Δ[1] ⟶ E)
  (h₀ : SSet.ι₀ ≫ H = f ≫ (core E).ι)
  (h₁ : SSet.ι₁ ≫ H = g ≫ (core E).ι)

private abbrev degeneracy := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op

/-- The exact vertical edge of a prism at a vertex. -/
def prismVerticalEdge (a : K _⦋0⦌) : E _⦋1⦌ :=
  H.app _ (K.map degeneracy a, DerPB.ι1)

include h₀ h₁ in
private theorem horizontal (i : Fin 2) (e : K _⦋1⦌) :
    IsEquivEdge (SSet.Edge.mk' (H.app _ (e, DerPB.dI i))) := by
  fin_cases i
  · have q := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋1⦌)) e
    change H.app _ (e, DerPB.dI 0) = (f.app _ e).1 at q
    exact (isEquivEdge_congr (SSet.Edge.mk' (H.app (op ⦋1⦌) (e, DerPB.dI 0)))
      (SSet.Edge.mk' (f.app (op ⦋1⦌) e).1) q).2 (isEquivEdge_of_core _)
  · have q := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e
    change H.app _ (e, DerPB.dI 1) = (g.app _ e).1 at q
    exact (isEquivEdge_congr (SSet.Edge.mk' (H.app (op ⦋1⦌) (e, DerPB.dI 1)))
      (SSet.Edge.mk' (g.app (op ⦋1⦌) e).1) q).2 (isEquivEdge_of_core _)

private def edgeSquare (a : K _⦋1⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E :=
  (Δ[1] ◁ SSet.yonedaEquiv.symm a) ≫ (β_ (Δ[1] : SSet.{u}) K).hom ≫ H

omit [E.Quasicategory] in
private theorem edgeSquare_eval (a : K _⦋1⦌) (i : Fin 2) :
    (StableAdams.SectionedFibrationClassification.PW.evalAt (K := (Δ[1] : SSet.{u})) (E := E) (DerPB.vI i)).app _ (edgeSquare H a) =
      H.app _ (a, DerPB.dI i) := by
  rw [evalAt_edge]
  change H.app _ ((SSet.yonedaEquiv.symm a).app _ (idS _), DerPB.dI i) = _
  exact congrArg (fun v : K _⦋1⦌ => H.app (op ⦋1⦌) (v, DerPB.dI i))
    (SSet.yonedaEquiv_symm_app_id a)

omit [E.Quasicategory] in
private theorem edgeSquare_face (a : K _⦋1⦌) (i : Fin 2) :
    onEdge Δ[1] E ((Fun (Δ[1] : SSet.{u}) E).δ i (edgeSquare H a)) DerPB.ι1 =
      prismVerticalEdge H (K.δ i a) := by
  change H.app _ ((SSet.yonedaEquiv.symm a).app _
    ((SSet.stdSimplex.δ i).app _ ((Δ[0] : SSet.{u}).map degeneracy (stdSimplex.const 0 0 _))),
      DerPB.ι1) = _
  have e : (SSet.stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _
      ((Δ[0] : SSet.{u}).map degeneracy (stdSimplex.const 0 0 _)) =
      (Δ[1] : SSet.{u}).map degeneracy ((SSet.stdSimplex.δ i).app _ (stdSimplex.const 0 0 _)) :=
    NatTrans.naturality_apply _ _ _
  rw [e, NatTrans.naturality_apply]
  change H.app _ (K.map degeneracy ((SSet.yonedaEquiv.symm a).app _
    ((SSet.stdSimplex.δ i).app _ (stdSimplex.const 0 0 _))), DerPB.ι1) = _
  have h := congrArg (fun η : (Δ[0] : SSet.{u}) ⟶ K => η.app (op ⦋0⦌) (stdSimplex.const 0 0 (op ⦋0⦌)))
    (SSet.stdSimplex.δ_comp_yonedaEquiv_symm a i)
  change (SSet.yonedaEquiv.symm a).app _
    ((SSet.stdSimplex.δ i).app _ (stdSimplex.const 0 0 _)) =
      (SSet.yonedaEquiv.symm (K.δ i a)).app _ (stdSimplex.const 0 0 _) at h
  rw [h, SSet.yonedaEquiv_symm_zero, StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor.const_app_zero]
  rfl

include h₀ h₁ in
private theorem edge_vertical_iff (a : K _⦋1⦌) :
    IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H (K.δ 1 a))) ↔
      IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H (K.δ 0 a))) := by
  let W : Set ((Δ[1] : SSet.{u}) _⦋1⦌) := {DerPB.ι1}
  have hQ : IsEquivEdge (SSet.Edge.mk' (X := Fun Δ[1] E) (edgeSquare H a)) := by
    apply isEquivEdge_of_pointwise
    intro t
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [edgeSquare_eval]
    exact horizontal H h₀ h₁ i a
  have e := replete Δ[1] W E (edgeSquare H a) hQ
  constructor
  · intro h
    have h' := e.mp (fun x hx => by
      have : x = DerPB.ι1 := hx
      subst x
      rwa [edgeSquare_face])
    have out := h' DerPB.ι1 (by rfl)
    rwa [edgeSquare_face] at out
  · intro h
    have h' := e.mpr (fun x hx => by
      have : x = DerPB.ι1 := hx
      subst x
      rwa [edgeSquare_face])
    have out := h' DerPB.ι1 (by rfl)
    rwa [edgeSquare_face] at out

include h₀ h₁ in
/-- Vertical equivalence of the prism depends only on the source component. -/
theorem prismVerticalEdge_iff_of_component {a b : K _⦋0⦌}
    (eq : SSet.π₀.mk a = SSet.π₀.mk b) :
    IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H a)) ↔
      IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H b)) := by
  let P : K.π₀ → Prop := SSet.π₀.lift
    (fun v => IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H v))) (by
      intro x y e
      apply propext
      have h := edge_vertical_iff H h₀ h₁ e.edge
      rwa [e.src_eq, e.tgt_eq] at h)
  change P (SSet.π₀.mk a) ↔ P (SSet.π₀.mk b)
  rw [eq]

/-- Factor the given prism into the actual maximal core if each source
component has a representative whose vertical edge is an equivalence. -/
def corePrism
    (hmark : ∀ a : K _⦋0⦌, ∃ b : K _⦋0⦌, SSet.π₀.mk a = SSet.π₀.mk b ∧
      IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H b))) :
    K ⊗ Δ[1] ⟶ (core E : SSet.{u}) :=
  prismToCore H h₀ h₁ (fun a => by
    obtain ⟨b, h, hb⟩ := hmark a
    exact (prismVerticalEdge_iff_of_component H h₀ h₁ h).mpr hb)

theorem corePrism_ι (hmark) : corePrism H h₀ h₁ hmark ≫ (core E).ι = H :=
  rfl

theorem corePrism_endpoints (hmark) :
    SSet.ι₀ ≫ corePrism H h₀ h₁ hmark = f ∧ SSet.ι₁ ≫ corePrism H h₀ h₁ hmark = g := by
  constructor
  · apply (cancel_mono (core E).ι).1
    rw [Category.assoc, corePrism_ι]
    exact h₀
  · apply (cancel_mono (core E).ι).1
    rw [Category.assoc, corePrism_ι]
    exact h₁

/-- A single equivalence track suffices on a connected source. -/
def corePrism_of_connected_mark [Subsingleton K.π₀] (a : K _⦋0⦌)
    (ha : IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H a))) :
    K ⊗ Δ[1] ⟶ (core E : SSet.{u}) :=
  corePrism H h₀ h₁ fun _ => ⟨a, Subsingleton.elim _ _, ha⟩

theorem corePrism_of_connected_mark_spec [Subsingleton K.π₀] (a : K _⦋0⦌)
    (ha : IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H a))) :
    let P := corePrism_of_connected_mark H h₀ h₁ a ha
    P ≫ (core E).ι = H ∧ SSet.ι₀ ≫ P = f ∧ SSet.ι₁ ≫ P = g :=
  ⟨rfl, corePrism_endpoints H h₀ h₁ _⟩

include h₀ h₁ in
/-- An ambient prism with an equivalence at the marked vertex gives a
simplicial homotopy in the core of the target. -/
theorem simpHomotopic_of_connected_corePrism [Subsingleton K.π₀] (a : K _⦋0⦌)
    (ha : IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H a))) :
    StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic f g := by
  obtain ⟨-, hP₀, hP₁⟩ := corePrism_of_connected_mark_spec H h₀ h₁ a ha
  exact StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic.of_homotopy
    { h := corePrism_of_connected_mark H h₀ h₁ a ha
      h₀ := hP₀
      h₁ := hP₁
      rel := bot_tensor_ext _ _ }

end StableAdams.EvenPicardSpectrum.MayRectification
