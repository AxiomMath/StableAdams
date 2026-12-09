module

public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ordinary derived-fibre criterion

A strict square of spaces is a map of vertical arrows `(p : X → B) ⟶ (q : X' → B')`, given by
`a : X → X'` and `f : B → B'` with `q ∘ a = f ∘ p`. Its ordinary homotopy pullback uses the
compact-open mapping-path replacement `M_q → B'` (`StableAdams.ArithmeticFractureSquare.PathModels.mappingPath`, endpoint
`StableAdams.ArithmeticFractureSquare.Serre.endpointMap`):
`B ×ʰ_{B'} X' = {(b, (x', γ)) | γ 0 = q x', f b = γ 1}` (`hPb`), with the comparison
`x ↦ (p x, (a x, const_{q (a x)}))` (`ordComparison`). The derived fibre of `p` over `b` is the
endpoint fibre `{(x, γ) ∈ M_p | γ 1 = b}` (`hofib`), and the induced map of derived fibres is
`(x, γ) ↦ (a x, f ∘ γ)` (`ordDerivedFibreMap`).

* `isOrdHomotopyCartesian_iff`: the comparison is a weak homotopy equivalence
  (`IsOrdHomotopyCartesian`) iff for **every** point `b` of the source base the derived-fibre map
  over `b` is one. Weak homotopy equivalences include the bijection on path components, and empty
  fibres are not excluded.
* `isWeakHomotopyEquivalence_fibre_to_hofib`: for a Serre fibration, the inclusion of the strict
  fibre into the derived fibre by constant paths is a weak homotopy equivalence.

Proof: `M_p → B ×_{B'} M_q`, `(x, γ) ↦ (γ 1, (a x, f ∘ γ))` (`ordTotalMap`) is a
map over `B` of Serre fibrations whose fibre over `b` is the derived-fibre map; the
same-base comparison `StableAdams.ArithmeticFractureSquare.Serre.isCubicalWeakEquivalence_of_fiberMap` /
`isCubicalWeakEquivalence_fiberMap` and two-out-of-three with the constant-path inclusion
`X → M_p` conclude. No connectivity hypothesis is used.
-/

open scoped unitInterval Topology Topology.Homotopy
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

namespace StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison

section MappingPath

variable {X : Type u₁} {B : Type u₂} [TopologicalSpace X] [TopologicalSpace B]

/-- The constant-path inclusion `X → M_p` is a weak homotopy equivalence (it is a homotopy
equivalence with inverse the projection). -/
theorem isWeakHomotopyEquivalence_mappingPathConst (p : C(X, B)) :
    IsWeakHomotopyEquivalence (mappingPathConst p) := by
  let c := mappingPathConst p
  let r := mappingPathPr p
  have h1 : r.comp c = ContinuousMap.id X := by ext; rfl
  let Γ : C((I × mappingPath p) × I, B) :=
    ⟨fun z => z.1.2.1.2 (projI ((z.1.1 : ℝ) * z.2)), by fun_prop⟩
  let K := mappingPathMk p (r.comp ⟨Prod.snd, continuous_snd⟩) Γ fun z => by
    show z.2.1.2 (projI ((z.1 : ℝ) * ((0 : I) : ℝ))) = _
    rw [Set.Icc.coe_zero, mul_zero, projI_zero_eq]; exact z.2.2
  have H : (c.comp r).Homotopy (ContinuousMap.id _) :=
    { toContinuousMap := K
      map_zero_left := fun z => mappingPath_ext rfl fun s => by
        show z.1.2 (projI (((0 : I) : ℝ) * s)) = p z.1.1
        rw [Set.Icc.coe_zero, zero_mul, projI_zero_eq]; exact z.2
      map_one_left := fun z => mappingPath_ext rfl fun s => by
        show z.1.2 (projI (((1 : I) : ℝ) * s)) = z.1.2 s
        rw [Set.Icc.coe_one, one_mul, projI_eq rfl] }
  refine IsWeakHomotopyEquivalence.of_comp_of_comp (g := r) ?_ ?_
  · rw [h1]; exact IsWeakHomotopyEquivalence.id
  · exact IsWeakHomotopyEquivalence.of_homotopic ⟨H.symm⟩ IsWeakHomotopyEquivalence.id

end MappingPath

variable {X : Type u₁} {X' : Type u₂} {B : Type u₃} {B' : Type u₄} [TopologicalSpace X]
  [TopologicalSpace X'] [TopologicalSpace B] [TopologicalSpace B']

section Pullback

variable {E : Type u₅} {E₂ : Type u₆} [TopologicalSpace E] [TopologicalSpace E₂]

/-- The strict topological pullback `B ×_{B'} E = {(b, e) | f b = π e}`. -/
def pb (f : C(B, B')) (π : C(E, B')) : Set (B × E) := {z | f z.1 = π z.2}

/-- Its projection to `B`. -/
def pbFst (f : C(B, B')) (π : C(E, B')) : C(pb f π, B) := ⟨fun z => z.1.1, by fun_prop⟩

/-- Its projection to `E`. -/
def pbSnd (f : C(B, B')) (π : C(E, B')) : C(pb f π, E) := ⟨fun z => z.1.2, by fun_prop⟩

/-- The pullback of a Serre fibration is a Serre fibration. -/
theorem isSerreFibration_pbFst (f : C(B, B')) {π : C(E, B')} (hπ : IsSerreFibration π) :
    IsSerreFibration (pbFst f π) := by
  intro m g H hH
  obtain ⟨L, hL0, hL⟩ := hπ m ((pbSnd f π).comp g) (f.comp H)
    fun x => by
      show f (H (x, 0)) = π (g x).1.2
      rw [hH x]; exact (g x).2
  have hm : ∀ z, (H z, L z) ∈ pb f π := fun z =>
    (congrArg (fun φ : C(Cube m × I, B') => φ z) hL).symm
  refine ⟨⟨fun z => ⟨(H z, L z), hm z⟩, (H.continuous.prodMk L.continuous).subtype_mk _⟩,
    fun x => Subtype.ext (Prod.ext (hH x) (hL0 x)), by ext; rfl⟩

/-- The fibre of `B ×_{B'} E → B` over `b` is the fibre of `π` over `f b`. -/
def pbFibreHomeo (f : C(B, B')) (π : C(E, B')) (b : B) :
    fiber (pbFst f π) b ≃ₜ fiber π (f b) where
  toFun z := ⟨z.1.1.2, by
    show π z.1.1.2 = f b
    rw [← z.1.2]; exact congrArg f z.2⟩
  invFun y := ⟨⟨(b, y.1), y.2.symm⟩, rfl⟩
  left_inv z := by
    obtain ⟨⟨⟨b', y⟩, hy⟩, hb⟩ := z
    change b' = b at hb
    subst hb
    rfl
  right_inv y := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The base change `f^* e : B ×_{B'} E → B ×_{B'} E₂` of a map `e` over `B'`. -/
def pbMap (f : C(B, B')) {π : C(E, B')} {π₂ : C(E₂, B')} (e : C(E, E₂)) (he : π₂.comp e = π) :
    C(pb f π, pb f π₂) :=
  ⟨fun z => ⟨(z.1.1, e z.1.2), z.2.trans (congrArg (fun φ : C(E, B') => φ z.1.2) he).symm⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    exact e.continuous.comp (by fun_prop)⟩

/-- **Base change of a weak equivalence between Serre fibrations is a weak equivalence**: the
fibres of `f^* e` over `b` are those of `e` over `f b`. -/
theorem isWeakHomotopyEquivalence_pbMap (f : C(B, B')) {π : C(E, B')} {π₂ : C(E₂, B')}
    (hπ : IsSerreFibration π) (hπ₂ : IsSerreFibration π₂) (e : C(E, E₂)) (he : π₂.comp e = π)
    (hw : IsWeakHomotopyEquivalence e) : IsWeakHomotopyEquivalence (pbMap f e he) := by
  rw [isWeakHomotopyEquivalence_iff_isCubical] at hw ⊢
  refine isCubicalWeakEquivalence_of_fiberMap (isSerreFibration_pbFst f hπ)
    (isSerreFibration_pbFst f hπ₂) _ rfl fun b => ?_
  have h1 := isCubicalWeakEquivalence_fiberMap hπ hπ₂ e he hw (f b)
  rw [← isWeakHomotopyEquivalence_iff_isCubical] at h1 ⊢
  have hc : (fiberMap e he (f b)).comp (pbFibreHomeo f π b : C(_, _)) =
      (pbFibreHomeo f π₂ b : C(_, _)).comp
        (fiberMap (p := pbFst f π) (p' := pbFst f π₂) (pbMap f e he) rfl b) := by
    ext z; rfl
  have h2 := h1.comp (IsWeakHomotopyEquivalence.of_homeomorph (pbFibreHomeo f π b))
  rw [hc, IsWeakHomotopyEquivalence.comp_iff_left
    (IsWeakHomotopyEquivalence.of_homeomorph _)] at h2
  exact h2

end Pullback

/-- The ordinary homotopy pullback `B ×ʰ_{B'} X' = B ×_{B'} M_q`. -/
abbrev hPb (f : C(B, B')) (q : C(X', B')) : Set (B × mappingPath q) := pb f (endpointMap q)

/-- Its projection to `B`. -/
abbrev hPbFst (f : C(B, B')) (q : C(X', B')) : C(hPb f q, B) := pbFst f (endpointMap q)

/-- The projection of the homotopy pullback to `B` is a Serre fibration (a pullback of the
endpoint fibration). -/
theorem isSerreFibration_hPbFst (f : C(B, B')) (q : C(X', B')) :
    IsSerreFibration (hPbFst f q) :=
  isSerreFibration_pbFst f (isSerreFibration_endpointMap q)

variable (p : C(X, B)) (q : C(X', B')) (a : C(X, X')) (f : C(B, B'))

/-- The comparison `X → B ×ʰ_{B'} X'`, `x ↦ (p x, (a x, const_{q (a x)}))`. -/
def ordComparison (w : q.comp a = f.comp p) : C(X, hPb f q) :=
  ⟨fun x => ⟨(p x, mappingPathConst q (a x)),
    (congrArg (fun φ : C(X, B') => φ x) w).symm⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk p.continuous ?_) _
      exact (mappingPathConst q).continuous.comp a.continuous⟩

/-- An ordinary strict square is **homotopy cartesian** when its comparison is a weak homotopy
equivalence. -/
def IsOrdHomotopyCartesian (w : q.comp a = f.comp p) : Prop :=
  IsWeakHomotopyEquivalence (ordComparison p q a f w)

/-- The derived (homotopy) fibre of `p` over `b`: the endpoint fibre of `M_p`. -/
abbrev hofib (b : B) : Set (mappingPath p) := fiber (endpointMap p) b

/-- The induced map of derived fibres `hofib_b p → hofib_{f b} q`, `(x, γ) ↦ (a x, f ∘ γ)`. -/
def ordDerivedFibreMap (w : q.comp a = f.comp p) (b : B) : C(hofib p b, hofib q (f b)) :=
  ⟨fun z => ⟨⟨(a z.1.1.1, f.comp z.1.1.2), by
      show f (z.1.1.2 0) = q (a z.1.1.1)
      rw [z.1.2]; exact (congrArg (fun φ : C(X, B') => φ z.1.1.1) w).symm⟩,
    by show f (z.1.1.2 1) = f b; rw [show z.1.1.2 1 = b from z.2]⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact a.continuous.comp (by fun_prop)
      · exact (ContinuousMap.continuous_postcomp f).comp (by fun_prop)⟩

@[simp]
lemma ordDerivedFibreMap_apply (w : q.comp a = f.comp p) (b : B) (z : hofib p b) :
    (ordDerivedFibreMap p q a f w b z).1.1 = (a z.1.1.1, f.comp z.1.1.2) := rfl

/-- The total map `M_p → B ×_{B'} M_q`, `(x, γ) ↦ (γ 1, (a x, f ∘ γ))`, over `B`. -/
def ordTotalMap (w : q.comp a = f.comp p) : C(mappingPath p, hPb f q) :=
  ⟨fun z => ⟨(z.1.2 1, ⟨(a z.1.1, f.comp z.1.2), by
      show f (z.1.2 0) = q (a z.1.1)
      rw [z.2]; exact (congrArg (fun φ : C(X, B') => φ z.1.1) w).symm⟩), rfl⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact (continuous_eval_const 1).comp (by fun_prop)
      · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact a.continuous.comp (by fun_prop)
        · exact (ContinuousMap.continuous_postcomp f).comp (by fun_prop)⟩

lemma hPbFst_comp_ordTotalMap (w : q.comp a = f.comp p) :
    (hPbFst f q).comp (ordTotalMap p q a f w) = endpointMap p := rfl

lemma ordTotalMap_comp_const (w : q.comp a = f.comp p) :
    (ordTotalMap p q a f w).comp (mappingPathConst p) = ordComparison p q a f w := by
  ext x
  · rfl
  · refine congrArg Prod.fst (congrArg Subtype.val (?_ : _ = (ordComparison p q a f w x).1.2))
    exact mappingPath_ext rfl fun s =>
      (congrArg (fun φ : C(X, B') => φ x) w).symm
  · show f (p x) = q (a x)
    exact (congrArg (fun φ : C(X, B') => φ x) w).symm

/-- The fibre of `B ×_{B'} M_q → B` over `b` is the derived fibre of `q` over `f b`. -/
abbrev hPbFibreHomeo (b : B) : fiber (hPbFst f q) b ≃ₜ hofib q (f b) :=
  pbFibreHomeo f (endpointMap q) b

lemma hPbFibreHomeo_comp_fiberMap (w : q.comp a = f.comp p) (b : B) :
    (hPbFibreHomeo q f b : C(fiber (hPbFst f q) b, hofib q (f b))).comp
        (fiberMap (ordTotalMap p q a f w) (hPbFst_comp_ordTotalMap p q a f w) b) =
      ordDerivedFibreMap p q a f w b := by
  ext z
  · rfl
  · rfl

/-- **Ordinary derived-fibre criterion**. A strict square of spaces is homotopy
cartesian iff for every point `b` of the source base the induced map of derived fibres
`hofib_b p → hofib_{f b} q` is a weak homotopy equivalence (bijective on path components and on
all higher homotopy groups at all basepoints; empty fibres included). -/
theorem isOrdHomotopyCartesian_iff (w : q.comp a = f.comp p) :
    IsOrdHomotopyCartesian p q a f w ↔
      ∀ b : B, IsWeakHomotopyEquivalence (ordDerivedFibreMap p q a f w b) := by
  rw [IsOrdHomotopyCartesian, ← ordTotalMap_comp_const,
    IsWeakHomotopyEquivalence.comp_iff_right (isWeakHomotopyEquivalence_mappingPathConst p)]
  have key : ∀ b, IsWeakHomotopyEquivalence
      (fiberMap (ordTotalMap p q a f w) (hPbFst_comp_ordTotalMap p q a f w) b) ↔
        IsWeakHomotopyEquivalence (ordDerivedFibreMap p q a f w b) := fun b => by
    rw [← hPbFibreHomeo_comp_fiberMap,
      IsWeakHomotopyEquivalence.comp_iff_left (IsWeakHomotopyEquivalence.of_homeomorph _)]
  simp only [← key, isWeakHomotopyEquivalence_iff_isCubical]
  exact ⟨fun h b => isCubicalWeakEquivalence_fiberMap (isSerreFibration_endpointMap p)
      (isSerreFibration_hPbFst f q) _ _ h b,
    fun h => isCubicalWeakEquivalence_of_fiberMap (isSerreFibration_endpointMap p)
      (isSerreFibration_hPbFst f q) _ _ h⟩

/-- **Model independence of derived fibres**: for a Serre fibration `π`, the inclusion of the
strict fibre into the endpoint (compact-open) derived fibre, by constant paths, is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_fibre_to_hofib {E : Type u₅} [TopologicalSpace E]
    {π : C(E, B)} (hπ : IsSerreFibration π) (b : B) :
    IsWeakHomotopyEquivalence (fiberMap (mappingPathConst π) (rfl : (endpointMap π).comp _ = π) b) := by
  rw [isWeakHomotopyEquivalence_iff_isCubical]
  exact isCubicalWeakEquivalence_fiberMap hπ (isSerreFibration_endpointMap π) _ _
    ((isWeakHomotopyEquivalence_iff_isCubical _).1 (isWeakHomotopyEquivalence_mappingPathConst π)) b

end StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
