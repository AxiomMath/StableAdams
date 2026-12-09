module

public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.LastHorn
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory

@[expose] public section

/-!
# The opposite involution on horns, quasicategories and equivalence edges

The pinned opposite involution sends `Λ^i[n]` to `Λ^{n-i}[n]` and `∂Δ[n]` to `∂Δ[n]` under the
representable reversal; it preserves quasicategories, inner fibrations and boundary lifting; it
reverses edges (`T(f, g, h)` becomes `T(g^op, f^op, h^op)`), hence identifies `h₂(Yᵒᵖ)` with
`(h₂Y)ᵒᵖ` and preserves equivalence edges.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace QCat

universe u

open SSet Truncated

/-! ### Horns, boundaries and lifting -/

/-- The reversed boundary, as a map into `Δ[n]`. -/
noncomputable def boundaryOpLift (n : ℕ) :
    ((∂Δ[n] : SSet.{u}) : SSet.{u}).op ⟶ (∂Δ[n] : SSet.{u}) :=
  Subcomplex.lift (opFunctor.map ∂Δ[n].ι ≫ (stdSimplex.opIso ⦋n⦌).hom) (by
    rintro U _ ⟨x, rfl⟩
    have key : (opFunctor.map ∂Δ[n].ι ≫ (stdSimplex.opIso ⦋n⦌).hom).app U x ∈
        (∂Δ[n].op.preimage (stdSimplex.opIso.{u} ⦋n⦌).inv).obj U := by
      change ((stdSimplex.opIso ⦋n⦌).inv.app U ((stdSimplex.opIso ⦋n⦌).hom.app U
        ((opFunctor.map ∂Δ[n].ι).app U x))) ∈ ∂Δ[n].op.obj U
      rw [← NatTrans.comp_app_apply, Iso.hom_inv_id, NatTrans.id_app, types_id_apply]
      exact x.2
    rwa [op_boundary] at key)

instance (n : ℕ) : IsIso (boundaryOpLift.{u} n) := by
  have : ∀ U, IsIso ((boundaryOpLift.{u} n).app U) := fun U => by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun z => ?_⟩
    · have h' := congrArg (fun w => ((stdSimplex.opIso ⦋n⦌).inv.app U w.1)) h
      simp only at h'
      change (stdSimplex.opIso ⦋n⦌).inv.app U ((stdSimplex.opIso ⦋n⦌).hom.app U _) =
        (stdSimplex.opIso ⦋n⦌).inv.app U ((stdSimplex.opIso ⦋n⦌).hom.app U _) at h'
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, Iso.hom_inv_id] at h'
      exact Subtype.ext h'
    · have hz : (stdSimplex.opIso ⦋n⦌).inv.app U z.1 ∈ ∂Δ[n].op.obj U := by
        have hz' : z.1 ∈ (∂Δ[n].op.preimage (stdSimplex.opIso.{u} ⦋n⦌).inv).obj U := by
          rw [op_boundary]; exact z.2
        exact hz'
      refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
      change (stdSimplex.opIso ⦋n⦌).hom.app U ((stdSimplex.opIso ⦋n⦌).inv.app U z.1) = z.1
      rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app, types_id_apply]
  exact NatIso.isIso_of_isIso_app _

/-- Reversal sends `∂Δ[n] ↪ Δ[n]` to itself. -/
noncomputable def boundaryOpArrowIso (n : ℕ) :
    Arrow.mk (opFunctor.map ∂Δ[n].ι) ≅ Arrow.mk (boundary.{u} n).ι :=
  Arrow.isoMk (asIso (boundaryOpLift.{u} n)) (stdSimplex.opIso ⦋n⦌) rfl

/-- **Boundary lifting under reversal.** -/
lemma hasLiftingProperty_boundary_op_iff {X Y : SSet.{u}} (p : X ⟶ Y) (n : ℕ) :
    HasLiftingProperty ∂Δ[n].ι (opFunctor.map p) ↔ HasLiftingProperty ∂Δ[n].ι p :=
  (opEquivalence.toAdjunction.hasLiftingProperty_iff ∂Δ[n].ι p).symm.trans
    (HasLiftingProperty.iff_of_arrow_iso_left (boundaryOpArrowIso n) p)

/-! ### Edges and triangles reverse -/

variable {Y : SSet.{u}}

/-- The reversal of an edge `e : a → b` of `Y`, an edge `b → a` of `Yᵒᵖ`. -/
def erev {a b : Y _⦋0⦌} (e : Y.Edge a b) : (Y.op).Edge (opObjEquiv.symm b) (opObjEquiv.symm a) :=
  SSet.Edge.mk (opObjEquiv.symm e.edge) (by rw [op_δ]; exact congrArg _ e.tgt_eq)
    (by rw [op_δ]; exact congrArg _ e.src_eq)

/-- The reversal of an edge `e : a → b` of `Yᵒᵖ`, an edge `b → a` of `Y`. -/
def erev' {a b : Y.op _⦋0⦌} (e : (Y.op).Edge a b) : Y.Edge (opObjEquiv b) (opObjEquiv a) :=
  SSet.Edge.mk (opObjEquiv e.edge)
    (by rw [δ_opObjEquiv]; exact congrArg _ e.tgt_eq)
    (by rw [δ_opObjEquiv]; exact congrArg _ e.src_eq)

lemma erev'_edge {a b : Y.op _⦋0⦌} (e : (Y.op).Edge a b) : (erev' e).edge = opObjEquiv e.edge := rfl

lemma erev'_id (a : Y.op _⦋0⦌) : erev' (SSet.Edge.id a) = SSet.Edge.id (opObjEquiv a) := by
  apply SSet.Edge.ext
  change opObjEquiv ((Y.op).σ 0 a) = Y.σ 0 (opObjEquiv a)
  rw [op_σ]; rfl

/-- **Triangles reverse**: `T(f, g, h)` in `Yᵒᵖ` gives `T(g^op, f^op, h^op)` in `Y`. -/
def triRev {a b c : Y.op _⦋0⦌} {f : (Y.op).Edge a b} {g : (Y.op).Edge b c} {h : (Y.op).Edge a c}
    (t : Tri (Y.op) f g h) : Tri Y (erev' g) (erev' f) (erev' h) :=
  SSet.Edge.CompStruct.mk (opObjEquiv t.simplex)
    (by rw [δ_opObjEquiv]; exact congrArg opObjEquiv t.d₀)
    (by rw [δ_opObjEquiv]; exact congrArg opObjEquiv t.d₂)
    (by rw [δ_opObjEquiv]; exact congrArg opObjEquiv t.d₁)

/-- Triangles of `Y` give triangles of `Yᵒᵖ`. -/
def triRevInv {a b c : Y.op _⦋0⦌} {f : (Y.op).Edge a b} {g : (Y.op).Edge b c} {h : (Y.op).Edge a c}
    (t : Tri Y (erev' g) (erev' f) (erev' h)) : Tri (Y.op) f g h :=
  SSet.Edge.CompStruct.mk (opObjEquiv.symm t.simplex)
    (by rw [op_δ]; exact congrArg opObjEquiv.symm t.d₀)
    (by rw [op_δ]; exact congrArg opObjEquiv.symm t.d₂)
    (by rw [op_δ]; exact congrArg opObjEquiv.symm t.d₁)

/-- **Triangles of `Yᵒᵖ` are reversed triangles of `Y`.** -/
lemma tri_op_iff {a b c : Y.op _⦋0⦌} (f : (Y.op).Edge a b) (g : (Y.op).Edge b c) (h : (Y.op).Edge a c) :
    Nonempty (Tri (Y.op) f g h) ↔ Nonempty (Tri Y (erev' g) (erev' f) (erev' h)) :=
  ⟨fun ⟨t⟩ => ⟨triRev t⟩, fun ⟨t⟩ => ⟨triRevInv t⟩⟩

/-- **`L` becomes `R` under reversal.** -/
lemma L_op_iff {a b : Y.op _⦋0⦌} (f g : (Y.op).Edge a b) : L f g ↔ R (erev' f) (erev' g) := by
  unfold L R
  rw [tri_op_iff, erev'_id]

/-! ### `h₂(Yᵒᵖ) = (h₂Y)ᵒᵖ` -/

variable [Y.Quasicategory]

instance : (Y.op).Quasicategory := quasicategory_op Y

/-- The reversal of an edge of `Y`, then back. -/
lemma erev'_erev {a b : Y _⦋0⦌} (g : Y.Edge a b) : erev' (erev g) = g := SSet.Edge.ext rfl

lemma cls_erev'_eq_iff {a b : Y.op _⦋0⦌} (f f' : (Y.op).Edge a b) :
    cls (erev' f) = cls (erev' f') ↔ cls f = cls f' := by
  rw [cls_eq_iff, cls_eq_iff, L_iff_R, L_op_iff]

/-- The underlying vertex of an object of `h₂X`. -/
abbrev vt {X : SSet.{u}} [X.Quasicategory] (a : h2 X) : X _⦋0⦌ := a.pt

/-- An edge of the truncation as an edge. -/
abbrev ofT {X : SSet.{u}} [X.Quasicategory] {a b : h2 X} (e : Truncated.Edge a.pt b.pt) : X.Edge (vt a) (vt b) :=
  @SSet.Edge.ofTruncated X (vt a) (vt b) e

/-- **The reversal functor** `h₂(Yᵒᵖ) → (h₂Y)ᵒᵖ`. -/
noncomputable def opH : h2 (Y.op) ⥤ (h2 Y)ᵒᵖ where
  obj a := op (HomotopyCategory₂.mk (opObjEquiv (vt a)))
  map {a b} := Quotient.lift (fun e => (cls (erev' (ofT (a := a) (b := b) e))).op) (fun e e' h => by
    have h' : cls (ofT (a := a) (b := b) e) = cls (ofT (a := a) (b := b) e') := Quotient.sound h
    rw [← cls_erev'_eq_iff] at h'
    exact congrArg Quiver.Hom.op h')
  map_id a := by
    change (cls (erev' (SSet.Edge.id (vt a)))).op = 𝟙 _
    rw [erev'_id]; rfl
  map_comp {a b c} f g := by
    induction f using Quotient.inductionOn with
    | h f =>
    induction g using Quotient.inductionOn with
    | h g =>
    change (cls (erev' (ofT (a := a) (b := c) (Truncated.Edge.comp f g)))).op =
      (cls (erev' (ofT (a := a) (b := b) f))).op ≫ (cls (erev' (ofT (a := b) (b := c) g))).op
    rw [← op_comp]
    congr 1
    exact ((tri_iff _ _ _).1 ⟨triRev (@SSet.Edge.CompStruct.ofTruncated (Y.op) (vt a) (vt b) (vt c)
      (ofT (a := a) (b := b) f) (ofT (a := b) (b := c) g) (ofT (a := a) (b := c) (Truncated.Edge.comp f g))
      (Truncated.Edge.compStruct f g))⟩).symm

lemma opH_map_cls {a b : Y.op _⦋0⦌} (f : (Y.op).Edge a b) :
    (opH (Y := Y)).map (cls f) = (cls (erev' f)).op := rfl

instance : (opH (Y := Y)).Faithful where
  map_injective {a b} φ ψ h := by
    obtain ⟨f, rfl⟩ := cls_surjective (x := vt a) (y := vt b) φ
    obtain ⟨g, rfl⟩ := cls_surjective (x := vt a) (y := vt b) ψ
    have h' : (cls (erev' f)).op = (cls (erev' g)).op := h
    exact (cls_erev'_eq_iff f g).1 (Quiver.Hom.op_inj h')

instance : (opH (Y := Y)).Full where
  map_surjective {a b} φ := by
    obtain ⟨g, hg⟩ := cls_surjective (x := opObjEquiv (vt b)) (y := opObjEquiv (vt a)) φ.unop
    refine ⟨cls (erev g), Quiver.Hom.unop_inj ?_⟩
    exact (congrArg cls (erev'_erev g)).trans hg

instance : (opH (Y := Y)).EssSurj where
  mem_essImage A := ⟨HomotopyCategory₂.mk (opObjEquiv.symm (A.unop.pt : Y _⦋0⦌) : (Y.op) _⦋0⦌), ⟨Iso.refl _⟩⟩

instance : (opH (Y := Y)).IsEquivalence where

/-- **Equivalence edges are preserved by reversal.** -/
theorem isEquivEdge_op_iff {a b : Y.op _⦋0⦌} (f : (Y.op).Edge a b) : IsEquivEdge f ↔ IsEquivEdge (erev' f) := by
  unfold IsEquivEdge
  have e := opH_map_cls (Y := Y) f
  constructor
  · intro h
    have h2 : IsIso ((opH (Y := Y)).map (cls f)) := inferInstance
    rw [e] at h2
    exact (isIso_op_iff _).1 h2
  · intro h
    have h2 : IsIso ((opH (Y := Y)).map (cls f)) := by rw [e]; exact (isIso_op_iff _).2 h
    exact isIso_of_fully_faithful (opH (Y := Y)) (cls f)

end QCat

end StableAdams.SectionedFibrationClassification
