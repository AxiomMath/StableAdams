module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Core.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.Basic
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.TerminalContraction
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cores: components, products and the walking isomorphism

For a quasicategory `X`:

* the edge components of `X^≃` are the isomorphism classes of `h₂X` (`core_π₀_iff`);
* products of quasicategories are quasicategories (`quasicategory_tensor`), and an edge of a product
  is an equivalence iff both of its projections are (`isEquivEdge_prod_iff`);
* the inclusion `Δ[1] ↪ J` is a Kan–Quillen trivial cofibration (both are nerves of categories with
  a terminal object, hence contractible), and every equivalence edge extends to `J → X` with the
  same edge on `Δ[1]` (`extend_to_J`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe v u

namespace Core

open SSet FunComplex QCat

/-! ### Degenerate edges of simplices -/

/-- An edge of `Δ[N]` with equal endpoints is degenerate. -/
lemma degen_edge {N : ℕ} (e : (Δ[N] : SSet.{u}) _⦋1⦌)
    (h : (stdSimplex.objEquiv e).toOrderHom 0 = (stdSimplex.objEquiv e).toOrderHom 1) :
    e = (Δ[N] : SSet.{u}).σ 0 (stdSimplex.const N ((stdSimplex.objEquiv e).toOrderHom 0) (op ⦋0⦌)) := by
  apply stdSimplex.objEquiv.injective
  ext k : 3
  fin_cases k
  · rfl
  · exact h.symm

/-- Only the non-degenerate edges of a simplex need to be checked. -/
lemma liftCore' {X : SSet.{u}} [X.Quasicategory] {N : ℕ} (σ : (Δ[N] : SSet.{u}) ⟶ X)
    (h : ∀ e : (Δ[N] : SSet.{u}) _⦋1⦌, (stdSimplex.objEquiv e).toOrderHom 0 < (stdSimplex.objEquiv e).toOrderHom 1 →
      IsEquivEdge (SSet.Edge.mk' (σ.app _ e))) :
    ∀ e : (Δ[N] : SSet.{u}) _⦋1⦌, IsEquivEdge (SSet.Edge.mk' (σ.app _ e)) := by
  intro e
  rcases lt_or_eq_of_le ((stdSimplex.objEquiv e).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) with hlt | heq
  · exact h e hlt
  · rw [degen_edge e heq]
    change IsEquivEdge (SSet.Edge.mk' (σ.app _ ((Δ[N] : SSet.{u}).map (SimplexCategory.σ 0).op _)))
    rw [NatTrans.naturality_apply]
    exact isEquivEdge_degen _

/-! ### Components -/

variable {X : SSet.{u}} [X.Quasicategory]

/-- An equivalence edge as a `1`-simplex of the core. -/
lemma edge_mem_core {x y : X _⦋0⦌} (f : X.Edge x y) (hf : IsEquivEdge f) : f.edge ∈ (core X).obj (op ⦋1⦌) := by
  have h := liftCore' (yonedaEquiv.symm f.edge) (fun e he => by
    have hid : stdSimplex.objEquiv e = 𝟙 _ := by
      have hlt := Fin.lt_def.1 he
      have b1 := ((stdSimplex.objEquiv e).toOrderHom 1).isLt
      ext k : 3
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · exact Fin.ext (by change _ = 0; simp only [SimplexCategory.len_mk] at b1; omega)
      · exact Fin.ext (by change _ = 1; simp only [SimplexCategory.len_mk] at b1; omega)
    rw [← stdSimplex.objEquiv.symm_apply_apply e, hid, yonedaEquiv_symm_app_objEquiv_symm, op_id,
      Functor.map_id_apply]
    exact (isEquivEdge_mk'_iff f).1 hf)
  have := mem_core_of_edges (yonedaEquiv.symm f.edge) h (op ⦋1⦌) (yonedaEquiv (𝟙 _))
  rwa [yonedaEquiv_symm_app_id] at this

/-- A vertex as a vertex of the core. -/
def cv (x : X _⦋0⦌) : (core X : SSet.{u}) _⦋0⦌ := ⟨x, vertex_mem_core x⟩

/-- **The edge components of the core are the isomorphism classes of `h₂X`.** -/
theorem core_π₀_iff (x y : X _⦋0⦌) :
    SSet.π₀.mk (cv x) = SSet.π₀.mk (cv y) ↔
      Nonempty ((Truncated.HomotopyCategory₂.mk x : h2 X) ≅ Truncated.HomotopyCategory₂.mk y) := by
  have aux : ∀ a b : (core X : SSet.{u}) _⦋0⦌, Relation.EqvGen SSet.π₀Rel a b →
      Nonempty ((Truncated.HomotopyCategory₂.mk a.1 : h2 X) ≅ Truncated.HomotopyCategory₂.mk b.1) := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨e⟩ := h
      have he : IsEquivEdge (e.map (core X).ι) :=
        (isEquivEdge_mk'_iff _).2 (isEquivEdge_of_core e.edge)
      exact ⟨@asIso _ _ _ _ (cls (e.map (core X).ι)) he⟩
    | refl => exact ⟨Iso.refl _⟩
    | symm _ _ _ ih => exact ⟨ih.some.symm⟩
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.some.trans ih'.some⟩
  constructor
  · intro h
    rw [SSet.π₀.mk_eq_mk_iff] at h
    exact aux _ _ h
  · rintro ⟨φ⟩
    obtain ⟨f, hf⟩ := cls_surjective φ.hom
    have he : IsEquivEdge f := by
      change IsIso (cls f); rw [hf]; infer_instance
    rw [SSet.π₀.mk_eq_mk_iff]
    refine Relation.EqvGen.rel _ _ ⟨SSet.Edge.mk ⟨f.edge, edge_mem_core f he⟩ ?_ ?_⟩
    · exact Subtype.ext f.src_eq
    · exact Subtype.ext f.tgt_eq

/-! ### Products -/

/-- **Products of quasicategories are quasicategories.** -/
instance quasicategory_tensor (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] :
    (X ⊗ Y : SSet.{u}).Quasicategory where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨a, ha⟩ := Quasicategory.hornFilling' (σ₀ ≫ fst X Y) h0 hn
    obtain ⟨b, hb⟩ := Quasicategory.hornFilling' (σ₀ ≫ snd X Y) h0 hn
    refine ⟨lift a b, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [ha, Category.assoc, lift_fst]
    · rw [hb, Category.assoc, lift_snd]

variable {Y : SSet.{u}} [Y.Quasicategory]

/-- **An edge of a product is an equivalence iff both projections are.** -/
lemma isEquivEdge_prod_iff (s : (X ⊗ Y : SSet.{u}) _⦋1⦌) :
    IsEquivEdge (SSet.Edge.mk' s) ↔
      IsEquivEdge (SSet.Edge.mk' ((fst X Y).app _ s)) ∧ IsEquivEdge (SSet.Edge.mk' ((snd X Y).app _ s)) := by
  constructor
  · intro h
    exact ⟨(isEquivEdge_congr ((SSet.Edge.mk' s).map (fst X Y)) _ rfl).1 (isEquivEdge_map _ h),
      (isEquivEdge_congr ((SSet.Edge.mk' s).map (snd X Y)) _ rfl).1 (isEquivEdge_map _ h)⟩
  · rintro ⟨h₁, h₂⟩
    have e₁ : IsEquivEdge (SSet.Edge.mk' (yonedaEquiv (yonedaEquiv.symm s ≫ fst X Y))) := by
      rwa [yonedaEquiv_comp, Equiv.apply_symm_apply]
    have e₂ : IsEquivEdge (SSet.Edge.mk' (yonedaEquiv (yonedaEquiv.symm s ≫ snd X Y))) := by
      rwa [yonedaEquiv_comp, Equiv.apply_symm_apply]
    obtain ⟨g, α, β, a₁, a₂, a₃, a₄, a₅, a₆⟩ := MarkedRect.inverse_data _ e₁
    obtain ⟨g', α', β', b₁, b₂, b₃, b₄, b₅, b₆⟩ := MarkedRect.inverse_data _ e₂
    have := isEquivEdge_of_inverse (yonedaEquiv.symm s) (lift g g') (lift α α') (lift β β')
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [a₁, b₁])
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [a₂, b₂])
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [a₃, b₃])
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [a₄, b₄])
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [a₅, b₅])
      (by apply CartesianMonoidalCategory.hom_ext <;> simp [a₆, b₆])
    exact MarkedRect.isEquivEdge_of_eq (Equiv.apply_symm_apply _ _) this

/-! ### The walking isomorphism -/

/-- The inclusion `Δ[1] ↪ J`: a monotone `[q] → [1]` goes to the chain with the same objects. -/
noncomputable def ΔJ : (Δ[1] : SSet.{u}) ⟶ J.{u} where
  app U := ↾fun x => Codiscrete.functor (C := Fin (U.unop.len + 1))
    (fun k => ULift.up ((stdSimplex.objEquiv x).toOrderHom k))
  naturality U V θ := by
    ext x
    rfl

instance mono_ΔJ : Mono ΔJ.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro a b h
  apply stdSimplex.objEquiv.injective
  ext k : 3
  have := congrArg (fun x : ComposableArrows 𝒥.{u} U.unop.len => (x.obj k).as.down) h
  exact this

/-- `T` is terminal in a codiscrete category. -/
def codiscreteTerminal {A : Type u} (a : A) : IsTerminal (Codiscrete.mk a : Codiscrete A) :=
  IsTerminal.ofUnique _

/-- The top of `ULift [1]` is terminal. -/
def ulTerminal : IsTerminal (ULift.up (1 : Fin 2) : ULift.{u} (Fin 2)) :=
  @IsTerminal.ofUnique _ _ _ fun _ => ⟨⟨homOfLE (by change _ ≤ (1 : Fin 2); exact Fin.le_last _)⟩,
    fun _ => Subsingleton.elim _ _⟩

open SimpWeak StableAdams.GammaSpaceHomotopyTheory in
/-- **The nerve of a category with a terminal object is weakly contractible.** -/
theorem nerve_terminal_weak {D : Type u} [Category.{v} D] {T : D} (hT : IsTerminal T) :
    SSetW.IsWeakEquivalence (RelNerve.toPt (nerve D)) := by
  let vv : (Δ[0] : SSet.{max u v}) ⟶ nerve D := yonedaEquiv.symm (NerveContr.vT (T := T))
  have hc := NerveContr.isContraction hT
  let H : SSet.Homotopy (𝟙 (nerve D)) (RelNerve.toPt _ ≫ vv) :=
    { h := NerveContr.contr hT
      h₀ := by ext U x; exact hc.zero x _ (fun k => rfl)
      h₁ := by ext U x; exact (hc.one x _ (fun k => rfl)).trans rfl
      rel := bot_tensor_ext _ _ }
  exact (simplicial_homotopy_equivalence_weak (RelNerve.toPt (nerve D)) vv
    (Relation.EqvGen.symm _ _ (SimpHomotopic.of_homotopy H))
    (by rw [show vv ≫ RelNerve.toPt (nerve D) = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
        exact Relation.EqvGen.refl _)).1

open StableAdams.GammaSpaceHomotopyTheory in
/-- **`Δ[1] ↪ J` is a weak equivalence.** -/
theorem ΔJ_weak : SSetW.IsWeakEquivalence ΔJ.{u} := by
  have hJ := nerve_terminal_weak (codiscreteTerminal (ULift.up (1 : Fin 2) : ULift.{u} (Fin 2)))
  have hΔ : SSetW.IsWeakEquivalence (RelNerve.toPt (Δ[1] : SSet.{u})) := by
    have := nerve_terminal_weak ulTerminal.{u}
    rw [show RelNerve.toPt (Δ[1] : SSet.{u}) = (stdSimplex.isoNerve.{u} 1).hom ≫ RelNerve.toPt _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp this
  rw [show RelNerve.toPt (Δ[1] : SSet.{u}) = ΔJ ≫ RelNerve.toPt J.{u} from stdSimplex.isTerminalObj₀.hom_ext _ _] at hΔ
  exact SSetW.IsWeakEquivalence.of_comp_left hJ hΔ

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- **Every equivalence edge extends along `Δ[1] ↪ J`** (with the same edge on `Δ[1]`). -/
theorem extend_to_J (e : (Δ[1] : SSet.{u}) ⟶ X) (he : IsEquivEdge (SSet.Edge.mk' (yonedaEquiv e))) :
    ∃ E : J.{u} ⟶ X, ΔJ ≫ E = e := by
  have hm : yonedaEquiv e ∈ (core X).obj (op ⦋1⦌) := edge_mem_core (SSet.Edge.mk' (yonedaEquiv e)) he
  have key : ∀ (U : SimplexCategoryᵒᵖ) (x : (Δ[1] : SSet.{u}).obj U), e.app U x ∈ (core X).obj U := by
    intro U x
    have h := (core X).map (stdSimplex.objEquiv x).op hm
    have hx : e.app U x = X.map (stdSimplex.objEquiv x).op (yonedaEquiv e) := by
      conv_lhs => rw [← yonedaEquiv.symm_apply_apply e, ← stdSimplex.objEquiv.symm_apply_apply x]
      exact yonedaEquiv_symm_app_objEquiv_symm _ _
    rw [hx]
    exact h
  let ec : (Δ[1] : SSet.{u}) ⟶ (core X : SSet.{u}) := Subcomplex.lift e (by rintro U _ ⟨x, rfl⟩; exact key U x)
  have hec : ec ≫ (core X).ι = e := rfl
  have : KanComplex (core X : SSet.{u}) := core_kanComplex
  have : Cofibration ΔJ.{u} := by rw [SSet.modelCategoryQuillen.cofibration_iff]; infer_instance
  have : WeakEquivalence ΔJ.{u} := by rw [StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff]; exact ΔJ_weak
  have : Fibration (terminal.from (core X : SSet.{u})) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    have h := (inferInstance : KanComplex (core X : SSet.{u}))
    rwa [KanComplex, isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff] at h
  have sq : CommSq ec ΔJ (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine ⟨sq.lift ≫ (core X).ι, ?_⟩
  rw [← Category.assoc, sq.fac_left, hec]

end Core

end StableAdams.SectionedFibrationClassification
