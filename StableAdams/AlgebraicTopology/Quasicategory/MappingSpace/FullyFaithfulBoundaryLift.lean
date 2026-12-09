module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightInnerFibration
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.PullbackOverSimplex
import StableAdams.AlgebraicTopology.Quasicategory.Slice.JoinIdentification
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.BoundaryExtensionOfContractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fully faithful inner fibrations lift positive boundaries

Let `p : E → B` be an inner fibration over a quasicategory inducing a Kan–Quillen weak equivalence on
every right mapping space. For a boundary problem `(a : ∂Δ[n] → E, σ : Δ[n] → B)`, `n ≥ 1`, form
`Z = E ×_B Δ[n]` (a quasicategory) and `b = (a, incl)`. The right mapping space of `Z` between the
initial and final vertex is the strict fiber of the trivial fibration `Map^R(p)`, hence weakly
contractible; the endpoint boundary extension (`n ≥ 2`) or a vertex of it (`n = 1`) extends `b`, and the
projection of the extension to `Δ[n]` is the identity, so its first component solves the problem
over the original `σ`. If `p` is also surjective on vertices it is an actual trivial Kan fibration.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace FFB

open SSet OrdJoin SSet.stdSimplex StableAdams.GammaSpaceHomotopyTheory KQ SSet.modelCategoryQuillen

lemma vtx_app_pt {Z : SSet.{u}} (y : Z _⦋0⦌) :
    (vtx y).app (op ⦋0⦌) (⟨stdSimplex.const 0 0 _, by simp⟩ : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌) = y := by
  change (yonedaEquiv.symm _).app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) = _
  rw [yonedaEquiv_symm_app_objEquiv_symm, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by
    ext k : 3; exact Subsingleton.elim (α := Fin 1) _ _, op_id, Functor.map_id_apply]

lemma const_app_zero {X Z : SSet.{u}} (y : Z _⦋0⦌) (t : X _⦋0⦌) : (SSet.const y : X ⟶ Z).app (op ⦋0⦌) t = y := by
  change Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by
    ext k : 3; exact Subsingleton.elim (α := Fin 1) _ _, op_id, Functor.map_id_apply]

variable {E B : SSet.{u}} (p : E ⟶ B) [InnerFibration p] [Quasicategory B]

/-- `Map^R(p)` lifts against monomorphisms when it is weak. -/
lemma mapR_rlp (hW : ∀ x y : E _⦋0⦌, SSetW.IsWeakEquivalence (mapR p x y)) (x y : E _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (mapR p x y) := by
  have hF := ((inner_fibration_right_mapping_lifting p x y).2.2.1).1
  rw [HomotopicalAlgebra.fibration_iff] at hF
  exact rlp_mono_of_trivialFibration _ hF (hW x y)

/-- The pullback over a simplex is a quasicategory. -/
lemma pullback_quasicategory {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ B) : Quasicategory (pullback p σ) := by
  have : innerFibrations (pullback.snd p σ) :=
    MorphismProperty.of_isPullback (P := innerFibrations) (IsPullback.of_hasPullback p σ) (mem_innerFibrations p)
  have : InnerFibration (pullback.snd p σ) := ⟨this⟩
  exact quasicategory_of_innerFibration (pullback.snd p σ)

/-- The projection of an extension of `b = (a, incl)` is the identity of `Δ[n]`. -/
lemma snd_eq_id {n : ℕ} (hn : 1 ≤ n) (σ : (Δ[n] : SSet.{u}) ⟶ B) (β : (Δ[n] : SSet.{u}) ⟶ pullback p σ)
    (hβ : (boundary n).ι ≫ β ≫ pullback.snd p σ = (boundary n).ι) : β ≫ pullback.snd p σ = 𝟙 _ := by
  apply eq_id_of_vertices
  intro x
  have := congrArg (fun F => F.app _ ⟨x, vertex_mem_boundary hn x⟩) hβ
  exact this

/-- **Positive boundary lifting.** -/
theorem boundary_lift (hW : ∀ x y : E _⦋0⦌, SSetW.IsWeakEquivalence (mapR p x y)) (n : ℕ) (hn : 1 ≤ n) :
    HasLiftingProperty (boundary.{u} n).ι p := by
  constructor
  intro a σ sq
  have := pullback_quasicategory p σ
  let b : ((boundary.{u} n : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ pullback p σ :=
    pullback.lift a (boundary n).ι sq.w
  have hbs : b ≫ pullback.snd p σ = (boundary n).ι := pullback.lift_snd _ _ _
  have hbf : b ≫ pullback.fst p σ = a := pullback.lift_fst _ _ _
  suffices h : ∃ β : (Δ[n] : SSet.{u}) ⟶ pullback p σ, (boundary n).ι ≫ β = b by
    obtain ⟨β, hβ⟩ := h
    have hid := snd_eq_id p hn σ β (by rw [← Category.assoc, hβ, hbs])
    refine ⟨⟨⟨β ≫ pullback.fst p σ, by rw [← Category.assoc, hβ, hbf], ?_⟩⟩⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, hid, Category.id_comp]
  have hsnd : ∀ x : ((boundary.{u} n : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌,
      (pullback.snd p σ).app _ (b.app _ x) = x.1 := fun x => congrArg (fun F => F.app _ x) hbs
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · -- dimension one
    obtain rfl : n = 1 := by omega
    let v₀ : ((boundary.{u} 1 : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.const 1 0 _, vertex_mem_boundary le_rfl _⟩
    let v₁ : ((boundary.{u} 1 : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.const 1 1 _, vertex_mem_boundary le_rfl _⟩
    let z₀ := b.app _ v₀
    let z₁ := b.app _ v₁
    have hle : (stdSimplex.objEquiv ((pullback.snd p σ).app _ z₀)).toOrderHom 0 ≤
        (stdSimplex.objEquiv ((pullback.snd p σ).app _ z₁)).toOrderHom 0 := by
      have h0 : (stdSimplex.objEquiv ((pullback.snd p σ).app _ z₀)).toOrderHom 0 = 0 :=
        congrArg (fun t => (stdSimplex.objEquiv t).toOrderHom 0) (hsnd v₀)
      rw [h0]; exact Fin.zero_le _
    have R := rightMapZ_rlp p σ z₀ z₁ hle (mapR_rlp p hW _ _)
    have : HasLiftingProperty ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι) (terminal.from (rightMap z₀ z₁)) :=
      R _ (monomorphisms.infer_property _)
    let sq₀ : CommSq (Subcomplex.isInitialBot.to (rightMap z₀ z₁)) ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
      (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    let v := sq₀.lift.app _ (stdSimplex.const 0 0 (op ⦋0⦌))
    let e : (Δ[1] : SSet.{u}) ⟶ pullback p σ :=
      (Subcomplex.topIso _).inv ≫ Subcomplex.homOfLE (join_top_top (r := 0) (m := 0)).ge ≫ v.1.1
    refine ⟨e, boundary_one_ext _ _ fun x => ?_⟩
    have hx : x = v₀ ∨ x = v₁ := by
      rcases Fin.exists_fin_two.mp ⟨(stdSimplex.objEquiv x.1).toOrderHom 0, rfl⟩ with h | h
      · exact Or.inl (Subtype.ext (vertex_ext h))
      · exact Or.inr (Subtype.ext (vertex_ext h))
    rcases hx with rfl | rfl
    · have hp : (Subcomplex.homOfLE (join_top_top (r := 0) (m := 0)).ge).app _
          ((Subcomplex.topIso _).inv.app _ ((boundary.{u} 1).ι.app _ v₀)) =
          (preIncl (q := 0) (⊤ : (Δ[0] : SSet.{u}).Subcomplex)).app _ (stdSimplex.const 0 0 _) :=
        Subtype.ext (vertex_ext rfl)
      refine (congrArg (v.1.1.app _) hp).trans ?_
      exact (congrArg (fun F => F.app (op ⦋0⦌) (stdSimplex.const 0 0 _)) v.2).trans (const_app_zero _ _)
    · have hp : (Subcomplex.homOfLE (join_top_top (r := 0) (m := 0)).ge).app _
          ((Subcomplex.topIso _).inv.app _ ((boundary.{u} 1).ι.app _ v₁)) =
          (sufIncl (⊤ : (Δ[0] : SSet.{u}).Subcomplex) ⊤).app _ ⟨stdSimplex.const 0 0 _, by simp⟩ :=
        Subtype.ext (vertex_ext rfl)
      refine (congrArg (v.1.1.app _) hp).trans ?_
      exact (congrArg (fun F => F.app (op ⦋0⦌) (⟨stdSimplex.const 0 0 _, by simp⟩ :
        ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌)) v.1.2).trans (vtx_app_pt _)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 0 := ⟨n - 1, by omega⟩
    let g := sufIncl (boundary.{u} k) ⊤ ≫ Subcomplex.homOfLE join_boundary_top_le_boundary ≫ b
    let pt : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.const 0 0 _, by simp⟩
    let yy := g.app _ pt
    let z₀ := (bInit b).app _ (stdSimplex.const k 0 (op ⦋0⦌))
    have hle : (stdSimplex.objEquiv ((pullback.snd p σ).app _ z₀)).toOrderHom 0 ≤
        (stdSimplex.objEquiv ((pullback.snd p σ).app _ yy)).toOrderHom 0 := by
      have h1 := hsnd ((Subcomplex.homOfLE join_boundary_top_le_boundary).app _ ((sufIncl (boundary.{u} k) ⊤).app _ pt))
      have hr : (stdSimplex.objEquiv ((pullback.snd p σ).app _ yy)).toOrderHom 0 = Fin.last _ :=
        (congrArg (fun t => (stdSimplex.objEquiv t).toOrderHom 0) h1).trans (Fin.ext rfl)
      rw [hr]
      exact Fin.le_last _
    have hW' := (trivialFibration_of_rlp_mono _ (rightMapZ_rlp p σ z₀ yy hle (mapR_rlp p hW _ _))).2
    exact endpoint_boundary_extension_weak (by omega) yy b (eq_vtx g) hW'

omit [InnerFibration p] [Quasicategory B] in
/-- **Vertex surjectivity is the zero-dimensional boundary lifting.** -/
lemma boundary_zero_lift (hs : ∀ b : B _⦋0⦌, ∃ e : E _⦋0⦌, p.app _ e = b) :
    HasLiftingProperty (boundary.{u} 0).ι p := by
  constructor
  intro a σ sq
  obtain ⟨e, he⟩ := hs (yonedaEquiv σ)
  refine ⟨⟨⟨yonedaEquiv.symm e, ?_, ?_⟩⟩⟩
  · ext U x
  · rw [SSet.yonedaEquiv_symm_comp, he, Equiv.symm_apply_apply]

end FFB

open FFB SSet OrdJoin StableAdams.GammaSpaceHomotopyTheory KQ in
/-- **Fully faithful inner fibrations lift positive boundaries.** Let `p : E → B` be an inner fibration
over a quasicategory (so `E` is one) inducing a Kan–Quillen weak equivalence on every right mapping
space. Every boundary lifting problem of positive dimension has an exact solution over the original
base simplex. If `p` is also surjective on vertices, it lifts against every monomorphism and is an
actual Kan–Quillen trivial fibration. -/
theorem fully_faithful_inner_fibration_positive_boundary_reduction {E B : SSet.{u}} (p : E ⟶ B)
    [InnerFibration p] [Quasicategory B] (hW : ∀ x y : E _⦋0⦌, SSetW.IsWeakEquivalence (mapR p x y)) :
    (∀ n : ℕ, 1 ≤ n → HasLiftingProperty (boundary.{u} n).ι p) ∧
    ((∀ b : B _⦋0⦌, ∃ e : E _⦋0⦌, p.app _ e = b) →
      (MorphismProperty.monomorphisms SSet.{u}).rlp p ∧ SSet.modelCategoryQuillen.J.rlp p ∧
        SSetW.IsWeakEquivalence p) := by
  refine ⟨boundary_lift p hW, fun hs => ?_⟩
  have hm : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact boundary_zero_lift p hs
    · exact boundary_lift p hW n hn
  exact ⟨hm, trivialFibration_of_rlp_mono p hm⟩

end StableAdams.SectionedFibrationClassification
