module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.WeakEquivalenceLocalization
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps into a Kan complex: equality in `Ho` is simplicial homotopy

**Theorem** (`homotopy_of_toHo_map_eq`). Let `Y` be a Kan complex and `f g : X ⟶ Y`. If
`toHo.map f = toHo.map g` in the localization `Ho` at the Kan–Quillen weak equivalences, then
`f` and `g` are simplicially homotopic (`SSet.Homotopy f g`, a map `X ⊗ Δ[1] ⟶ Y`).
Together with `Q_map_eq_of_homotopy`, this gives
`toHo_map_eq_iff_homotopy : toHo.map f = toHo.map g ↔ Nonempty (SSet.Homotopy f g)`.

Proof: the fundamental lemma of homotopical algebra (`LeftHomotopyRel.iff_map_eq`) in the
Kan–Quillen model structure `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory` (every object is cofibrant and the
fibrant objects are the Kan complexes) gives a left homotopy through a very good cylinder `P`.
The standard cylinder's end inclusion `X ⨿ X ⟶ X ⊗ Δ[1]` is a monomorphism
(`mono_coprodDesc_ι`), so it lifts against the trivial fibration `P.π`, and composing the lift
with the left homotopy gives the simplicial homotopy.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory MonoidalCategory HomotopicalAlgebra

open SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

open HoLim

namespace HoKan

variable {X : SSet.{u}}

/-- **The two ends of the standard cylinder are jointly a monomorphism.** -/
theorem mono_coprodDesc_ι : Mono (coprod.desc (ι₀ : X ⟶ X ⊗ Δ[1]) ι₁) := by
  suffices hinj : ∀ n, Function.Injective ((coprod.desc (ι₀ : X ⟶ X ⊗ Δ[1]) ι₁).app n) by
    have : ∀ n, Mono ((coprod.desc (ι₀ : X ⟶ X ⊗ Δ[1]) ι₁).app n) := fun n =>
      (mono_iff_injective _).2 (hinj n)
    exact NatTrans.mono_of_mono_app _
  intro n
  have hc := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n)
    (coprodIsCoprod X X)
  have hc' := (Types.binaryCofan_isColimit_iff _).1 ⟨(isColimitMapCoconeBinaryCofanEquiv _ _ _) hc⟩
  have hsurj : ∀ z : (X ⨿ X).obj n, (∃ x, (coprod.inl : X ⟶ X ⨿ X).app n x = z) ∨
      (∃ x, (coprod.inr : X ⟶ X ⨿ X).app n x = z) := by
    intro z
    rcases Set.eq_univ_iff_forall.1 hc'.2.2.sup_eq_top z with h | h
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨⟨d⟩⟩ := n
  have hne : ∀ x y : X.obj (op ⦋d⦌), (ι₀ : X ⟶ X ⊗ Δ[1]).app _ x ≠ (ι₁ : X ⟶ X ⊗ Δ[1]).app _ y := by
    intro x y h
    have h2 := congrArg (fun p => stdSimplex.objEquiv p.2) h
    have h3 := congrArg (fun φ : ⦋d⦌ ⟶ ⦋1⦌ => φ.toOrderHom 0) h2
    change (stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : X ⟶ Δ[1]).app _ x)).toOrderHom 0 =
      (stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : X ⟶ Δ[1]).app _ y)).toOrderHom 0 at h3
    rw [objEquiv_const_app, objEquiv_const_app] at h3
    exact absurd h3 (by simp [SimplexCategory.const])
  have hfst₀ : ∀ x, ((ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋d⦌) x).1 = x := fun _ => rfl
  have hfst₁ : ∀ x, ((ι₁ : X ⟶ X ⊗ Δ[1]).app (op ⦋d⦌) x).1 = x := fun _ => rfl
  have e₀ : ∀ x, (coprod.desc (ι₀ : X ⟶ X ⊗ Δ[1]) ι₁).app _ ((coprod.inl : X ⟶ X ⨿ X).app _ x) =
      (ι₀ : X ⟶ X ⊗ Δ[1]).app (op ⦋d⦌) x := fun x => by
    rw [← NatTrans.comp_app_apply, coprod.inl_desc]
  have e₁ : ∀ x, (coprod.desc (ι₀ : X ⟶ X ⊗ Δ[1]) ι₁).app _ ((coprod.inr : X ⟶ X ⨿ X).app _ x) =
      (ι₁ : X ⟶ X ⊗ Δ[1]).app (op ⦋d⦌) x := fun x => by
    rw [← NatTrans.comp_app_apply, coprod.inr_desc]
  intro a b hab
  rcases hsurj a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hsurj b with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [e₀, e₀] at hab
    rw [← hfst₀ x, ← hfst₀ y, hab]
  · rw [e₀, e₁] at hab
    exact absurd hab (hne x y)
  · rw [e₁, e₀] at hab
    exact absurd hab.symm (hne y x)
  · rw [e₁, e₁] at hab
    rw [← hfst₁ x, ← hfst₁ y, hab]

end HoKan

open HoKan

/-- **Maps into a Kan complex that agree in `Ho` are simplicially homotopic.** -/
theorem homotopy_of_toHo_map_eq {X Y : SSet.{u}} [KanComplex Y] {f g : X ⟶ Y}
    (h : toHo.map f = toHo.map g) : Nonempty (SSet.Homotopy f g) := by
  let := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory.{u}
  have : IsFibrant Y := (isFibrant_iff Y).2 inferInstance
  have : IsCofibrant X := by
    rw [isCofibrant_iff]
    exact cofibration_of_mono _
  have : toHo.{u}.IsLocalization (weakEquivalences SSet.{u}) :=
    (inferInstance : (SSetW.weakEquivalences.{u}).Q.IsLocalization SSetW.weakEquivalences)
  have hl := (LeftHomotopyRel.iff_map_eq (toHo.{u}) (f := f) (g := g)).2 h
  obtain ⟨P, hP, ⟨H⟩⟩ := hl.exists_very_good_cylinder
  have : Mono (coprod.desc (ι₀ : X ⟶ X ⊗ Δ[1]) ι₁) := mono_coprodDesc_ι
  have : Cofibration (coprod.desc (ι₀ : X ⟶ X ⊗ Δ[1]) ι₁) := cofibration_of_mono _
  have sq : CommSq P.i (coprod.desc (ι₀ : X ⟶ X ⊗ Δ[1]) ι₁) P.π
      (CartesianMonoidalCategory.fst X Δ[1]) := ⟨by
    apply coprod.hom_ext
    · rw [Precylinder.inl_i_assoc, coprod.inl_desc_assoc, Precylinder.i₀_π, ι₀_fst]
    · rw [Precylinder.inr_i_assoc, coprod.inr_desc_assoc, Precylinder.i₁_π, ι₁_fst]⟩
  let l := sq.lift
  have l₀ : ι₀ ≫ l = P.i₀ := by
    have := congrArg (fun k => coprod.inl ≫ k) sq.fac_left
    simpa only [coprod.inl_desc_assoc, Precylinder.inl_i] using this
  have l₁ : ι₁ ≫ l = P.i₁ := by
    have := congrArg (fun k => coprod.inr ≫ k) sq.fac_left
    simpa only [coprod.inr_desc_assoc, Precylinder.inr_i] using this
  exact ⟨mkHomotopy (l ≫ H.h) (by rw [← Category.assoc, l₀, H.h₀])
    (by rw [← Category.assoc, l₁, H.h₁])⟩

/-- **For a Kan target, equality in `Ho` is exactly simplicial homotopy.** -/
theorem toHo_map_eq_iff_homotopy {X Y : SSet.{u}} [KanComplex Y] (f g : X ⟶ Y) :
    toHo.map f = toHo.map g ↔ Nonempty (SSet.Homotopy f g) :=
  ⟨homotopy_of_toHo_map_eq, fun ⟨H⟩ => Q_map_eq_of_homotopy H⟩

end StableAdams.EtaleHomotopyType
