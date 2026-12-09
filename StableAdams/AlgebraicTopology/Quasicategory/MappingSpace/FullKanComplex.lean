module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionFibration
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
import StableAdams.AlgebraicTopology.Quasicategory.Functor.PathEvaluation
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full mapping spaces of quasicategories are Kan

For a quasicategory `N` and vertices `x, y`, a horn `Λ_k[n+1] → Map_N(x, y)` is a map
`Δ[1] × Λ_k[n+1] → N` which together with the constant map on `∂Δ[1] × Δ[n+1]` (`x` on `{0}`, `y` on
`{1}`) is a marked rectangle problem (its vertical edges are degenerate); the marked rectangle
extension fills it.

Supporting `quasicategory-core-restriction-and-spine` ("each of these mapping spaces is Kan").
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace MappingSpace

open SSet SSet.modelCategoryQuillen FunComplex QCat

variable {N : SSet.{u}}

/-- Simplices of `∂Δ[1]` are constant. -/
lemma bd1_const {U : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet.obj U)
    (t : Fin (U.unop.len + 1)) : (stdSimplex.objEquiv s.1).toOrderHom t = (stdSimplex.objEquiv s.1).toOrderHom 0 := by
  obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range s.1).1 s.2
  have h1 : (stdSimplex.objEquiv s.1).toOrderHom t ≠ j := fun e => hj ⟨t, e⟩
  have h2 : (stdSimplex.objEquiv s.1).toOrderHom 0 ≠ j := fun e => hj ⟨0, e⟩
  apply Fin.ext
  have := ((stdSimplex.objEquiv s.1).toOrderHom t).isLt
  have := ((stdSimplex.objEquiv s.1).toOrderHom 0).isLt
  have := Fin.val_ne_of_ne h1
  have := Fin.val_ne_of_ne h2
  have := j.isLt
  have hl : (SimplexCategory.mk 1).len = 1 := rfl
  omega

/-- **The map `∂Δ[1] → N`** sending vertex `a` to `v a`. -/
def cV (v : Fin 2 → N _⦋0⦌) : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ N where
  app U := ↾fun s => N.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (v ((stdSimplex.objEquiv s.1).toOrderHom 0))
  naturality U V θ := by
    ext s
    change N.map (SimplexCategory.const V.unop ⦋0⦌ 0).op (v ((stdSimplex.objEquiv
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet.map θ s).1).toOrderHom 0)) =
      N.map θ (N.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (v ((stdSimplex.objEquiv s.1).toOrderHom 0)))
    have hv : (stdSimplex.objEquiv ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet.map θ s).1).toOrderHom 0 =
        (stdSimplex.objEquiv s.1).toOrderHom 0 := bd1_const s (θ.unop.toOrderHom 0)
    rw [hv, ← Functor.map_comp_apply]
    exact congrArg (fun g => N.map g (v ((stdSimplex.objEquiv s.1).toOrderHom 0)))
      (Quiver.Hom.unop_inj (by ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _))

instance mono_FMapIncl (x y : N _⦋0⦌) : Mono (FMapIncl x y) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro f f' h
  exact Subtype.ext ((cancel_epi (β_ Δ[1] (stdSimplex.obj U.unop)).hom).1 h)

lemma fmapLift_incl (x y : N _⦋0⦌) {T : SSet.{u}} (g : T ⟶ pathObj N)
    (w : g ≫ ends = ProductCone.toPt _ ≫ ptPair x y) : fmapLift x y g w ≫ FMapIncl x y = g := by
  ext U z
  change (β_ Δ[1] (stdSimplex.obj U.unop)).hom ≫ (β_ (stdSimplex.obj U.unop) Δ[1]).hom ≫ pathHom (g.app U z) = _
  rw [SymmetricCategory.symmetry_assoc]
  rfl

/-- **Full mapping spaces of quasicategories are Kan.** -/
theorem FMap_kanComplex [N.Quasicategory] (x y : N _⦋0⦌) : KanComplex (FMap x y) := by
  rw [KanComplex, isFibrant_iff, fibration_iff_horns]
  intro n k
  constructor
  intro t b sq
  let Λ' : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, k]
  let Bd : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  let v : Fin 2 → N _⦋0⦌ := fun a => if a = 0 then x else y
  let g := t ≫ FMapIncl x y
  let T : (Δ[1] : SSet.{u}) ⊗ (Λ' : SSet.{u}) ⟶ N := PW.uncurryM g
  let F2 : (Bd : SSet.{u}) ⊗ Δ[n + 1] ⟶ N := fst _ _ ≫ cV v
  -- the value of an `FMap` simplex on a constant vertex of `Δ[1]`
  have hend : ∀ {U : SimplexCategoryᵒᵖ} (f : (FMap x y).obj U) (a : Fin 2),
      f.1.app U (PW.idS U, stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ a)) =
        N.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (v a) := by
    intro U f a
    have e : (PW.idS U, stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ a)) =
        (endIncl U.unop a).app U (PW.idS U) := by
      change _ = (PW.idS U, (SSet.stdSimplex.map (SimplexCategory.const U.unop ⦋1⦌ a)).app U (PW.idS U))
      congr 1
    rw [e]
    fin_cases a
    · exact congrArg (fun F => F.app U (PW.idS U)) f.2.1
    · exact congrArg (fun F => F.app U (PW.idS U)) f.2.2
  have hbd : ∀ {U : SimplexCategoryᵒᵖ} (s : (Bd : SSet.{u}).obj U),
      s.1 = stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ ((stdSimplex.objEquiv s.1).toOrderHom 0)) := by
    intro U s
    apply stdSimplex.objEquiv.injective
    ext t : 3
    rw [Equiv.apply_symm_apply]
    exact bd1_const s t
  have w : (Bd.ι ▷ (Λ' : SSet.{u})) ≫ T = ((Bd : SSet.{u}) ◁ Λ'.ι) ≫ F2 := by
    ext U ⟨s, l⟩
    change ((t.app U l).1).app U (PW.idS U, s.1) = (cV v).app U s
    rw [hbd s]
    exact hend (t.app U l) _
  let φ := (Subcomplex.unionProd.isPushout Bd Λ').desc T F2 w
  have hφ₁ : Subcomplex.unionProd.ι₁ Bd Λ' ≫ φ = T := (Subcomplex.unionProd.isPushout Bd Λ').inl_desc _ _ _
  have hφ₂ : Subcomplex.unionProd.ι₂ Bd Λ' ≫ φ = F2 := (Subcomplex.unionProd.isPushout Bd Λ').inr_desc _ _ _
  have hmark : ∀ (a : Fin 2) (e : (Δ[n + 1] : SSet.{u}) _⦋1⦌) (h : MarkedRect.vert a e ∈ (Bd.unionProd Λ').obj _),
      IsEquivEdge (SSet.Edge.mk' (φ.app _ ⟨MarkedRect.vert a e, h⟩)) := by
    intro a e h
    let c : (Bd : SSet.{u}) _⦋1⦌ :=
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ a), CoreRes.mem_boundary_const le_rfl a⟩
    have he : (⟨MarkedRect.vert a e, h⟩ : (Bd.unionProd Λ' : SSet.{u}) _⦋1⦌) =
        (Subcomplex.unionProd.ι₂ Bd Λ').app _ (PW.pairS c e) := Subtype.ext rfl
    rw [he]
    have := congrArg (fun F => F.app _ (PW.pairS (X := (Bd : SSet.{u})) (Y := Δ[n + 1]) c e)) hφ₂
    change φ.app _ ((Subcomplex.unionProd.ι₂ Bd Λ').app _ _) = (cV v).app _ c at this
    rw [this]
    change IsEquivEdge (SSet.Edge.mk' (N.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (v _)))
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from by
      ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _]
    exact Core.isEquivEdge_degen _
  obtain ⟨L, hL, -⟩ := MarkedRect.extend le_rfl (by omega) k φ hmark
  let l' : (Δ[n + 1] : SSet.{u}) ⟶ pathObj N := PW.curryM L
  have hev : ∀ a : Fin 2, l' ≫ eval N a = ProductCone.toPt _ ≫ SSet.const (v a) := by
    intro a
    let c0 : (Bd : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ a), CoreRes.mem_boundary_const le_rfl a⟩
    rw [← PW.evM_const l' a, show l' = 𝟙 _ ≫ PW.curryM L from (Category.id_comp _).symm, PW.evM_curryM]
    have hf : lift (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm a) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[1]) (𝟙 _) =
        lift (SSet.const c0) (𝟙 _) ≫ Subcomplex.unionProd.ι₂ Bd Λ' ≫ (Bd.unionProd Λ').ι := by
      rw [Subcomplex.unionProd.ι₂_ι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, SSet.const_comp]
        congr 1
      · rw [lift_snd, Category.assoc, whiskerRight_snd, lift_snd]
    rw [hf, Category.assoc, Category.assoc, hL, hφ₂]
    change lift (SSet.const c0) (𝟙 _) ≫ fst _ _ ≫ cV v = _
    rw [← Category.assoc, lift_fst, SSet.const_comp, SSet.comp_const]
    congr 1
    change N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (v a) = v a
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _,
      op_id, Functor.map_id_apply]
  have cond : l' ≫ ends = ProductCone.toPt _ ≫ ptPair x y := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, ends, lift_fst, hev 0, ptPair, Category.assoc, lift_fst]; rfl
    · rw [Category.assoc, ends, lift_snd, hev 1, ptPair, Category.assoc, lift_snd]; rfl
  refine ⟨⟨{ l := fmapLift x y l' cond, fac_left := ?_, fac_right := terminal.hom_ext _ _ }⟩⟩
  rw [← cancel_mono (FMapIncl x y), Category.assoc, fmapLift_incl]
  change Λ'.ι ≫ PW.curryM L = g
  rw [PW.curryM_comp, ← Subcomplex.unionProd.ι₁_ι Bd Λ', Category.assoc, hL, hφ₁]
  exact PW.curry_uncurry g

end MappingSpace

end StableAdams.SectionedFibrationClassification
