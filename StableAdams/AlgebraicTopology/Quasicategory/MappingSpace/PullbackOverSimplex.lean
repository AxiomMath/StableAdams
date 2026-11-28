module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.RightInnerFibration
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Right mapping spaces of the pullback over a simplex

For `p : E → B` and `σ : Δ[n] → B`, `Z = E ×_B Δ[n]`, and vertices `z₀, zₙ` of `Z` whose `Δ[n]`
coordinates are `u ≤ w`: if `Map^R_E(z₀, zₙ) → Map^R_B` lifts against monomorphisms, so does
`Map^R_Z(z₀, zₙ) → ∗` (the `Δ[n]` component of every simplex is the unique one).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace FFB

open SSet OrdJoin SSet.stdSimplex

variable {E B : SSet.{u}} (p : E ⟶ B) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ B)
  (z₀ z₁ : (pullback p σ) _⦋0⦌)
  (hle : (stdSimplex.objEquiv ((pullback.snd p σ).app _ z₀)).toOrderHom 0 ≤
    (stdSimplex.objEquiv ((pullback.snd p σ).app _ z₁)).toOrderHom 0)

/-- The unique `Δ[n]` component. -/
noncomputable abbrev uΔ (U : SimplexCategoryᵒᵖ) :
    (rightMap ((pullback.snd p σ).app _ z₀) ((pullback.snd p σ).app _ z₁)).obj U :=
  rightMapPt _ _ hle U

lemma vtx_comp' {X Y : SSet.{u}} (g : X ⟶ Y) (x : X _⦋0⦌) : vtx x ≫ g = vtx (g.app _ x) := by
  unfold vtx
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp]

/-- The base family `Y → Map^R_B(p z₀, p z₁)` through the unique `Δ[n]` component. -/
noncomputable def baseFam (Y : SSet.{u}) :
    Y ⟶ rightMap (p.app _ ((pullback.fst p σ).app _ z₀)) (p.app _ ((pullback.fst p σ).app _ z₁)) where
  app U := ↾fun _ => ⟨⟨(uΔ p σ z₀ z₁ hle U).1.1 ≫ σ, by
      rw [← Category.assoc, (uΔ p σ z₀ z₁ hle U).1.2, vtx_comp']
      congr 1
      exact (congrArg (fun F => F.app _ z₁) (pullback.condition (f := p) (g := σ))).symm⟩, by
      change preIncl _ ≫ (uΔ p σ z₀ z₁ hle U).1.1 ≫ σ = _
      rw [← Category.assoc, (uΔ p σ z₀ z₁ hle U).2, SSet.const_comp]
      congr 1
      exact (congrArg (fun F => F.app _ z₀) (pullback.condition (f := p) (g := σ))).symm⟩
  naturality U V θ := by
    ext y
    apply Subtype.ext; apply Subtype.ext
    change (uΔ p σ z₀ z₁ hle V).1.1 ≫ σ = jMap _ θ.unop ≫ (uΔ p σ z₀ z₁ hle U).1.1 ≫ σ
    rw [← Category.assoc]
    congr 1
    exact congrArg (fun t => t.1.1) (rightMap_subsingleton _ _ (uΔ p σ z₀ z₁ hle V)
      ((rightMap _ _).map θ (uΔ p σ z₀ z₁ hle U)))

lemma snd_eq_uΔ {U : SimplexCategoryᵒᵖ} (t : (rightMap z₀ z₁).obj U) :
    (mapR (pullback.snd p σ) z₀ z₁).app U t = uΔ p σ z₀ z₁ hle U :=
  rightMap_subsingleton _ _ _ _

include hle in
/-- **`Map^R_Z(z₀, z₁) → ∗` lifts against every monomorphism** when `Map^R` of `p` does. -/
theorem rightMapZ_rlp
    (hp : (monomorphisms SSet.{u}).rlp (mapR p ((pullback.fst p σ).app _ z₀) ((pullback.fst p σ).app _ z₁))) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMap z₀ z₁)) := by
  intro X Y i hi
  constructor
  intro a b' sq
  have hsq : (a ≫ mapR (pullback.fst p σ) z₀ z₁) ≫ mapR p _ _ = i ≫ baseFam p σ z₀ z₁ hle Y := by
    ext U x
    apply Subtype.ext; apply Subtype.ext
    refine (mapR_val p _ _ ((a ≫ mapR (pullback.fst p σ) z₀ z₁).app U x)).trans ?_
    change ((mapR (pullback.fst p σ) z₀ z₁).app U (a.app U x)).1.1 ≫ p = (uΔ p σ z₀ z₁ hle U).1.1 ≫ σ
    rw [mapR_val, Category.assoc, pullback.condition, ← Category.assoc, ← mapR_val (pullback.snd p σ),
      snd_eq_uΔ]
  have := hp i hi
  let sqE : CommSq (a ≫ mapR (pullback.fst p σ) z₀ z₁) i (mapR p _ _) (baseFam p σ z₀ z₁ hle Y) := ⟨hsq⟩
  let L := sqE.lift
  have hL : ∀ {U : SimplexCategoryᵒᵖ} (y : Y.obj U), (L.app U y).1.1 ≫ p = (uΔ p σ z₀ z₁ hle U).1.1 ≫ σ := by
    intro U y
    have := congrArg (fun F : Y ⟶ rightMap _ _ => ((F.app U y).1.1)) sqE.fac_right
    exact (mapR_val p _ _ (L.app U y)).symm.trans this
  let M : Y ⟶ rightMap z₀ z₁ :=
    { app U := ↾fun y => pairInv p σ z₀ z₁ U ⟨(L.app U y, uΔ p σ z₀ z₁ hle U), hL y⟩
      naturality U V θ := by
        ext y
        apply Subtype.ext; apply Subtype.ext
        change pullback.lift (L.app V (Y.map θ y)).1.1 (uΔ p σ z₀ z₁ hle V).1.1 _ =
          jMap _ θ.unop ≫ pullback.lift (L.app U y).1.1 (uΔ p σ z₀ z₁ hle U).1.1 _
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, NatTrans.naturality_apply]
          rfl
        · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
          exact congrArg (fun t => t.1.1) (rightMap_subsingleton _ _ (uΔ p σ z₀ z₁ hle V)
            ((rightMap _ _).map θ (uΔ p σ z₀ z₁ hle U))) }
  refine ⟨⟨⟨M, ?_, terminal.hom_ext _ _⟩⟩⟩
  ext U x
  apply Subtype.ext; apply Subtype.ext
  change pullback.lift (L.app U (i.app U x)).1.1 (uΔ p σ z₀ z₁ hle U).1.1 _ = (a.app U x).1.1
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    have := congrArg (fun F : X ⟶ rightMap _ _ => (F.app U x).1.1) sqE.fac_left
    exact this.trans (mapR_val _ z₀ z₁ (a.app U x))
  · rw [pullback.lift_snd, ← snd_eq_uΔ p σ z₀ z₁ hle (a.app U x)]
    exact mapR_val _ z₀ z₁ (a.app U x)

end FFB

end StableAdams.SectionedFibrationClassification

namespace StableAdams.SectionedFibrationClassification

universe u

namespace FFB

open SSet OrdJoin SSet.stdSimplex

/-- Maps out of the point `⊤ ⊆ Δ[0]` are `vtx` of their value. -/
lemma eq_vtx {Z : SSet.{u}} (g : ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Z) :
    g = vtx (g.app _ ⟨stdSimplex.const 0 0 _, by simp⟩) := by
  ext U t
  have ht : t = ((⊤ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).map (U.unop.const ⦋0⦌ 0).op
      ⟨stdSimplex.const 0 0 _, by simp⟩ := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext k : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [ht]
  have h0 : (vtx (g.app _ ⟨stdSimplex.const 0 0 _, by simp⟩)).app (op ⦋0⦌) ⟨stdSimplex.const 0 0 _, by simp⟩ =
      g.app _ ⟨stdSimplex.const 0 0 _, by simp⟩ := by
    change (yonedaEquiv.symm _).app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)) = _
    rw [yonedaEquiv_symm_app_objEquiv_symm, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by
      ext k : 3; exact Subsingleton.elim (α := Fin 1) _ _, op_id, Functor.map_id_apply]
  exact (NatTrans.naturality_apply g (U.unop.const ⦋0⦌ 0).op _).trans
    ((congrArg (Z.map (U.unop.const ⦋0⦌ 0).op) h0.symm).trans (NatTrans.naturality_apply (vtx _) _ _).symm)

/-- Every vertex of `Δ[n]`, `n ≥ 1`, lies in the boundary. -/
lemma vertex_mem_boundary {n : ℕ} (hn : 1 ≤ n) (x : (Δ[n] : SSet.{u}) _⦋0⦌) : x ∈ (∂Δ[n]).obj _ := by
  rw [mem_boundary_iff_notMem_range]
  let v := (stdSimplex.objEquiv x).toOrderHom 0
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j ≠ v := by
    by_cases h : v = 0
    · exact ⟨Fin.last n, fun e => by rw [h] at e; exact absurd (congrArg Fin.val e) (by simp; omega)⟩
    · exact ⟨0, fun e => h e.symm⟩
  refine ⟨j, fun ⟨k, hk⟩ => hj ?_⟩
  rw [← hk, Subsingleton.elim k 0]
  rfl

/-- Maps out of `∂Δ[1]` are determined by the two vertices. -/
lemma boundary_one_ext {X : SSet.{u}} (f g : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X)
    (h : ∀ x : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_)
  induction U using Opposite.rec with | op U => ?_
  obtain ⟨d⟩ := U
  have hc := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.boundary_one_const (d := d) s.1 s.2
  let x : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ :=
    ⟨(Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op s.1, (∂Δ[1]).map _ s.2⟩
  have hs : s = ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op x := by
    apply Subtype.ext
    apply stdSimplex.objEquiv.injective
    ext k : 3
    exact hc k 0
  rw [hs]
  exact (NatTrans.naturality_apply f _ x).trans ((congrArg _ (h x)).trans (NatTrans.naturality_apply g _ x).symm)

end FFB

end StableAdams.SectionedFibrationClassification
