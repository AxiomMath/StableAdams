module

public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.PathModule
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.StageSquare
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vertices of the relative mapping module extend over the horn

A natural family `Δ[0] ⊗ Δ[k] ⟶ U N` is determined by its value on `(pt, id)` (`yonFam`,
`eq_yonFam`). A vertex of `relMod N n` is therefore an `(n+1)`-simplex of `N` with all faces zero,
i.e. a Moore cycle; a vertex of `hornMod N (n+1)` over it is an `(n+2)`-simplex with faces
`δ_{i+1}` zero and `δ_0` equal to it, i.e. a Moore bounding simplex:

**`hornRes_surjective_zero`**: if `H_{n+1}(N N) = 0`, then `hornRes N n` is surjective on vertices.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence SSet

variable {R : Type u} [CommRing R] (N : SimplicialObject (ModuleCat.{u} R))

/-- The point of `Δ[0]` in degree `m`. -/
abbrev horn0Pt (m : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj m :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)

lemma horn0Pt_eq {m : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj m) : x = horn0Pt m := by
  apply SSet.stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact SimplexCategory.eq_const_to_zero _

/-- The Yoneda family `(pt, β) ↦ β^* v` of `v ∈ N_k`. -/
def yonFam (k : ℕ) (v : N _⦋k⦌) : homSub ((Δ[0] : SSet.{u}) ⊗ Δ[k]) N :=
  ⟨fun m x => (N.map (SSet.stdSimplex.objEquiv x.2).op).hom v, fun m m' θ x => by
    change (N.map (θ.unop ≫ SSet.stdSimplex.objEquiv x.2).op).hom v =
      (N.map θ).hom ((N.map (SSet.stdSimplex.objEquiv x.2).op).hom v)
    rw [op_comp, N.map_comp]
    rfl⟩

lemma yonFam_apply (k : ℕ) (v : N _⦋k⦌) {m : SimplexCategoryᵒᵖ}
    (x : ((Δ[0] : SSet.{u}) ⊗ Δ[k]).obj m) :
    (yonFam N k v).1 m x = (N.map (SSet.stdSimplex.objEquiv x.2).op).hom v := rfl

/-- **A family on `Δ[0] ⊗ Δ[k]` is the Yoneda family of its value on `(pt, id)`.** -/
theorem eq_yonFam (k : ℕ) (g : homSub ((Δ[0] : SSet.{u}) ⊗ Δ[k]) N) :
    g = yonFam N k (g.1 (op ⦋k⦌) (horn0Pt _, idS (op ⦋k⦌))) := by
  apply Subtype.ext
  funext m x
  rw [yonFam_apply]
  have hx : x = ((Δ[0] : SSet.{u}) ⊗ Δ[k]).map (SSet.stdSimplex.objEquiv x.2).op
      (horn0Pt _, idS (op ⦋k⦌)) := by
    refine Prod.ext (horn0Pt_eq _) ?_
    apply SSet.stdSimplex.objEquiv.injective
    change SSet.stdSimplex.objEquiv x.2 = SSet.stdSimplex.objEquiv x.2 ≫ 𝟙 _
    rw [Category.comp_id]
  conv_lhs => rw [hx]
  exact g.2 _ _

/-- The top simplex of a vertex of `relMod N n` has all faces zero. -/
lemma rel_top_faces (n : ℕ) (g : (relMod N n).obj (op ⦋0⦌)) (i : Fin (n + 2)) :
    (N.δ i).hom (g.1.1 (op ⦋n + 1⦌) (horn0Pt _, idS (op ⦋n + 1⦌))) = 0 := by
  have h0 := (mem_faceVanishS N g.1).1 g.2 i trivial
  have hv := congrArg (fun h : (mapMod Δ[n] N).obj (op ⦋0⦌) => h.1 (op ⦋n⦌) (horn0Pt _, idS (op ⦋n⦌))) h0
  change g.1.1 (op ⦋n⦌) (horn0Pt _, (SSet.stdSimplex.map (SimplexCategory.δ i)).app _ (idS (op ⦋n⦌)))
    = 0 at hv
  have hn := g.1.2 (SimplexCategory.δ i).op (horn0Pt (op ⦋n + 1⦌), idS (op ⦋n + 1⦌))
  have he : ((Δ[0] : SSet.{u}) ⊗ Δ[n + 1]).map (SimplexCategory.δ i).op
      (horn0Pt (op ⦋n + 1⦌), idS (op ⦋n + 1⦌)) =
      (horn0Pt _, (SSet.stdSimplex.map (SimplexCategory.δ i)).app _ (idS (op ⦋n⦌))) := by
    refine Prod.ext (horn0Pt_eq _) ?_
    apply SSet.stdSimplex.objEquiv.injective
    rfl
  rw [he, hv] at hn
  exact hn.symm

/-- **`hornRes` is surjective on vertices when `H_{n+1}(N N) = 0`.** -/
theorem hornRes_surjective_zero (n : ℕ) (hN : Subsingleton ((moore N).homology (n + 1))) :
    Function.Surjective ((hornRes N n).app (op ⦋0⦌)).hom := by
  intro g
  set y := g.1.1 (op ⦋n + 1⦌) (horn0Pt _, idS (op ⦋n + 1⦌))
  obtain ⟨v, hv, hv0⟩ := (subsingleton_homology_succ_iff n).1 hN y (rel_top_faces N n g)
  -- the horn-relative vertex
  let ω : (mapMod Δ[n + 1 + 1] N).obj (op ⦋0⦌) := yonFam N (n + 2) v
  have hmem : ω ∈ faceVanishS N (n + 1) (fun i => i ≠ 0) (op ⦋0⦌) := by
    rw [mem_faceVanishS]
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
    apply Subtype.ext
    funext m x
    change (N.map (SSet.stdSimplex.objEquiv x.2 ≫ SimplexCategory.δ j.succ).op).hom v = 0
    rw [op_comp, N.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    change (N.map (SSet.stdSimplex.objEquiv x.2).op).hom ((N.δ j.succ).hom v) = 0
    rw [hv j, map_zero]
  refine ⟨⟨ω, hmem⟩, ?_⟩
  apply Subtype.ext
  change ((faceRes N (n + 1) 0).app (op ⦋0⦌)).hom ω = g.1
  have hg : (g.1 : (mapMod Δ[n + 1] N).obj (op ⦋0⦌)) = yonFam N (n + 1) y := eq_yonFam N (n + 1) g.1
  rw [hg]
  apply Subtype.ext
  funext m x
  change (N.map (SSet.stdSimplex.objEquiv x.2 ≫ SimplexCategory.δ 0).op).hom v =
    (N.map (SSet.stdSimplex.objEquiv x.2).op).hom y
  rw [op_comp, N.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (N.map (SSet.stdSimplex.objEquiv x.2).op).hom ((N.δ 0).hom v) = _
  rw [hv0]

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
