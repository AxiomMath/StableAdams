module

public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Simplices of the nerves of over categories

An `m`-simplex `ρ` of `N(J/j)` is a chain in `J/j`. Its underlying chain `forget ρ` in `J`
determines it together with the structure map `top ρ : ρ_m ⟶ j` of its last object:
`ρ = Over.map (top ρ) (topLift (forget ρ))`, where `topLift c` is the canonical chain over the last
object of `c` (`eq_map_topLift`). The lift is compatible with maps of `[m]` preserving the last
vertex (`topLift_whiskerLeft`), and `forget (Over.map h (topLift c)) = c`.

Degenerate chains have degenerate canonical lifts (`topLift_mem_degenerate`), and degeneracy in a
universe lift is tested on the underlying simplex (`ulift_mem_degenerate_iff`). These facts serve
to describe the nondegenerate simplices of `N(J/j)` as images `Over.map f (topLift c)`: the cells
of `N(J/–)` natural in `j`, used to construct lifts against `holim`.
-/

universe v₁ u₁

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace HoLim

variable {J : Type u₁} [Category.{v₁} J]

/-- The canonical chain over the last object of a chain `c`. -/
@[simps]
def topLift {m : ℕ} (c : ComposableArrows J m) :
    ComposableArrows (Over (c.obj (Fin.last m))) m where
  obj k := Over.mk (c.map (homOfLE (Fin.le_last k)))
  map {k k'} φ := Over.homMk (c.map φ) (by
    change c.map φ ≫ c.map _ = c.map _
    rw [← c.map_comp]; rfl)
  map_id k := by ext; simp
  map_comp f g := by ext; simp

/-- The underlying chain of a chain over `j`. -/
abbrev forgetC {j : J} {m : ℕ} (ρ : ComposableArrows (Over j) m) : ComposableArrows J m :=
  ρ ⋙ Over.forget j

/-- The structure map of the last object. -/
abbrev top {j : J} {m : ℕ} (ρ : ComposableArrows (Over j) m) :
    (forgetC ρ).obj (Fin.last m) ⟶ j :=
  (ρ.obj (Fin.last m)).hom

lemma over_eta {j : J} (X : Over j) : X = Over.mk X.hom := by
  cases X; rfl

/-- **Every chain over `j` is the image of the canonical lift of its underlying chain.** -/
lemma eq_map_topLift {j : J} {m : ℕ} (ρ : ComposableArrows (Over j) m) :
    ρ = topLift (forgetC ρ) ⋙ Over.map (top ρ) := by
  refine CategoryTheory.Functor.ext (fun k => ?_) (fun k k' φ => ?_)
  · change ρ.obj k = Over.mk ((ρ.map (homOfLE (Fin.le_last k))).left ≫ (ρ.obj (Fin.last m)).hom)
    rw [Over.w]; exact over_eta _
  · ext
    dsimp
    simp only [Over.eqToHom_left]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- The canonical lift is compatible with maps preserving the last vertex. -/
lemma topLift_whiskerLeft {m m' : ℕ} (c : ComposableArrows J m) (g : Fin (m' + 1) ⥤ Fin (m + 1))
    (hg : g.obj (Fin.last m') = Fin.last m) :
    topLift (g ⋙ c) ⋙ Over.map (eqToHom (congrArg c.obj hg)) = g ⋙ topLift c := by
  refine CategoryTheory.Functor.ext (fun k => ?_) (fun k k' φ => ?_)
  · change Over.mk (c.map (g.map (homOfLE (Fin.le_last k))) ≫ eqToHom (congrArg c.obj hg)) =
      Over.mk (c.map (homOfLE (Fin.le_last (g.obj k))))
    rw [← eqToHom_map, ← c.map_comp]
    · rfl
    · exact hg
  · ext
    dsimp
    simp only [Over.eqToHom_left, Over.comp_left]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

lemma σ_last (n : ℕ) (k : Fin (n + 1)) :
    (SimplexCategory.toCat.map (SimplexCategory.σ k)).toFunctor.obj (Fin.last (n + 1)) =
      Fin.last n := by
  change (SimplexCategory.σ k).toOrderHom (Fin.last (n + 1)) = Fin.last n
  simp [SimplexCategory.σ, Fin.predAbove, Fin.ext_iff]

lemma overMap_id (x : J) : Over.map (𝟙 x) = 𝟭 (Over x) := by
  refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y f => ?_)
  · cases X; simp [Over.map, Comma.mapRight]
  · ext; simp

lemma isIso_nerveMap_overMap_eqToHom {x x' : J} (e : x = x') :
    IsIso (nerveMap (Over.map (eqToHom e))) := by
  subst e
  rw [eqToHom_refl, overMap_id]
  exact inferInstanceAs (IsIso (𝟙 _))

/-- **Degenerate chains have degenerate canonical lifts.** -/
lemma topLift_mem_degenerate {d : ℕ} {c : ComposableArrows J d}
    (hc : c ∈ (nerve J).degenerate d) :
    (topLift c : (nerve (Over (c.obj (Fin.last d)))) _⦋d⦌) ∈
      (nerve (Over (c.obj (Fin.last d)))).degenerate d := by
  obtain _ | n := d
  · obtain ⟨a, ha, -⟩ := hc; exact absurd ha (Nat.not_lt_zero a)
  rw [SSet.degenerate_eq_iUnion_range_σ] at hc
  obtain ⟨k, c', rfl⟩ := Set.mem_iUnion.mp hc
  let g := (SimplexCategory.toCat.map (SimplexCategory.σ k)).toFunctor
  have e := congrArg c'.obj (σ_last n k)
  have hh := topLift_whiskerLeft c' g (σ_last n k)
  have := isIso_nerveMap_overMap_eqToHom e
  have h2 : ((nerveMap (Over.map (eqToHom e))).app _ (topLift (g ⋙ c')) :
      (nerve (Over (c'.obj (Fin.last n)))) _⦋n + 1⦌) =
      (nerve (Over (c'.obj (Fin.last n)))).σ k (topLift c') := hh
  have key : ((nerveMap (Over.map (eqToHom e))).app _ (topLift (g ⋙ c')) :
      (nerve (Over (c'.obj (Fin.last n)))) _⦋n + 1⦌) ∈
      (nerve (Over (c'.obj (Fin.last n)))).degenerate (n + 1) := by
    rw [h2]; exact SSet.σ_mem_degenerate _ k _
  exact (SSet.degenerate_iff_of_isIso (nerveMap (Over.map (eqToHom e))) _).mp key

lemma ulift_mem_degenerate_iff {X : SSet.{v₁}} {n : ℕ}
    (x : (SSet.uliftFunctor.{u₁, v₁}.obj X) _⦋n⦌) :
    x ∈ (SSet.uliftFunctor.{u₁, v₁}.obj X).degenerate n ↔ x.down ∈ X.degenerate n := by
  obtain _ | n := n
  · simp
  rw [SSet.degenerate_eq_iUnion_range_σ, SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion,
    Set.mem_iUnion]
  refine exists_congr fun k => ⟨fun ⟨y, hy⟩ => ⟨y.down, by rw [← hy]; rfl⟩,
    fun ⟨y, hy⟩ => ⟨ULift.up y, ULift.ext hy⟩⟩

end HoLim

end StableAdams.EtaleHomotopyType
