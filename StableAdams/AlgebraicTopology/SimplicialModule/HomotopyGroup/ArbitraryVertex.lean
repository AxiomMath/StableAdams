module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.MooreHomology
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Homotopy sets of a simplicial module at an arbitrary vertex

Translation by the completely degenerate simplex on a vertex `c` is a simplicial automorphism
`shift G c` of `U G` (not linear); `shift G (-a)` moves the vertex `a` to `0`. Composing with
`homotopyEquiv` gives `vertexEquiv G n a : π (n + 1) (U G) a ≃ H_{n+1}(N G)`, which sends a pointed
simplex `p` at `a` to the class of `p - s(a)`, `s(a)` the completely degenerate simplex on `a`.
These bijections are natural in maps of simplicial modules.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

universe u v

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

open SSet SSet.PtSimplex StableAdams.GammaSpaceHomotopyTheory KanCx

variable {R : Type u} [Ring R]

section Shift

variable (G : SimplicialObject (ModuleCat.{v} R))

/-- The completely degenerate simplex on `c` in an arbitrary degree. -/
def degen' (m : SimplexCategoryᵒᵖ) (c : G _⦋0⦌) : G.obj m :=
  (G.map (SimplexCategory.const m.unop ⦋0⦌ 0).op).hom c

lemma map_degen' {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (c : G _⦋0⦌) :
    (G.map g).hom (degen' G m c) = degen' G m' c := by
  have h : g.unop ≫ SimplexCategory.const m.unop ⦋0⦌ 0 = SimplexCategory.const m'.unop ⦋0⦌ 0 := by
    ext i; simp
  have := congrArg (fun φ => φ.hom c) (G.map_comp (SimplexCategory.const m.unop ⦋0⦌ 0).op g)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  rw [degen', ← this, degen', ← h]
  rfl

/-- A simplex of `U G`, viewed in `G`. -/
abbrev el {m : SimplexCategoryᵒᵖ} (y : (U G).obj m) : G.obj m := y

/-- Translation by the completely degenerate simplex on `c`. -/
def shift (c : G _⦋0⦌) : U G ⟶ U G where
  app m := TypeCat.ofHom fun y => el G y + degen' G m c
  naturality m m' g := by
    ext y
    change (G.map g).hom (el G y) + degen' G m' c = (G.map g).hom (el G y + degen' G m c)
    rw [map_add, map_degen']

lemma shift_app (c : G _⦋0⦌) (m : SimplexCategoryᵒᵖ) (y : (U G).obj m) :
    (shift G c).app m y = el G y + degen' G m c := rfl

lemma degen'_zero_obj (c : G _⦋0⦌) : degen' G (op ⦋0⦌) c = c := degen_zero G c

lemma shift_vertex (c : G _⦋0⦌) (a : (U G) _⦋0⦌) :
    (shift G c).app _ a = el G a + c := by
  rw [shift_app, degen'_zero_obj]

lemma shift_comp (c c' : G _⦋0⦌) : shift G c ≫ shift G c' = shift G (c + c') := by
  ext m y
  change (el G y + degen' G m c) + degen' G m c' = el G y + degen' G m (c + c')
  rw [degen', degen', degen', map_add, add_assoc]

lemma shift_zero : shift G 0 = 𝟙 (U G) := by
  ext m y
  change el G y + degen' G m 0 = y
  rw [degen', map_zero, add_zero]

lemma shift_neg_vertex (a : (U G) _⦋0⦌) : (shift G (-a)).app _ a = zeroV G := by
  rw [shift_vertex]; exact add_neg_cancel _

lemma shift_zero_vertex (a : (U G) _⦋0⦌) : (shift G a).app _ (zeroV G) = a := by
  rw [shift_vertex]; exact zero_add _

end Shift

lemma mapπ_congr {X Y : SSet.{v}} [KanComplex X] [KanComplex Y] {n : ℕ} {x : X _⦋0⦌}
    {y : Y _⦋0⦌} {f g : X ⟶ Y} (hfg : f = g) (hf : f.app _ x = y) (hg : g.app _ x = y)
    (s : π X n x) : mapπ f hf s = mapπ g hg s := by
  subst hfg; rfl

section VertexEquiv

variable (G : SimplicialObject (ModuleCat.{v} R)) (n : ℕ)

/-- Moving a vertex to zero: `π (n+1) (U G) a ≃ π (n+1) (U G) 0`. -/
noncomputable def shiftEquiv (a : (U G) _⦋0⦌) :
    π (U G) (n + 1) a ≃ π (U G) (n + 1) (zeroV G) where
  toFun := mapπ (shift G (-a)) (shift_neg_vertex G a)
  invFun := mapπ (shift G a) (shift_zero_vertex G a)
  left_inv s := by
    rw [mapπ_comp]
    exact (mapπ_congr (by rw [shift_comp, neg_add_cancel, shift_zero]) _ rfl s).trans (mapπ_id s)
  right_inv s := by
    rw [mapπ_comp]
    exact (mapπ_congr (by rw [shift_comp, add_neg_cancel, shift_zero]) _ rfl s).trans (mapπ_id s)

lemma yoneda_shift {m : ℕ} (c : G _⦋0⦌) (f : Δ[m] ⟶ U G) :
    yonedaEquiv (f ≫ shift G c) = el G (yonedaEquiv f) + degen G m c := rfl

lemma vertex_cycle_face (a : (U G) _⦋0⦌) (p : (U G).PtSimplex (n + 1) a) (i : Fin (n + 2)) :
    (G.δ i).hom (el G (yonedaEquiv p.map) - degen G (n + 1) a) = 0 := by
  have h := cyc_face (KanCx.push (shift G (-a)) (shift_neg_vertex G a) p) i
  rw [cyc, push_map, yoneda_shift, degen_neg, ← sub_eq_add_neg] at h
  exact h

/-- **Homotopy sets at a vertex `a`**: subtract the completely degenerate simplex on `a`. -/
noncomputable def vertexEquiv (a : (U G) _⦋0⦌) : π (U G) (n + 1) a ≃ (moore G).homology (n + 1) :=
  (shiftEquiv G n a).trans (homotopyEquiv G n)

lemma vertexEquiv_mk (a : (U G) _⦋0⦌) (p : (U G).PtSimplex (n + 1) a) :
    vertexEquiv G n a (π.mk p) =
      clsOf G (el G (yonedaEquiv p.map) - degen G (n + 1) a)
        (vertex_cycle_face G n a p) := by
  change homotopyEquiv G n (π.mk (KanCx.push (shift G (-a)) (shift_neg_vertex G a) p)) = _
  rw [homotopyEquiv_mk]
  refine clsOf_congr ?_ _ _
  rw [cyc, push_map, yoneda_shift, degen_neg, ← sub_eq_add_neg]

variable {G}

lemma degen_naturality {H : SimplicialObject (ModuleCat.{v} R)} (f : G ⟶ H) (m : ℕ)
    (a : G _⦋0⦌) : (f.app _).hom (degen G m a) = degen H m ((f.app _).hom a) := by
  have := congrArg (fun φ => φ.hom a) (f.naturality (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

/-- Naturality of `vertexEquiv`. -/
lemma vertexEquiv_naturality {H : SimplicialObject (ModuleCat.{v} R)} (f : G ⟶ H)
    (a : (U G) _⦋0⦌) (s : π (U G) (n + 1) a) :
    vertexEquiv H n ((Functor.whiskerRight f (forget (ModuleCat.{v} R))).app _ a)
        (mapπ (Functor.whiskerRight f (forget (ModuleCat.{v} R))) rfl s) =
      (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{v} R)).map f)
        (n + 1)).hom (vertexEquiv G n a s) := by
  obtain ⟨p, rfl⟩ := π.mk_surjective s
  rw [mapπ_mk, vertexEquiv_mk, vertexEquiv_mk, homologyMap_clsOf _ _ _ (fun i => by
    rw [map_sub, degen_naturality]
    exact vertex_cycle_face H n _
      (KanCx.push (Functor.whiskerRight f (forget (ModuleCat.{v} R))) rfl p) i)]
  refine clsOf_congr ?_ _ _
  rw [push_map, SSet.yonedaEquiv_comp, map_sub, degen_naturality]
  rfl

end VertexEquiv

end StableAdams.ArithmeticFractureSquare.SimplicialModel
