module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.Relations
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.HornFillers

@[expose] public section

/-!
# The underlying Kan complex of a simplicial module

For a simplicial `R`-module `G`, `U G = G ⋙ forget` is its underlying simplicial set. It is a
Kan complex (Moore's additive horn filling, `StableAdams.ArithmeticFractureSquare.HornFillers.kanComplex_moduleCat`).
This file collects the elementwise simplicial identities, the description of constant maps and
of pointed simplices at the zero vertex through their Yoneda simplices, and the translation of the
elementary relation `RelStruct₀` into an identity in `G`.
-/

open CategoryTheory Opposite Simplicial

universe u v

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

open SSet SSet.PtSimplex StableAdams.GammaSpaceHomotopyTheory

variable {R : Type u} [Ring R]

section

variable (G : SimplicialObject (ModuleCat.{v} R))

/-- The underlying simplicial set of a simplicial module. -/
abbrev U : SSet.{v} := G ⋙ forget (ModuleCat.{v} R)

/-- **Additive horn fillers**: the underlying simplicial set of a simplicial module is Kan. -/
instance kanComplex_U : KanComplex (U G) := HornFillers.kanComplex_moduleCat G

/-- The zero vertex. -/
def zeroV : (U G) _⦋0⦌ := (0 : G _⦋0⦌)

/-- The completely degenerate `m`-simplex on a vertex `a`. -/
def degen (m : ℕ) (a : G _⦋0⦌) : G _⦋m⦌ :=
  (G.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op).hom a

lemma degen_zero (a : G _⦋0⦌) : degen G 0 a = a := by
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; fin_cases i; rfl
  simp [degen, this]

lemma degen_neg (m : ℕ) (a : G _⦋0⦌) : degen G m (-a) = -degen G m a :=
  map_neg _ _

lemma degen_zero_vertex (m : ℕ) : degen G m 0 = 0 := map_zero _

lemma U_map_apply {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (y : G.obj m) :
    (U G).map g y = (G.map g).hom y := rfl

lemma U_δ_apply {m : ℕ} (i : Fin (m + 2)) (y : G _⦋m + 1⦌) :
    (U G).δ i y = (G.δ i).hom y := rfl

lemma yoneda_const {m : ℕ} (a : (U G) _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const a : Δ[m] ⟶ U G) = degen G m a := rfl

lemma yoneda_const_zero {m : ℕ} :
    SSet.yonedaEquiv (SSet.const (zeroV G) : Δ[m] ⟶ U G) = (0 : G _⦋m⦌) := degen_zero_vertex G m

end

/-! ### Elementwise simplicial identities -/

section Identities

variable {G : SimplicialObject (ModuleCat.{v} R)}

lemma δ_σ_self {n : ℕ} (i : Fin (n + 1)) (y : G _⦋n⦌) :
    (G.δ i.castSucc).hom ((G.σ i).hom y) = y := by
  have := congrArg (fun φ => φ.hom y) (SimplicialObject.δ_comp_σ_self (X := G) (i := i))
  simpa using this

lemma δ_σ_succ {n : ℕ} (i : Fin (n + 1)) (y : G _⦋n⦌) :
    (G.δ i.succ).hom ((G.σ i).hom y) = y := by
  have := congrArg (fun φ => φ.hom y) (SimplicialObject.δ_comp_σ_succ (X := G) (i := i))
  simpa using this

/-- `d_{j+1} s_0 = s_0 d_j` for `j ≥ 1`. -/
lemma δ_σ_zero_of_gt {n : ℕ} (j : Fin (n + 2)) (hj : (0 : Fin (n + 2)) < j)
    (y : G _⦋n + 1⦌) :
    (G.δ j.succ).hom ((G.σ 0).hom y) = (G.σ 0).hom ((G.δ j).hom y) := by
  have := congrArg (fun φ => φ.hom y) (SimplicialObject.δ_comp_σ_of_gt (X := G)
    (i := j) (j := 0) hj)
  simpa using this

end Identities

/-! ### Pointed simplices at zero -/

section Pointed

variable {G : SimplicialObject (ModuleCat.{v} R)} {n : ℕ}

/-- The Yoneda simplex of a pointed simplex. -/
def cyc (p : (U G).PtSimplex n (zeroV G)) : G _⦋n⦌ := SSet.yonedaEquiv p.map

lemma cyc_face (p : (U G).PtSimplex (n + 1) (zeroV G)) (i : Fin (n + 2)) :
    (G.δ i).hom (cyc p) = 0 := by
  have := congrArg SSet.yonedaEquiv (p.δ_map i)
  rw [stdSimplex.yonedaEquiv_δ_comp, yoneda_const_zero] at this
  exact this

/-- The pointed simplex at zero with Yoneda simplex `y`, all of whose faces vanish. -/
def ofCyc (y : G _⦋n + 1⦌) (hy : ∀ i, (G.δ i).hom y = 0) : (U G).PtSimplex (n + 1) (zeroV G) :=
  KanCx.Mul.ptMk (zeroV G) (SSet.yonedaEquiv.symm y) fun j => by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yoneda_const_zero]
    exact hy j

@[simp] lemma cyc_ofCyc (y : G _⦋n + 1⦌) (hy : ∀ i, (G.δ i).hom y = 0) :
    cyc (ofCyc y hy) = y := by
  simp [cyc, ofCyc]

lemma ofCyc_cyc (p : (U G).PtSimplex (n + 1) (zeroV G)) :
    ofCyc (cyc p) (cyc_face p) = p := by
  ext : 1
  simp [ofCyc, cyc]

/-- **Elementary relation in a simplicial module.** -/
lemma nonempty_relStruct₀_iff (p q : (U G).PtSimplex (n + 1) (zeroV G)) :
    Nonempty (KanCx.RelStruct₀ p q) ↔
      ∃ w : G _⦋n + 2⦌, (G.δ 0).hom w = cyc p ∧ (G.δ 1).hom w = cyc q ∧
        ∀ j : Fin (n + 3), 1 < j → (G.δ j).hom w = 0 := by
  constructor
  · rintro ⟨r⟩
    refine ⟨SSet.yonedaEquiv r.map, ?_, ?_, fun j hj => ?_⟩
    · have := congrArg SSet.yonedaEquiv r.δ_castSucc_map
      rw [stdSimplex.yonedaEquiv_δ_comp] at this
      exact this
    · have := congrArg SSet.yonedaEquiv r.δ_succ_map
      rw [stdSimplex.yonedaEquiv_δ_comp] at this
      exact this
    · have := congrArg SSet.yonedaEquiv (r.δ_map_of_gt j hj)
      rw [stdSimplex.yonedaEquiv_δ_comp, yoneda_const_zero] at this
      exact this
  · rintro ⟨w, h0, h1, h⟩
    exact ⟨{
      map := SSet.yonedaEquiv.symm w
      δ_castSucc_map := by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact h0
      δ_succ_map := by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact h1
      δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
      δ_map_of_gt := fun j hj => by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, yoneda_const_zero]
        exact h j hj }⟩

/-- **Subtracting a degeneracy**: the elementary relation between pointed simplices at zero is
the relation "the difference is `d_0` of a simplex whose other faces vanish". -/
lemma nonempty_relStruct₀_iff_boundary (p q : (U G).PtSimplex (n + 1) (zeroV G)) :
    Nonempty (KanCx.RelStruct₀ p q) ↔
      ∃ v : G _⦋n + 2⦌, (∀ i : Fin (n + 2), (G.δ i.succ).hom v = 0) ∧
        (G.δ 0).hom v = cyc p - cyc q := by
  rw [nonempty_relStruct₀_iff]
  have hσ0 : (G.δ 0).hom ((G.σ 0).hom (cyc q)) = cyc q := δ_σ_self 0 _
  have hσ1 : (G.δ 1).hom ((G.σ 0).hom (cyc q)) = cyc q := δ_σ_succ 0 _
  have hσj : ∀ j : Fin (n + 2), 0 < j → (G.δ j.succ).hom ((G.σ 0).hom (cyc q)) = 0 := by
    intro j hj
    rw [δ_σ_zero_of_gt j hj, cyc_face, map_zero]
  constructor
  · rintro ⟨w, h0, h1, h⟩
    refine ⟨w - (G.σ 0).hom (cyc q), fun i => ?_, ?_⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rw [map_sub, Fin.succ_zero_eq_one, h1, hσ1, sub_self]
      · rw [map_sub, h _ (by simp [Fin.lt_def]), hσj _ (Fin.succ_pos _), sub_self]
    · rw [map_sub, h0, hσ0]
  · rintro ⟨v, hv, h0⟩
    refine ⟨v + (G.σ 0).hom (cyc q), ?_, ?_, fun j hj => ?_⟩
    · rw [map_add, h0, hσ0, sub_add_cancel]
    · rw [map_add, ← Fin.succ_zero_eq_one, hv, Fin.succ_zero_eq_one, hσ1, zero_add]
    · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (show j ≠ 0 by rintro rfl; simp at hj)
      rw [← Fin.succ_zero_eq_one, Fin.succ_lt_succ_iff] at hj
      rw [map_add, hv, hσj _ hj, add_zero]

end Pointed

end StableAdams.ArithmeticFractureSquare.SimplicialModel
