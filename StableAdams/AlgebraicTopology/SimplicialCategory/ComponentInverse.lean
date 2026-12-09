module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.KanFiberContraction
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.EdgeInverse
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory

@[expose] public section

/-!
# The component category of a simplicial category and component inverses

Composition descends to the component quotients `π₀ C(a, b)` and gives an ordinary category `π₀ C`.
In a Kan complex two vertices in the same component are joined by a single edge (reverse an edge by
the outer two-horn, concatenate by the homotopy category). Hence, if `C` is locally Kan and the vertex
`f : a → b` has a component inverse `g`, single edges join the two composites to the identities, and
composing a variable simplex with these edges gives simplicial homotopies
`f^* g^* ≃ 1`, `g^* f^* ≃ 1`, `f_* g_* ≃ 1`, `g_* f_* ≃ 1`: the maps `f^*, f_*` are simplicial homotopy
equivalences.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe v u

namespace SimpComp

open SSet Binerve QCat KanFib

/-! ### Components of a Kan complex -/

section Kan

variable {K : SSet.{u}} [KanComplex K]

lemma δ1_δ0 : stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  all_goals (ext j : 3; fin_cases j; all_goals rfl)

lemma δ0_δ0 : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  all_goals (ext j : 3; fin_cases j; all_goals rfl)

lemma δ0_σ0 : stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ := by
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
  rw [← Functor.map_comp]
  have : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ := by
    ext j : 3; fin_cases j; all_goals rfl
  rw [this, CategoryTheory.Functor.map_id]

lemma yonedaEquiv_δ {n : ℕ} (i : Fin (n + 2)) (g : (Δ[n + 1] : SSet.{u}) ⟶ K) :
    K.δ i (yonedaEquiv g) = yonedaEquiv (stdSimplex.δ i ≫ g) :=
  yonedaEquiv_naturality _ g

/-- **Reversal of an edge** in a Kan complex. -/
lemma edge_symm {x y : K _⦋0⦌} (e : K.Edge x y) : Nonempty (K.Edge y x) := by
  obtain ⟨g, α, β, h₂, h₀, h₁, -, -, -⟩ := kanComplex_edge_inverse (yonedaEquiv.symm e.edge)
  refine ⟨SSet.Edge.mk (yonedaEquiv g) ?_ ?_⟩
  · rw [yonedaEquiv_δ, ← h₀, ← Category.assoc, δ1_δ0, Category.assoc, h₂,
      stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.tgt_eq]
  · rw [yonedaEquiv_δ, ← h₀, ← Category.assoc, δ0_δ0, Category.assoc, h₁, ← Category.assoc, δ0_σ0,
      Category.id_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.src_eq]

/-- **Concatenation of edges** in a Kan complex. -/
lemma edge_trans {x y z : K _⦋0⦌} (e : K.Edge x y) (e' : K.Edge y z) : Nonempty (K.Edge x z) := by
  obtain ⟨f, -⟩ := cls_surjective (cls e ≫ cls e')
  exact ⟨f⟩

/-- **In a Kan complex vertices in the same component are joined by a single edge.** -/
theorem edge_of_π₀_eq {x y : K _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) : Nonempty (K.Edge x y) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ h => exact h
  | refl x => exact ⟨SSet.Edge.id x⟩
  | symm _ _ _ ih => exact edge_symm ih.some
  | trans _ _ _ _ _ ih ih' => exact edge_trans ih.some ih'.some

end Kan

/-! ### The component category -/

variable (O : Type u) [EnrichedCategory SSet.{v} O]

/-- **The component category** `π₀ C` (type synonym on the objects). -/
def Pi0Cat : Type u := O

instance : Category.{v} (Pi0Cat O) where
  Hom a b := π₀Hom (O := O) a b
  id a := SSet.π₀.mk (lid (O := O) 0 a)
  comp f g := π₀comp (O := O) f g
  id_comp f := by
    induction f using SSet.π₀.rec with
    | mk f => exact congrArg SSet.π₀.mk (lid_comp 0 f)
  comp_id f := by
    induction f using SSet.π₀.rec with
    | mk f => exact congrArg SSet.π₀.mk (lcomp_id 0 f)
  assoc f g h := by
    induction f using SSet.π₀.rec with
    | mk f =>
      induction g using SSet.π₀.rec with
      | mk g =>
        induction h using SSet.π₀.rec with
        | mk h => exact congrArg SSet.π₀.mk (lcomp_assoc 0 f g h)

variable {O}

/-- The hom simplicial sets. -/
abbrev H (a b : O) : SSet.{v} := EnrichedCategory.Hom (V := SSet.{v}) a b

/-! ### Pre- and postcomposition with a vertex -/

/-- `f^* : C(b, z) → C(a, z)`, `x ↦ x ∘ f`. -/
def pre {a b : O} (f : (H a b : SSet.{v}) _⦋0⦌) (z : O) : H b z ⟶ H a z :=
  lift (SSet.const f) (𝟙 _) ≫ eComp SSet.{v} a b z

/-- `f_* : C(z, a) → C(z, b)`, `x ↦ f ∘ x`. -/
def post {a b : O} (f : (H a b : SSet.{v}) _⦋0⦌) (z : O) : H z a ⟶ H z b :=
  lift (𝟙 _) (SSet.const f) ≫ eComp SSet.{v} z a b

/-- The degenerate vertex in degree `U`. -/
lemma const_app {X Y : SSet.{v}} (y : Y _⦋0⦌) {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    (SSet.const y : X ⟶ Y).app U x = Y.map (U.unop.const ⦋0⦌ 0).op y := rfl

lemma eComp_deg {a b c : O} (f : (H a b : SSet.{v}) _⦋0⦌) (g : (H b c : SSet.{v}) _⦋0⦌) (U : SimplexCategoryᵒᵖ) :
    (eComp SSet.{v} a b c).app U (((H a b : SSet.{v}).map (U.unop.const ⦋0⦌ 0).op f,
      (H b c : SSet.{v}).map (U.unop.const ⦋0⦌ 0).op g) : (H a b ⊗ H b c : SSet.{v}).obj U) =
      (H a c : SSet.{v}).map (U.unop.const ⦋0⦌ 0).op (lcomp 0 f g) :=
  (NatTrans.naturality_apply (eComp SSet.{v} a b c) (U.unop.const ⦋0⦌ 0).op
    ((f, g) : (H a b ⊗ H b c : SSet.{v}).obj (op ⦋0⦌)))

lemma lid_deg (a : O) (U : SimplexCategoryᵒᵖ) :
    (H a a : SSet.{v}).map (U.unop.const ⦋0⦌ 0).op (lid 0 a) = (eId SSet.{v} a).app U PUnit.unit :=
  (NatTrans.naturality_apply (eId SSet.{v} a) (U.unop.const ⦋0⦌ 0).op PUnit.unit).symm

lemma pre_pre {a b c : O} (f : (H a b : SSet.{v}) _⦋0⦌) (g : (H b c : SSet.{v}) _⦋0⦌) (z : O) :
    pre g z ≫ pre f z = pre (lcomp 0 f g) z := by
  ext U x
  change (eComp SSet.{v} a b z).app U (((H a b : SSet.{v}).map _ f,
    (eComp SSet.{v} b c z).app U (((H b c : SSet.{v}).map _ g, x) : (H b c ⊗ H c z : SSet.{v}).obj U)) :
      (H a b ⊗ H b z : SSet.{v}).obj U) =
    (eComp SSet.{v} a c z).app U (((H a c : SSet.{v}).map _ (lcomp 0 f g), x) : (H a c ⊗ H c z : SSet.{v}).obj U)
  rw [← eComp_deg]
  exact (congrArg (fun F => F.app U (((H a b : SSet.{v}).map (U.unop.const ⦋0⦌ 0).op f,
    ((((H b c : SSet.{v}).map (U.unop.const ⦋0⦌ 0).op g, x) : (H b c ⊗ H c z : SSet.{v}).obj U))) :
      (H a b ⊗ (H b c ⊗ H c z) : SSet.{v}).obj U)) (e_assoc SSet.{v} a b c z)).symm

lemma post_post {a b c : O} (f : (H a b : SSet.{v}) _⦋0⦌) (g : (H b c : SSet.{v}) _⦋0⦌) (z : O) :
    post f z ≫ post g z = post (lcomp 0 f g) z := by
  ext U x
  change (eComp SSet.{v} z b c).app U (((eComp SSet.{v} z a b).app U ((x, (H a b : SSet.{v}).map _ f) :
      (H z a ⊗ H a b : SSet.{v}).obj U), (H b c : SSet.{v}).map _ g) : (H z b ⊗ H b c : SSet.{v}).obj U) =
    (eComp SSet.{v} z a c).app U ((x, (H a c : SSet.{v}).map _ (lcomp 0 f g)) : (H z a ⊗ H a c : SSet.{v}).obj U)
  rw [← eComp_deg]
  exact congrArg (fun F => F.app U ((x, ((((H a b : SSet.{v}).map (U.unop.const ⦋0⦌ 0).op f,
    (H b c : SSet.{v}).map (U.unop.const ⦋0⦌ 0).op g) : (H a b ⊗ H b c : SSet.{v}).obj U))) :
      (H z a ⊗ (H a b ⊗ H b c) : SSet.{v}).obj U)) (e_assoc SSet.{v} z a b c)

lemma pre_lid (a z : O) : pre (lid 0 a) z = 𝟙 _ := by
  ext U x
  change (eComp SSet.{v} a a z).app U (((H a a : SSet.{v}).map _ (lid 0 a), x) : (H a a ⊗ H a z : SSet.{v}).obj U) = x
  rw [lid_deg]
  exact congrArg (fun F => F.app U x) (e_id_comp SSet.{v} a z)

lemma post_lid (z b : O) : post (lid 0 b) z = 𝟙 _ := by
  ext U x
  change (eComp SSet.{v} z b b).app U ((x, (H b b : SSet.{v}).map _ (lid 0 b)) : (H z b ⊗ H b b : SSet.{v}).obj U) = x
  rw [lid_deg]
  exact congrArg (fun F => F.app U x) (e_comp_id SSet.{v} z b)

/-! ### Homotopies from edges -/

lemma vtx_comp_edge {K : SSet.{v}} {p q : K _⦋0⦌} (e : K.Edge p q) (j : Fin 2) :
    (yonedaEquiv.symm e.edge).app (op ⦋0⦌) (vtx j) = K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e.edge :=
  yonedaEquiv_symm_app_objEquiv_symm e.edge _

lemma const_comp_edge₀ {X K : SSet.{v}} {p q : K _⦋0⦌} (e : K.Edge p q) :
    (SSet.const (vtx 0) : X ⟶ Δ[1]) ≫ yonedaEquiv.symm e.edge = SSet.const p := by
  ext U x
  change (yonedaEquiv.symm e.edge).app U ((Δ[1] : SSet.{v}).map (U.unop.const ⦋0⦌ 0).op (vtx 0)) =
    K.map (U.unop.const ⦋0⦌ 0).op p
  rw [NatTrans.naturality_apply, vtx_comp_edge]
  refine Eq.trans ?_ (congrArg (K.map (U.unop.const ⦋0⦌ 0).op) e.src_eq)
  congr 2
  change ConcreteCategory.hom (K.map _) = ConcreteCategory.hom (K.map (SimplexCategory.δ 1).op)
  congr 3
  ext k : 3; fin_cases k; all_goals rfl

lemma const_comp_edge₁ {X K : SSet.{v}} {p q : K _⦋0⦌} (e : K.Edge p q) :
    (SSet.const (vtx 1) : X ⟶ Δ[1]) ≫ yonedaEquiv.symm e.edge = SSet.const q := by
  ext U x
  change (yonedaEquiv.symm e.edge).app U ((Δ[1] : SSet.{v}).map (U.unop.const ⦋0⦌ 0).op (vtx 1)) =
    K.map (U.unop.const ⦋0⦌ 0).op q
  rw [NatTrans.naturality_apply, vtx_comp_edge]
  refine Eq.trans ?_ (congrArg (K.map (U.unop.const ⦋0⦌ 0).op) e.tgt_eq)
  congr 2
  change ConcreteCategory.hom (K.map _) = ConcreteCategory.hom (K.map (SimplexCategory.δ 0).op)
  congr 3
  ext k : 3; fin_cases k; all_goals rfl

/-- The homotopy `x ↦ x ∘ e(t)` along an edge `e : p → q` of `C(a, a)`. -/
def preHom {a : O} {p q : (H a a) _⦋0⦌} (e : (H a a).Edge p q) (z : O) : H a z ⊗ Δ[1] ⟶ H a z :=
  lift (snd _ _ ≫ yonedaEquiv.symm e.edge) (fst _ _) ≫ eComp SSet.{v} a a z

lemma preHom_zero {a : O} {p q : (H a a) _⦋0⦌} (e : (H a a).Edge p q) (z : O) :
    endIncl (H a z) 0 ≫ preHom e z = pre p z := by
  rw [preHom, endIncl, ← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, const_comp_edge₀]
  rfl

lemma preHom_one {a : O} {p q : (H a a) _⦋0⦌} (e : (H a a).Edge p q) (z : O) :
    endIncl (H a z) 1 ≫ preHom e z = pre q z := by
  rw [preHom, endIncl, ← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, const_comp_edge₁]
  rfl

/-- The homotopy `x ↦ e(t) ∘ x` along an edge `e : p → q` of `C(b, b)`. -/
def postHom {b : O} {p q : (H b b) _⦋0⦌} (e : (H b b).Edge p q) (z : O) : H z b ⊗ Δ[1] ⟶ H z b :=
  lift (fst _ _) (snd _ _ ≫ yonedaEquiv.symm e.edge) ≫ eComp SSet.{v} z b b

lemma postHom_zero {b : O} {p q : (H b b) _⦋0⦌} (e : (H b b).Edge p q) (z : O) :
    endIncl (H z b) 0 ≫ postHom e z = post p z := by
  rw [postHom, endIncl, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, const_comp_edge₀]
  rfl

lemma postHom_one {b : O} {p q : (H b b) _⦋0⦌} (e : (H b b).Edge p q) (z : O) :
    endIncl (H z b) 1 ≫ postHom e z = post q z := by
  rw [postHom, endIncl, ← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, const_comp_edge₁]
  rfl

end SimpComp

end StableAdams.SectionedFibrationClassification
