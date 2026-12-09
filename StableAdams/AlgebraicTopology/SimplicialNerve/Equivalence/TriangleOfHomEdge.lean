module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.VertexArrow
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vertices, edges and triangles of a coherent nerve from enriched data

For an arbitrary simplicial category `C` (objects `O : Type u`, `SSet.{v}`-enriched), coherent simplices
written as compatible cube families (`CubeNerve.ofData`): a vertex is an object; an edge is a point
`p : 𝟙 ⟶ C(E, F)`; a triangle is `p, q` and an edge `L` of `C(E, G)` from a point `r` to the composite of
`p` and `q` (the mixed interval of the inclusion-ordered thickening, oriented from `r` to the composite).
The faces of the triangle are the edges of `p`, `q`, `r`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening

namespace StableAdams.SectionedFibrationClassification

namespace CohEq

universe v u

open SSet CubeNerve Binerve SimpComp

variable {O : Type u} [EnrichedCategory SSet.{v} O]

variable (O) in
/-- Coherent `n`-simplices: enriched functors out of `T[n]`. -/
abbrev Smp (n : ℕ) : Type (max v u) := EnrichedFunctor SSet.{v} (T.{v} n) O

/-- Objects of `T[n]`. -/
abbrev tt {n : ℕ} (i : Fin (n + 1)) : T.{v} n := SimplicialThickening.mk (ULift.up i)

lemma T_le_iff {n : ℕ} (a b : T.{v} n) : a.as ≤ b.as ↔ a.as.down ≤ b.as.down := Iff.rfl

/-- **Extensionality of coherent simplices through their cube data.** -/
lemma ext_data {J : Type v} [LinearOrder J] {F G : EnrichedFunctor SSet.{v} (SimplicialThickening J) O}
    (hobj : ∀ a, F.obj a = G.obj a)
    (hf : ∀ a b (h : a.as ≤ b.as), (toData J _ F).f a b h ≫
      eqToHom (congrArg₂ (fun A B => EnrichedCategory.Hom (V := SSet.{v}) A B) (hobj a) (hobj b)) = (toData J _ G).f a b h) :
    F = G := by
  refine EnrichedFunctor.ext SSet.{v} hobj fun a b => ?_
  by_cases h : a.as ≤ b.as
  · have eF : F.map a b = (cubeIso h).hom ≫ (toData J _ F).f a b h :=
      (Iso.hom_inv_id_assoc (cubeIso h) (F.map a b)).symm
    have eG : G.map a b = (cubeIso h).hom ≫ (toData J _ G).f a b h :=
      (Iso.hom_inv_id_assoc (cubeIso h) (G.map a b)).symm
    rw [eF, eG, ← hf a b h]
    exact Category.assoc _ _ _
  · exact hom_ext_of_empty (nerve_path_empty h) _ _

lemma eId_eqToHom' {X Y : O} (h : X = Y) :
    eId SSet.{v} X ≫ eqToHom (congrArg₂ (fun A B => EnrichedCategory.Hom (V := SSet.{v}) A B) h h) = eId SSet.{v} Y := by
  subst h
  simp

lemma tt_eq {n : ℕ} {a : T.{v} n} {i : Fin (n + 1)} (h : a.as.down = i) : a = tt i := by
  obtain ⟨⟨a⟩⟩ := a
  cases h
  rfl

lemma T0_eq (a : T.{v} 0) : a = tt 0 := tt_eq (Subsingleton.elim _ _)

/-! ### Vertices -/

/-- The vertex data of an object. -/
noncomputable def vtxData (E : O) : CubeData (ULift.{v} (Fin 1)) O where
  x _ := E
  f _ _ _ := toUnit _ ≫ eId SSet.{v} E
  f_id _ := rfl
  comp a c b h₁ h₂ := by
    exfalso
    have h₁' : a.as.down < c.as.down := h₁
    have h₂' : c.as.down < b.as.down := h₂
    omega

/-- **The vertex of `N_hc C` at an object.** -/
noncomputable def vtx (E : O) : Smp O 0 := ofData _ _ (vtxData E)

/-- **Vertices of `N_hc C` are determined by their object.** -/
lemma vtx_ext {v w : Smp O 0} (h : v.obj (tt 0) = w.obj (tt 0)) : v = w := by
  have hobj : ∀ a, v.obj a = w.obj a := fun a => by rw [T0_eq a]; exact h
  refine ext_data hobj fun a b hab => ?_
  obtain rfl := T0_eq a
  obtain rfl := T0_eq b
  rw [(toData _ _ v).f_id, (toData _ _ w).f_id, Category.assoc]
  exact congrArg (toUnit _ ≫ ·) (eId_eqToHom' (hobj (tt 0)))

/-! ### Edges -/

/-- The objects of an edge. -/
def x2 (E F : O) (a : T.{v} 1) : O := ![E, F] a.as.down

lemma x2_eq (E F : O) {a : T.{v} 1} {i : Fin 2} (h : a.as.down = i) : x2 E F a = ![E, F] i := by
  rw [x2, h]

/-- The cube maps of an edge with arrow `p`. -/
noncomputable def f2 {E F : O} (p : 𝟙_ SSet.{v} ⟶ (E ⟶[SSet.{v}] F)) (a b : T.{v} 1) (h : a.as ≤ b.as) :
    Cube (Int a.as b.as) ⟶ (x2 E F a ⟶[SSet.{v}] x2 E F b) :=
  if hab : a.as.down = b.as.down then toUnit _ ≫ eId SSet.{v} (x2 E F a) ≫ eqToHom (by rw [x2, x2, hab])
  else toUnit _ ≫ p ≫ eqToHom (by
    have h' : a.as.down.val ≤ b.as.down.val := h
    have hne : a.as.down.val ≠ b.as.down.val := fun e => hab (Fin.ext e)
    have hb2 := b.as.down.isLt
    have ha : a.as.down = 0 := Fin.ext (by show a.as.down.val = 0; omega)
    have hb : b.as.down = 1 := Fin.ext (by show b.as.down.val = 1; omega)
    rw [x2_eq E F ha, x2_eq E F hb]
    rfl)

lemma f2_self {E F : O} (p : 𝟙_ SSet.{v} ⟶ (E ⟶[SSet.{v}] F)) (a : T.{v} 1) :
    f2 p a a le_rfl = toUnit _ ≫ eId SSet.{v} (x2 E F a) := by
  rw [f2, dite_eq_left rfl, eqToHom_refl, Category.comp_id]

lemma f2_01 {E F : O} (p : 𝟙_ SSet.{v} ⟶ (E ⟶[SSet.{v}] F)) (h : (tt.{v} (0 : Fin 2)).as ≤ (tt 1).as) :
    f2 p (tt 0) (tt 1) h = toUnit _ ≫ p := by
  rw [f2, dite_eq_right (by decide)]
  erw [eqToHom_refl, Category.comp_id]
  rfl

/-- The edge data of a point `p` of `C(E, F)`. -/
noncomputable def edgeData {E F : O} (p : 𝟙_ SSet.{v} ⟶ (E ⟶[SSet.{v}] F)) : CubeData (ULift.{v} (Fin 2)) O where
  x := x2 E F
  f := f2 p
  f_id a := f2_self p a
  comp a c b h₁ h₂ := by
    exfalso
    have h₁' : a.as.down < c.as.down := h₁
    have h₂' : c.as.down < b.as.down := h₂
    omega

/-- **The edge of `N_hc C` with arrow `p`.** -/
noncomputable def edgePt {E F : O} (p : 𝟙_ SSet.{v} ⟶ (E ⟶[SSet.{v}] F)) : Smp O 1 := ofData _ _ (edgeData p)

/-- The point of a vertex. -/
noncomputable def ptOf {E F : O} (f : (H E F) _⦋0⦌) : 𝟙_ SSet.{v} ⟶ (E ⟶[SSet.{v}] F) := SSet.const f

lemma ptOf_app {E F : O} (f : (H E F) _⦋0⦌) : (ptOf f).app (op ⦋0⦌) PUnit.unit = f := by
  change (H E F).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op f = f
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i : 3; exact Subsingleton.elim _ _]
  rw [op_id, Functor.map_id_apply]

/-- **The vertex arrow of the edge of `p`.** -/
lemma vArrow_edgePt {E F : O} (p : 𝟙_ SSet.{v} ⟶ (E ⟶[SSet.{v}] F)) :
    vArrow (edgePt p) = p.app (op ⦋0⦌) PUnit.unit := by
  have hle : (tt.{v} (0 : Fin 2)).as ≤ (tt 1).as := by rw [T_le_iff]; decide
  have e : (cubeIso hle).inv ≫ (edgePt p).map (tt 0) (tt 1) = f2 p (tt 0) (tt 1) hle :=
    CoherentHorn.toData_ofData_f (edgeData p) (tt 0) (tt 1) hle
  let z : (Cube (Int (tt.{v} (0 : Fin 2)).as (tt 1).as)).obj (op ⦋0⦌) := (cubeIso hle).hom.app _ pathV
  have e' := congrArg (fun φ => φ.app (op ⦋0⦌) z) e
  change ((edgePt p).map (tt 0) (tt 1)).app _ pathV = _
  rw [pathV_eq pathV, ← pathV_eq ((cubeIso hle).inv.app _ z)]
  refine e'.trans ?_
  change (f2 p (tt 0) (tt 1) hle).app _ z = _
  rw [f2_01]
  rfl

lemma edgePt_δ₁ {E F : O} (p : 𝟙_ SSet.{v} ⟶ (E ⟶[SSet.{v}] F)) : (hcNerve.{v, u} O).δ 1 (edgePt p) = vtx E :=
  vtx_ext rfl

lemma edgePt_δ₀ {E F : O} (p : 𝟙_ SSet.{v} ⟶ (E ⟶[SSet.{v}] F)) : (hcNerve.{v, u} O).δ 0 (edgePt p) = vtx F :=
  vtx_ext rfl

/-! ### Triangles -/

end CohEq

end StableAdams.SectionedFibrationClassification
