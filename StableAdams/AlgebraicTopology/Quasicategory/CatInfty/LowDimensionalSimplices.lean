module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubeFamily
public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Enrichment
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Low-dimensional simplices of `Cat_∞` from enriched data

Vertices, edges and triangles of the coherent nerve `Cat_∞ = N_hc(QCatObj)` written as compatible cube
families (`CubeNerve.ofData`): a vertex is an object; an edge is a point `p : 𝟙 ⟶ 𝒞(E, F)`; a triangle
is `p, q`, a point `r` and an edge `L` of `𝒞(E, G)` from `r` to the composite of `p` and `q`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening

namespace StableAdams.SectionedFibrationClassification

namespace QCatEnr

universe u

open SSet CubeNerve Binerve

/-- Coherent `n`-simplices: enriched functors out of `T[n]` (definitionally the `n`-simplices of `Cat_∞`). -/
abbrev Smp (n : ℕ) : Type (u + 1) := EnrichedFunctor SSet.{u} (T.{u} n) QCatObj.{u}

/-- Objects of `T[n]`. -/
abbrev tt {n : ℕ} (i : Fin (n + 1)) : T.{u} n := SimplicialThickening.mk (ULift.up i)

lemma T_le_iff {n : ℕ} (a b : T.{u} n) : a.as ≤ b.as ↔ a.as.down ≤ b.as.down := Iff.rfl

/-- **Extensionality of coherent simplices through their cube data.** -/
lemma ext_data {J : Type u} [LinearOrder J] {F G : EnrichedFunctor SSet.{u} (SimplicialThickening J) QCatObj.{u}}
    (hobj : ∀ a, F.obj a = G.obj a)
    (hf : ∀ a b (h : a.as ≤ b.as), (toData J _ F).f a b h ≫
      eqToHom (congrArg₂ (fun A B => EnrichedCategory.Hom (V := SSet.{u}) A B) (hobj a) (hobj b)) = (toData J _ G).f a b h) :
    F = G := by
  refine EnrichedFunctor.ext SSet.{u} hobj fun a b => ?_
  by_cases h : a.as ≤ b.as
  · have eF : F.map a b = (cubeIso h).hom ≫ (toData J _ F).f a b h :=
      (Iso.hom_inv_id_assoc (cubeIso h) (F.map a b)).symm
    have eG : G.map a b = (cubeIso h).hom ≫ (toData J _ G).f a b h :=
      (Iso.hom_inv_id_assoc (cubeIso h) (G.map a b)).symm
    rw [eF, eG, ← hf a b h]
    exact Category.assoc _ _ _
  · exact hom_ext_of_empty (nerve_path_empty h) _ _

/-! ### Vertices -/

/-- The vertex data of an object. -/
noncomputable def vtxData (E : QCatObj.{u}) : CubeData (ULift.{u} (Fin 1)) QCatObj.{u} where
  x _ := E
  f _ _ _ := toUnit _ ≫ eId SSet.{u} E
  f_id _ := rfl
  comp a c b h₁ h₂ := by
    exfalso
    have h₁' : a.as.down < c.as.down := h₁
    have h₂' : c.as.down < b.as.down := h₂
    omega

/-- **The vertex of `Cat_∞` at an object.** -/
noncomputable def vtx (E : QCatObj.{u}) : Smp.{u} 0 := ofData _ _ (vtxData E)

/-! ### Edges -/

/-- The objects of an edge. -/
def x2 (E F : QCatObj.{u}) (a : T.{u} 1) : QCatObj.{u} := ![E, F] a.as.down

lemma tt_eq {n : ℕ} {a : T.{u} n} {i : Fin (n + 1)} (h : a.as.down = i) : a = tt i := by
  obtain ⟨⟨a⟩⟩ := a
  cases h
  rfl

lemma x2_eq (E F : QCatObj.{u}) {a : T.{u} 1} {i : Fin 2} (h : a.as.down = i) : x2 E F a = ![E, F] i := by
  rw [x2, h]

/-- The cube maps of an edge with arrow `p`. -/
noncomputable def f2 {E F : QCatObj.{u}} (p : 𝟙_ SSet.{u} ⟶ (E ⟶[SSet.{u}] F)) (a b : T.{u} 1) (h : a.as ≤ b.as) :
    Cube (Int a.as b.as) ⟶ (x2 E F a ⟶[SSet.{u}] x2 E F b) :=
  if hab : a.as.down = b.as.down then toUnit _ ≫ eId SSet.{u} (x2 E F a) ≫ eqToHom (by rw [x2, x2, hab])
  else toUnit _ ≫ p ≫ eqToHom (by
    have h' : a.as.down.val ≤ b.as.down.val := h
    have hne : a.as.down.val ≠ b.as.down.val := fun e => hab (Fin.ext e)
    have hb2 := b.as.down.isLt
    have ha : a.as.down = 0 := Fin.ext (by show a.as.down.val = 0; omega)
    have hb : b.as.down = 1 := Fin.ext (by show b.as.down.val = 1; omega)
    rw [x2_eq E F ha, x2_eq E F hb]
    rfl)

lemma f2_self {E F : QCatObj.{u}} (p : 𝟙_ SSet.{u} ⟶ (E ⟶[SSet.{u}] F)) (a : T.{u} 1) :
    f2 p a a le_rfl = toUnit _ ≫ eId SSet.{u} (x2 E F a) := by
  rw [f2, dite_eq_left rfl, eqToHom_refl, Category.comp_id]

/-- The edge data of a point `p` of `𝒞(E, F)`. -/
noncomputable def edgeData {E F : QCatObj.{u}} (p : 𝟙_ SSet.{u} ⟶ (E ⟶[SSet.{u}] F)) :
    CubeData (ULift.{u} (Fin 2)) QCatObj.{u} where
  x := x2 E F
  f := f2 p
  f_id a := f2_self p a
  comp a c b h₁ h₂ := by
    exfalso
    have h₁' : a.as.down < c.as.down := h₁
    have h₂' : c.as.down < b.as.down := h₂
    omega

/-- **The edge of `Cat_∞` with arrow `p`.** -/
noncomputable def edgePt {E F : QCatObj.{u}} (p : 𝟙_ SSet.{u} ⟶ (E ⟶[SSet.{u}] F)) : Smp.{u} 1 :=
  ofData _ _ (edgeData p)

/-! ### Arrows of edges -/

end QCatEnr

end StableAdams.SectionedFibrationClassification
