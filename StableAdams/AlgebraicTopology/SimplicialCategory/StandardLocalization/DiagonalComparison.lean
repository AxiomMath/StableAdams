module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison maps `a` and `r` as diagonals

For an arbitrary
simplicial category `C` with a wide subcategory `W` (no model structure is used here):

* `degF 0 : C ⥤ C_0` is an isomorphism of relative categories (`unDeg0`), so the hammock map
  `H(C, W) ⟶ H(C_0, W_0)` is an isomorphism (`isIso_homMap_degF0`);
* `aBis`: the constant bisimplicial set on `H(C, W)(X, Y)` maps to the degreewise hammocks
  `q ↦ H(C_q, W_q)(X, Y)` by the constant-`q`-simplex degeneracies; its `q`-component is the
  composite of `H(C,W) ≅ H(C_0,W_0)` with `θ^* = opF (toZeroD q)` (`aBis_app_eq`);
* `aHom_eq_diag`: the map `a` is literally the diagonal of `aBis`, up to the canonical
  identifications `diag (const K) ≅ K` and `diag (q ↦ H(C_q, W_q)) ≅ D(C, W)` (both identity on
  simplices);
* `rBis`: the reductions `r_q : N Z_q(X, Y) ⟶ H(C_q, W_q)(X, Y)` form a map of bisimplicial sets
  (strict `q`-naturality, `StrictSequentialSpectrumModel.rWord_roofMap`), and `diagR_eq_diag`: `diag r_q` is
  its diagonal.
-/

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.HamDiag

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-! ### `degF 0` is an isomorphism of relative categories -/

/-- An arrow of `C_0` as a vertex of the hom simplicial set. -/
abbrev toV {X Y : Deg C 0} (g : X ⟶ Y) : sHom (unDeg X) (unDeg Y) _⦋0⦌ := g

/-- The inverse of `degF 0 : C ⥤ C_0`. -/
def unDeg0 : Deg C 0 ⥤ C where
  obj X := unDeg X
  map {X Y} g := (homEquiv' (unDeg X) (unDeg Y)).symm (toV g)
  map_id X := by
    apply (homEquiv' (unDeg X) (unDeg X)).injective
    refine (Equiv.apply_symm_apply _ _).trans ?_
    exact (homEquiv'_id (unDeg X)).symm
  map_comp {X Y Z} f g := by
    apply (homEquiv' (unDeg X) (unDeg Z)).injective
    refine (Equiv.apply_symm_apply _ _).trans ?_
    refine Eq.trans ?_ (homEquiv'_comp _ _).symm
    simp only [Equiv.apply_symm_apply]
    rfl

lemma degF0_map (X Y : C) (f : X ⟶ Y) :
    toV ((degF (C := C) 0).map f) = homEquiv' X Y f := by
  change (sHom X Y).map (toZeroD 0).op (homEquiv' X Y f) = _
  rw [toZeroD_zero]
  exact (sHom X Y).map_id_apply _ _

lemma degF0_unDeg0 : degF (C := C) 0 ⋙ unDeg0 = 𝟭 C :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq (by
    change (homEquiv' X Y).symm (toV ((degF 0).map f)) = f
    rw [degF0_map, Equiv.symm_apply_apply])

lemma unDeg0_degF0 : unDeg0 ⋙ degF (C := C) 0 = 𝟭 (Deg C 0) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq (by
    change toV ((degF 0).map ((homEquiv' (unDeg X) (unDeg Y)).symm (toV f))) = toV f
    rw [degF0_map, Equiv.apply_symm_apply])

variable (W : MorphismProperty C) [W.IsMultiplicative]

omit [W.IsMultiplicative] in
lemma unDeg0_rel : Wq W 0 ≤ W.inverseImage (unDeg0 (C := C)) := by
  rintro X Y _ ⟨f, hf, rfl⟩
  have h := congrArg (homEquiv' (unDeg X) (unDeg Y)).symm (degF0_map (unDeg X) (unDeg Y) f)
  rw [Equiv.symm_apply_apply] at h
  change W ((homEquiv' (unDeg X) (unDeg Y)).symm (toV ((degF (C := C) 0).map f)))
  convert hf using 1
  exact h

/-- **`H(C, W) ≅ H(C_0, W_0)`** along `degF 0`. -/
instance isIso_homMap_degF0 (X Y : C) :
    IsIso (homMap (degF (C := C) 0) (degF_rel W 0) X Y) := by
  refine ⟨⟨homMap unDeg0 (unDeg0_rel W) (toDeg 0 X) (toDeg 0 Y), ?_, ?_⟩⟩
  · ext n w
    let w' : RWord W n.unop.len X Y := w
    change (w'.map (degF 0) (degF_rel W 0)).map unDeg0 (unDeg0_rel W) = w'
    refine (RWord.map_map _ _ _ _ w').symm.trans ?_
    exact eq_of_heq ((map_heq_of_eq w' (V'' := W) (G := 𝟭 C) _ (fun _ _ _ h => h)
      degF0_unDeg0).trans (heq_of_eq (RWord.map_id w')))
  · ext n w
    let w' : RWord (Wq W 0) n.unop.len (toDeg 0 X) (toDeg 0 Y) := w
    change (w'.map unDeg0 (unDeg0_rel W)).map (degF 0) (degF_rel W 0) = w'
    refine (RWord.map_map _ _ _ _ w').symm.trans ?_
    exact eq_of_heq ((map_heq_of_eq w' (V'' := Wq W 0) (G := 𝟭 _) _ (fun _ _ _ h => h)
      unDeg0_degF0).trans (heq_of_eq (RWord.map_id w')))

/-! ### `a` as a diagonal -/

/-- `θ^* ∘ deg_q = deg_p` on hammocks. -/
lemma map_degF_opF {p q n : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {X Y : C}
    (w : RWord W n X Y) :
    (w.map (degF q) (degF_rel W q)).map (opF θ) (opF_rel W θ) = w.map (degF p) (degF_rel W p) := by
  rw [← RWord.map_map]
  exact eq_of_heq (map_heq_of_eq w (V'' := Wq W p) _ (degF_rel W p) (degF_opF θ))

/-- **The constant-simplex degeneracies as a map of bisimplicial sets**
`const H(C, W)(X, Y) ⟶ (q ↦ H(C_q, W_q)(X, Y))`. -/
def aBis (X Y : C) : (Functor.const SimplexCategoryᵒᵖ).obj (hom W X Y) ⟶ bisimp W X Y where
  app n := homMap (degF n.unop.len) (degF_rel W _) X Y
  naturality n m θ := by
    ext k w
    exact (map_degF_opF W θ.unop w).symm

/-- The `q`-component of `aBis` is `H(C,W) ≅ H(C_0,W_0)` followed by the constant-`q`-simplex map
`θ^* : H(C_0, W_0) ⟶ H(C_q, W_q)`. -/
lemma aBis_app_eq (q : ℕ) (X Y : C) :
    (aBis W X Y).app (op (SimplexCategory.mk q)) =
      homMap (degF 0) (degF_rel W 0) X Y ≫
        homMap (opF (toZeroD q)) (opF_rel W (toZeroD q)) (toDeg 0 X) (toDeg 0 Y) := by
  ext k w
  exact (map_degF_opF W (toZeroD q) w).symm

/-- `diag (const K) ≅ K`, the identity on simplices. -/
def constDiagIso (K : SSet.{u}) :
    Bisimplicial.diag.obj ((Functor.const SimplexCategoryᵒᵖ).obj K) ≅ K :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun θ => by
    ext x
    rfl)

/-- `diag (q ↦ H(C_q, W_q)(X, Y)) ≅ D(C, W)(X, Y)`, the identity on simplices
(`DegreewiseHammockComparison.bisimp_commute`). -/
def dIso (X Y : C) : Bisimplicial.diag.obj (bisimp W X Y) ≅ dHom W X Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {n m} θ => by
    ext w
    exact (bisimp_commute W θ.unop θ.unop w).symm)

/-- **The map `a` is the diagonal of `aBis`.** -/
theorem aHom_eq_diag (X Y : C) :
    aHom W X Y = (constDiagIso (hom W X Y)).inv ≫ Bisimplicial.diag.map (aBis W X Y) ≫
      (dIso W X Y).hom := by
  ext n w
  rfl

/-! ### `diag r_q` as a diagonal -/

section R

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv

variable {W} {TF TC : MorphismProperty C} [W.HasTwoOutOfThreeProperty] (hTF : TF ≤ W)
  (hTC : TC ≤ W) (X Y : C)

/-- **The reductions `r_q` as a map of bisimplicial sets** `N Z(X, Y) ⟶ (q ↦ H(C_q, W_q)(X, Y))`
(strictly natural in `q`). -/
def rBis : NZ TF TC X Y ⟶ bisimp W X Y where
  app n := r hTF hTC n.unop.len
  naturality n m θ := by
    ext k y
    exact rWord_roofMap hTF hTC θ.unop y

lemma rBis_app (q : ℕ) : (rBis hTF hTC X Y).app (op (SimplexCategory.mk q)) = r hTF hTC q := rfl

/-- **`diag r_q` is the diagonal of `rBis`.** -/
theorem diagR_eq_diag :
    diagR W TF TC X Y hTF hTC = Bisimplicial.diag.map (rBis hTF hTC X Y) ≫ (dIso W X Y).hom := by
  ext n y
  rfl

end R

end StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.HamDiag
