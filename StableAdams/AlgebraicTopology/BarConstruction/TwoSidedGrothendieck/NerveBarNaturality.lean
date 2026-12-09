module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.NerveBarComparison
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the two-sided nerve–bar comparison

For a change of base
`v : W ⥤ W'` with strict natural coefficient maps `φ : F ⟶ v.op ⋙ F'`, `ψ : G ⟶ v ⋙ G'`
(the case `v = 𝟭` is naturality in coefficient transformations):

* `qMap v φ ψ : 𝒬(F, W, G) ⥤ 𝒬(F', W', G')`, `(A, w, B) ↦ (φ A, v w, ψ B)`;
* `barMap v φ ψ : E(F, G) ⟶ E(F', G')`, `(σ, x, y) ↦ (v σ, φ x, ψ y)`;
* `chi_natural`: `diag (barMap) ≫ χ' = χ ≫ N(qMap)`.
-/

open CategoryTheory Opposite Simplicial

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.TwoSided StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.VGrid

variable {W W' : Type w} [SmallCategory W] [SmallCategory W']
  {F : Wᵒᵖ ⥤ Cat.{w, w}} {G : W ⥤ Cat.{w, w}} {F' : W'ᵒᵖ ⥤ Cat.{w, w}} {G' : W' ⥤ Cat.{w, w}}
  (v : W ⥤ W') (φ : F ⟶ v.op ⋙ F') (ψ : G ⟶ v ⋙ G')

lemma phi_nat {w w' : W} (u : w ⟶ w') :
    (F.map u.op).toFunctor ⋙ (φ.app (op w)).toFunctor =
      (φ.app (op w')).toFunctor ⋙ (F'.map (v.map u).op).toFunctor := by
  rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor]
  exact congrArg Cat.Hom.toFunctor (φ.naturality u.op)

lemma psi_nat {w w' : W} (u : w ⟶ w') :
    (G.map u).toFunctor ⋙ (ψ.app w').toFunctor =
      (ψ.app w).toFunctor ⋙ (G'.map (v.map u)).toFunctor := by
  rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor]
  exact congrArg Cat.Hom.toFunctor (ψ.naturality u)

lemma heq_map_comp_eqToHom {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x y y' : C}
    (g : x ⟶ y) (p : y = y') {c : D} (q : Φ.obj y' = c) :
    Φ.map (g ≫ eqToHom p) ≫ eqToHom q ≍ Φ.map g := by
  subst p; subst q; simp

lemma heq_eqToHom_map_comp {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x x' y : C}
    (p : x = x') (g : x' ⟶ y) {c : D} (q : c = Φ.obj x) :
    eqToHom q ≫ Φ.map (eqToHom p ≫ g) ≍ Φ.map g := by
  subst p; subst q; simp

lemma eq_H5 {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x y : C} {c d : D}
    (p : x = y) (q : Φ.obj y = c) (r : c = d) (s : Φ.obj x = d) :
    (Φ.map (eqToHom p) ≫ eqToHom q) ≫ eqToHom r = eqToHom s := by
  subst p; subst q; subst r; simp

lemma LQ1 {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x y z z' : C} (f : x ⟶ y)
    (g : y ⟶ z) (e : z = z') {c : D} (e' : Φ.obj z' = c) :
    Φ.map (f ≫ g ≫ eqToHom e) ≫ eqToHom e' ≍ Φ.map f ≫ Φ.map g := by
  subst e; subst e'; simp

lemma LQ2 {C D : Type*} [Category C] [Category D] (Ψ : C ⥤ D) {a b : D} {x y y' : C}
    (X : a ⟶ b) (e₃ : b = Ψ.obj x) (h : x ⟶ y) (e₄ : y = y') {c : D} (e₅ : Ψ.obj y' = c) :
    (X ≫ eqToHom e₃) ≫ Ψ.map (h ≫ eqToHom e₄) ≫ eqToHom e₅ ≍ X ≫ eqToHom e₃ ≫ Ψ.map h := by
  subst e₄; subst e₅; simp

lemma LQ3 {C : Type*} [Category C] {a b b' c c' : C} (X : a ⟶ b) (Z : b ⟶ c) (Z' : b' ⟶ c')
    (e₆ : b = b') (e₇ : c' = c) (hZ : Z = eqToHom e₆ ≫ Z' ≫ eqToHom e₇) :
    X ≫ Z ≍ X ≫ eqToHom e₆ ≫ Z' := by
  subst hZ; subst e₇; simp

lemma LQ4 {C D : Type*} [Category C] [Category D] (Ψ : C ⥤ D) {x x' y z : C} {a : D}
    (e : a = Ψ.obj x) (e' : x = x') (f : x' ⟶ y) (g : y ⟶ z) :
    eqToHom e ≫ Ψ.map (eqToHom e' ≫ f ≫ g) ≍ Ψ.map f ≫ Ψ.map g := by
  subst e'; subst e; simp

lemma LQ5 {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {x x' y : C} {a c d : D}
    (e : a = Φ.obj x) (e' : x = x') (Y : x' ⟶ y) (e'' : Φ.obj y = c) (T : c ⟶ d) :
    eqToHom e ≫ Φ.map (eqToHom e' ≫ Y) ≫ eqToHom e'' ≫ T ≍ Φ.map Y ≫ eqToHom e'' ≫ T := by
  subst e'; subst e; simp

lemma LQ6 {C : Type*} [Category C] {b b' c c' d : C} (Z : b ⟶ c) (Z' : b' ⟶ c') (T : c ⟶ d)
    (e₆ : b = b') (e₇ : c' = c) (hZ : Z = eqToHom e₆ ≫ Z' ≫ eqToHom e₇) :
    Z ≫ T ≍ Z' ≫ eqToHom e₇ ≫ T := by
  subst hZ; subst e₆; simp

/-- **The change-of-base functor** `𝒬(F, W, G) ⥤ 𝒬(F', W', G')`. -/
def qMap : Obj F G ⥤ Obj F' G' where
  obj X := ⟨v.obj X.w, (φ.app (op X.w)).toFunctor.obj X.A, (ψ.app X.w).toFunctor.obj X.B⟩
  map {X Y} f := ⟨v.map f.u, (φ.app (op X.w)).toFunctor.map f.a ≫
      eqToHom (Functor.congr_obj (phi_nat v φ f.u) Y.A),
    eqToHom (Functor.congr_obj (psi_nat v ψ f.u) X.B).symm ≫ (ψ.app Y.w).toFunctor.map f.b⟩
  map_id X := by
    refine hom_ext' _ _ (v.map_id _) ?_ ?_
    · exact eq_H5 (φ.app (op X.w)).toFunctor (F_id_obj X.w X.A).symm _ _
        (F_id_obj (F := F') _ _).symm
    · exact eqToHom_eqToHom_map (ψ.app X.w).toFunctor _ _ (G_id_obj X.w X.B)
  map_comp {X Y Z} f g := by
    refine eq_of_heq (hom_hext rfl rfl _ _ (heq_of_eq (v.map_comp _ _)) ?_ ?_)
    · rw [comp_a, comp_a]
      exact (LQ1 (φ.app (op X.w)).toFunctor _ _ _ _).trans
        ((LQ3 _ _ _ _ _ (Functor.congr_hom (phi_nat v φ f.u) g.a)).trans
        (LQ2 (F'.map (v.map f.u).op).toFunctor _ _ _ _ _).symm)
    · rw [comp_b, comp_b]
      exact (LQ4 (ψ.app Z.w).toFunctor _ _ _ _).trans
        ((LQ6 _ _ _ _ _ (Functor.congr_hom (psi_nat v ψ g.u) f.b)).trans
        (LQ5 (G'.map (v.map g.u)).toFunctor _ _ _ _ _).symm)

/-- The map of two-sided bars, `(σ, x, y) ↦ (v σ, φ x, ψ y)`. -/
def barMapE {n m : ℕ} (e : E F G n m) : E F' G' n m :=
  ⟨e.1 ⋙ v, e.2.1 ⋙ (φ.app (op (e.1.obj (Fin.last n)))).toFunctor,
    e.2.2 ⋙ (ψ.app (e.1.obj 0)).toFunctor⟩

lemma barMapE_outer {n n' m : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n)
    (e : E F G n m) : barMapE v φ ψ (outerMap θ e) = outerMap θ (barMapE v φ ψ e) := by
  rcases e with ⟨σ, x, y⟩
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · exact congrArg (x ⋙ ·) (phi_nat v φ (lastArr σ θ))
  · exact congrArg (y ⋙ ·) (psi_nat v ψ (firstArr σ θ))

/-- **The map of two-sided bars** induced by a change of base. -/
def barMap : bar F G ⟶ bar F' G' where
  app N :=
    { app := fun M => TypeCat.ofHom fun e => barMapE v φ ψ e
      naturality := fun _ _ _ => rfl }
  naturality N N' θ := by
    ext M e
    exact barMapE_outer v φ ψ θ.unop e

lemma chi_natural_obj {n : ℕ} (e : E F G n n) (i : Fin (n + 1)) :
    ((chi F' G').app (op (SimplexCategory.mk n)) (barMapE v φ ψ e)).obj i =
      ((chi F G).app (op (SimplexCategory.mk n)) e ⋙ qMap v φ ψ).obj i :=
  obj_ext' rfl
    (heq_of_eq (Functor.congr_obj (phi_nat v φ (e.1.map (homOfLE (Fin.le_last i)))) _).symm)
    (heq_of_eq (Functor.congr_obj (psi_nat v ψ (e.1.map (homOfLE (Fin.zero_le i)))) _).symm)

/-- **Naturality of `χ`** in a change of base `v` with strict natural coefficient maps
`φ : F ⟶ F' v^op`, `ψ : G ⟶ G' v` (for `v = 𝟭`: in coefficient transformations). -/
theorem chi_natural :
    StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (barMap v φ ψ) ≫ chi F' G' =
      chi F G ≫ nerveMap (qMap v φ ψ) := by
  ext N e
  induction N using Opposite.rec with | op N => ?_
  obtain ⟨n⟩ := N
  refine CategoryTheory.Functor.hext (chi_natural_obj v φ ψ e) fun i i' f => ?_
  refine (heq_of_eq (chi_map F' G' (barMapE v φ ψ e) f)).trans ?_
  refine HEq.trans ?_ (heq_of_eq (congrArg (qMap v φ ψ).map (chi_map F G e f))).symm
  refine hom_hext (chi_natural_obj v φ ψ e i).symm.symm (chi_natural_obj v φ ψ e i').symm.symm
    _ _ HEq.rfl ?_ ?_
  · refine (comp_eqToHom_heq _ _).trans (HEq.trans ?_ (heq_map_comp_eqToHom _ _ _ _).symm)
    exact (heq_of_functor_eq (phi_nat v φ (e.1.map (homOfLE (Fin.le_last i)))) _).symm
  · refine (eqToHom_comp_heq _ _).trans (HEq.trans ?_
      (heq_eqToHom_map_comp (ψ.app (e.1.obj i')).toFunctor _ _ _).symm)
    exact (heq_of_functor_eq (psi_nat v ψ (e.1.map (homOfLE (Fin.zero_le i')))) _).symm

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar
