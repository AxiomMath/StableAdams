module

public import StableAdams.AlgebraicTopology.BarConstruction.Monad.SimplicialObject
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Functoriality of the two-sided bar

* `RMod.comp G`: postcomposing a right module with a functor, and `barCompIso`:
  `B(F ⋙ G, D, X) ≅ B(F, D, X) ⋙ G`, with identity components;
* `RHom`: maps of right modules, and the induced map of bars `barMapR`;
* `barMapX f`: the map of bars induced by a map of algebras, assembled into the functor `barFun`.
-/

open CategoryTheory Opposite Simplicial

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar

variable {C : Type u₁} [Category.{v₁} C] {D : Monad C} (X : D.Algebra)
  {A : Type u₂} [Category.{v₂} A] (Mo : RMod D A)

/-! ### Postcomposition -/

/-- Postcompose a right module with a functor. -/
def RMod.comp {A' : Type u₃} [Category.{v₃} A'] (G : A ⥤ A') : RMod D A' where
  F := Mo.F ⋙ G
  ρ c := G.map (Mo.ρ c)
  nat f := by
    change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp, Mo.nat]
  unit c := by
    change G.map _ ≫ G.map _ = _
    rw [← G.map_comp, Mo.unit, G.map_id]; rfl
  assoc c := by
    change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp, Mo.assoc]

lemma Act_succ_of_ne (q p : ℕ) (g : Fin (q + 1) → Fin (p + 2)) (h0 : g 0 ≠ 0) :
    Act X Mo (q + 1) p g = Mo.F.map (M X (q + 1) p (dec g)) := by
  change (if g 0 = 0 then _ else _) = _
  rw [ite_eq_right h0]

lemma Act_comp_functor {A' : Type u₃} [Category.{v₃} A'] (G : A ⥤ A') :
    ∀ (q p : ℕ) (g : Fin q → Fin (p + 2)), Act X (Mo.comp G) q p g = G.map (Act X Mo q p g)
  | 0, p, g => rfl
  | q + 1, p, g => by
    by_cases h0 : g 0 = 0
    · rw [Act_succ_of_eq X _ q p g h0, Act_succ_of_eq X _ q p g h0, G.map_comp,
        Act_comp_functor G q p]; rfl
    · rw [Act_succ_of_ne X _ q p g h0, Act_succ_of_ne X _ q p g h0]; rfl

/-- **`B(F ⋙ G, D, X) = B(F, D, X) ⋙ G`**, with identity components. -/
def barCompIso {A' : Type u₃} [Category.{v₃} A'] (G : A ⥤ A') :
    bar X (Mo.comp G) ≅ bar X Mo ⋙ G :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun θ => by
    change Act X (Mo.comp G) _ _ _ ≫ 𝟙 _ = 𝟙 _ ≫ G.map (Act X Mo _ _ _)
    rw [Category.comp_id, Category.id_comp]
    exact Act_comp_functor X Mo G _ _ _

lemma barCompIso_hom_app {A' : Type u₃} [Category.{v₃} A'] (G : A ⥤ A') (n : SimplexCategoryᵒᵖ) :
    (barCompIso X Mo G).hom.app n = 𝟙 _ := rfl

/-! ### Maps of modules -/

/-- A map of right modules. -/
structure RHom (Mo Mo' : RMod D A) where
  /-- Components. -/
  app : ∀ c : C, Mo.F.obj c ⟶ Mo'.F.obj c
  nat : ∀ {c c' : C} (f : c ⟶ c'), Mo.F.map f ≫ app c' = app c ≫ Mo'.F.map f
  comm : ∀ c : C, Mo.ρ c ≫ app c = app (D.obj c) ≫ Mo'.ρ c

variable {Mo}

lemma Act_RHom {Mo' : RMod D A} (φ : RHom Mo Mo') :
    ∀ (q p : ℕ) (g : Fin q → Fin (p + 2)),
      Act X Mo q p g ≫ φ.app (pw D p X.A) = φ.app (pw D q X.A) ≫ Act X Mo' q p g
  | 0, p, g => φ.nat _
  | q + 1, p, g => by
    by_cases h0 : g 0 = 0
    · rw [Act_succ_of_eq X _ q p g h0, Act_succ_of_eq X _ q p g h0, Category.assoc,
        Act_RHom φ q p, ← Category.assoc, φ.comm, Category.assoc]
    · rw [Act_succ_of_ne X _ q p g h0, Act_succ_of_ne X _ q p g h0, φ.nat]

/-- **The map of bars induced by a map of modules.** -/
def barMapR {Mo' : RMod D A} (φ : RHom Mo Mo') : bar X Mo ⟶ bar X Mo' where
  app n := φ.app (pw D n.unop.len X.A)
  naturality _ _ _ := Act_RHom X φ _ _ _

lemma barMapR_app {Mo' : RMod D A} (φ : RHom Mo Mo') (q : ℕ) :
    (barMapR X φ).app (op (SimplexCategory.mk q)) = φ.app (pw D q X.A) := rfl

variable (Mo)

/-! ### Maps of algebras -/

variable {X} {Y : D.Algebra} (f : X ⟶ Y)

lemma up_pwm (p : ℕ) : f.f ≫ up D p Y.A = up D p X.A ≫ pwm D p f.f := up_nat D p f.f

lemma M_pwm : ∀ (q p : ℕ) (h : Fin q → Fin (p + 1)),
    M X q p h ≫ pwm D p f.f = pwm D q f.f ≫ M Y q p h
  | 0, p, h => (up_pwm f p).symm
  | q + 1, 0, h => by
    have ih := M_pwm q 0 (fun i => h i.succ)
    rw [pwm_zero] at ih
    rw [M_succ_zero, M_succ_zero, Category.assoc, pwm_zero, ← f.h, ← Category.assoc,
      ← Category.assoc, ← D.map_comp, ih, D.map_comp, pwm_succ]
  | q + 1, p + 1, h => by
    by_cases h0 : h 0 = 0
    · rw [M_succ_succ_of_eq X q p h h0, M_succ_succ_of_eq Y q p h h0, Category.assoc, pwm_succ,
        mu_nat, ← Category.assoc, ← Category.assoc, ← D.map_comp, ← pwm_succ, M_pwm q (p + 1),
        D.map_comp, pwm_succ, Category.assoc]
    · rw [M_succ_succ_of_ne X q p h h0, M_succ_succ_of_ne Y q p h h0, Category.assoc, pwm_succ,
        eta_nat, ← Category.assoc, M_pwm (q + 1) p, Category.assoc]

lemma Act_pwm : ∀ (q p : ℕ) (g : Fin q → Fin (p + 2)),
    Act X Mo q p g ≫ Mo.F.map (pwm D p f.f) = Mo.F.map (pwm D q f.f) ≫ Act Y Mo q p g
  | 0, p, g => by
    change Mo.F.map _ ≫ _ = _ ≫ Mo.F.map _
    rw [← Mo.F.map_comp, ← Mo.F.map_comp, ← up_pwm f p]; rfl
  | q + 1, p, g => by
    by_cases h0 : g 0 = 0
    · rw [Act_succ_of_eq X _ q p g h0, Act_succ_of_eq Y _ q p g h0, Category.assoc,
        Act_pwm q p, pwm_succ, ← Category.assoc, ← Mo.nat, Category.assoc]
    · rw [Act_succ_of_ne X _ q p g h0, Act_succ_of_ne Y _ q p g h0, ← Mo.F.map_comp,
        ← Mo.F.map_comp, M_pwm f (q + 1) p]

/-- **The map of bars induced by a map of algebras.** -/
def barMapX : bar X Mo ⟶ bar Y Mo where
  app n := Mo.F.map (pwm D n.unop.len f.f)
  naturality _ _ _ := Act_pwm Mo f _ _ _

lemma barMapX_app (q : ℕ) :
    (barMapX Mo f).app (op (SimplexCategory.mk q)) = Mo.F.map (pwm D q f.f) := rfl

lemma barMapX_id : barMapX Mo (𝟙 X) = 𝟙 _ := by
  ext n
  change Mo.F.map (pwm D _ (𝟙 X.A)) = _
  rw [pwm_id, Mo.F.map_id]; rfl

lemma barMapX_comp {Z : D.Algebra} (g : Y ⟶ Z) :
    barMapX Mo (f ≫ g) = barMapX Mo f ≫ barMapX Mo g := by
  ext n
  change Mo.F.map (pwm D _ (f.f ≫ g.f)) = Mo.F.map _ ≫ Mo.F.map _
  rw [pwm_comp, Mo.F.map_comp]

/-- `B(F, D, -)` as a functor of the algebra. -/
def barFun : D.Algebra ⥤ SimplicialObject A where
  obj X := bar X Mo
  map f := barMapX Mo f
  map_id _ := barMapX_id Mo
  map_comp f g := barMapX_comp Mo f g

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar
