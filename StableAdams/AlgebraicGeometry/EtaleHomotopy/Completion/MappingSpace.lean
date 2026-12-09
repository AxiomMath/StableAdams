module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.GaloisAction.EtaleType

@[expose] public section

/-!
# Comparison of `ét_C(X)` and `Ét_C(X) = Map(ét_C(Spec K), ét_C(X))`

The constant-map embedding `const : ét_C(X) ⟶ Ét_C(X)` and evaluation at a vertex `e` of
`ét_C(Spec K)` satisfy `const ≫ ev_e = 𝟙`, and `const` intertwines the Galois action on
`ét_C(X)` with the conjugation action on `Ét_C(X)`. That these maps are weak equivalences uses
the contractibility of `ét_C(Spec K)` together with Kan fibrancy of `ét_C(X)`, and is not
claimed here.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
open MonoidalClosed CartesianMonoidalCategory

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

variable (E F : SSet.{u + 1})

/-- The constant-map embedding `F ⟶ Map(E, F)`. -/
noncomputable def constMap : F ⟶ (ihom E).obj F :=
  curry (snd E F)

/-- Evaluation at a vertex `e` of `E`. -/
noncomputable def evalAt (e : 𝟙_ SSet.{u + 1} ⟶ E) : (ihom E).obj F ⟶ F :=
  (λ_ _).inv ≫ (e ▷ _) ≫ (ihom.ev E).app F

/-- Evaluation is a retraction of the constant-map embedding. -/
theorem constMap_evalAt (e : 𝟙_ SSet.{u + 1} ⟶ E) : constMap E F ≫ evalAt E F e = 𝟙 F := by
  rw [constMap, evalAt, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    ← Category.assoc (_ ◁ _), whisker_exchange, Category.assoc, ← uncurry_eq, uncurry_curry,
    whiskerRight_snd, ← leftUnitor_hom, Iso.inv_hom_id]

lemma constMap_pre_map {E' F' : SSet.{u + 1}} (a : E' ⟶ E) (g : F ⟶ F') :
    constMap E F ≫ (pre a).app F ≫ (ihom E').map g = g ≫ constMap E' F' := by
  rw [constMap, constMap, ← Category.assoc, curry_pre_app, ← curry_natural_right,
    ← curry_natural_left, whiskerRight_snd, whiskerLeft_snd]

variable {K : Type u} [Field K] (Ω : Type u) [Field Ω] (C : SSet.{u} ⥤ SSet.{u})
  (XZ : SimplicialObject Scheme.{u}) [∀ n, IsLocallyNoetherian ((baseChange K XZ).obj (op n))]

end StableAdams.EtaleHomotopyType
