module

public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The affine free-module monad

For a commutative ring `R`, `A_R X = {a ∈ R[X] | ε(a) = 1}` with `ε(a) = Σₓ aₓ`, pushforward
on maps, unit `x ↦ [x]` and multiplication `v ↦ Σₐ vₐ a`. It is a monad on types and acts
degreewise on simplicial sets.
-/

open CategoryTheory Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Affine

variable (R : Type u) [CommRing R]

/-- The augmentation `ε(a) = Σₓ aₓ`. -/
def aug {X : Type u} (a : X →₀ R) : R := a.sum fun _ c => c

theorem aug_add {X : Type u} (a b : X →₀ R) : aug R (a + b) = aug R a + aug R b :=
  sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem aug_smul {X : Type u} (c : R) (a : X →₀ R) : aug R (c • a) = c * aug R a := by
  simp [aug, sum_smul_index, mul_sum]

theorem aug_single {X : Type u} (x : X) (c : R) : aug R (single x c) = c := by
  simp [aug]

theorem aug_mapDomain {X Y : Type u} (f : X → Y) (a : X →₀ R) :
    aug R (mapDomain f a) = aug R a :=
  sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

/-- `A_R X = {a ∈ R[X] | ε(a) = 1}`. -/
def A (X : Type u) : Type u := {a : X →₀ R // aug R a = 1}

variable {R}

/-- Pushforward `A_R f (a) = Σₓ aₓ [f x]`. -/
def Amap {X Y : Type u} (f : X → Y) (a : A R X) : A R Y :=
  ⟨mapDomain f a.1, by rw [aug_mapDomain]; exact a.2⟩

/-- The unit `η(x) = [x]`. -/
def unit {X : Type u} (x : X) : A R X := ⟨single x 1, aug_single R x 1⟩

/-- The sum `Σₐ vₐ a` as a finitely supported function. -/
def flat {X : Type u} (v : A R X →₀ R) : X →₀ R := v.sum fun a c => c • a.1

theorem flat_add {X : Type u} (v w : A R X →₀ R) : flat (v + w) = flat v + flat w :=
  sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem flat_single {X : Type u} (a : A R X) (c : R) : flat (single a c) = c • a.1 :=
  sum_single_index (zero_smul _ _)

theorem aug_flat {X : Type u} (v : A R X →₀ R) : aug R (flat v) = aug R v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [flat, aug]
  | add v w hv hw => rw [flat_add, aug_add, aug_add, hv, hw]
  | single a c => rw [flat_single, aug_smul, a.2, mul_one, aug_single]

/-- The multiplication `μ(v) = Σₐ vₐ a`. -/
def mult {X : Type u} (v : A R (A R X)) : A R X :=
  ⟨flat v.1, by rw [aug_flat]; exact v.2⟩

theorem Amap_id {X : Type u} (a : A R X) : Amap id a = a := Subtype.ext (mapDomain_id)

theorem Amap_comp {X Y Z : Type u} (f : X → Y) (g : Y → Z) (a : A R X) :
    Amap (g ∘ f) a = Amap g (Amap f a) := Subtype.ext (mapDomain_comp)

theorem Amap_unit {X Y : Type u} (f : X → Y) (x : X) : Amap f (unit (R := R) x) = unit (f x) :=
  Subtype.ext (mapDomain_single)

theorem mapDomain_flat {X Y : Type u} (f : X → Y) (v : A R X →₀ R) :
    mapDomain f (flat v) = flat (mapDomain (Amap f) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [flat]
  | add v w hv hw => rw [flat_add, mapDomain_add, hv, hw, mapDomain_add, flat_add]
  | single a c => rw [flat_single, mapDomain_single, flat_single, mapDomain_smul]; rfl

theorem Amap_mult {X Y : Type u} (f : X → Y) (v : A R (A R X)) :
    Amap f (mult v) = mult (Amap (Amap f) v) :=
  Subtype.ext (mapDomain_flat f v.1)

theorem mult_unit {X : Type u} (a : A R X) : mult (unit (R := R) a) = a := by
  apply Subtype.ext
  change flat (single a 1) = a.1
  rw [flat_single, one_smul]

theorem flat_mapDomain_unit {X : Type u} (a : X →₀ R) :
    flat (mapDomain (unit (R := R)) a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [flat]
  | add a b ha hb => rw [mapDomain_add, flat_add, ha, hb]
  | single x c => rw [mapDomain_single, flat_single]; simp [unit]

theorem mult_Amap_unit {X : Type u} (a : A R X) : mult (Amap (unit (R := R)) a) = a :=
  Subtype.ext (flat_mapDomain_unit a.1)

theorem flat_mapDomain_mult {X : Type u} (w : A R (A R X) →₀ R) :
    flat (mapDomain mult w) = flat (flat w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp [flat]
  | add v w hv hw => rw [mapDomain_add, flat_add, hv, hw, flat_add, flat_add]
  | single b c =>
    rw [mapDomain_single, flat_single, flat_single]
    change c • flat b.1 = flat (c • b.1)
    induction b.1 using Finsupp.induction_linear with
    | zero => simp [flat]
    | add v w hv hw => rw [flat_add, smul_add, hv, hw, smul_add, flat_add]
    | single a d => rw [flat_single, smul_single, flat_single, smul_smul, smul_eq_mul]

theorem mult_Amap_mult {X : Type u} (w : A R (A R (A R X))) :
    mult (Amap mult w) = mult (mult w) :=
  Subtype.ext (flat_mapDomain_mult w.1)

variable (R)

/-- `affine-free-module-monad`: the affine free-module monad on types. -/
def monad : Monad (Type u) where
  obj X := A R X
  map f := TypeCat.ofHom (Amap f)
  map_id X := by ext a; exact Amap_id a
  map_comp f g := by ext a; exact Amap_comp f g a
  η := { app := fun X => TypeCat.ofHom (unit (R := R)),
         naturality := fun X Y f => by ext x; exact (Amap_unit f x).symm }
  μ := { app := fun X => TypeCat.ofHom (mult (R := R)),
         naturality := fun X Y f => by ext v; exact (Amap_mult f v).symm }
  assoc X := by ext w; exact mult_Amap_mult w
  left_unit X := by ext a; exact mult_unit a
  right_unit X := by ext a; exact mult_Amap_unit a

/-! ### Degreewise action on simplicial sets -/

/-- A monad on `C` acts degreewise on `D ⥤ C`. -/
def Monad.postcomp {C D : Type*} [Category C] [Category D] (T : Monad C) : Monad (D ⥤ C) where
  toFunctor := (Functor.whiskeringRight D C C).obj T.toFunctor
  η := { app := fun S => Functor.whiskerLeft S T.η,
         naturality := fun X Y f => by ext d; exact T.η.naturality (f.app d) }
  μ := { app := fun S => Functor.whiskerLeft S T.μ,
         naturality := fun X Y f => by ext d; exact T.μ.naturality (f.app d) }
  assoc S := by ext d; exact T.assoc (S.obj d)
  left_unit S := by ext d; exact T.left_unit (S.obj d)
  right_unit S := by ext d; exact T.right_unit (S.obj d)

/-- The affine monad on simplicial sets, acting degreewise by pushforward. -/
def simplicialMonad : Monad SSet.{u} := Monad.postcomp (monad R)

theorem simplicialMonad_obj_obj (S : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    ((simplicialMonad R).obj S).obj n = A R (S.obj n) := rfl

theorem simplicialMonad_map_face (S : SSet.{u}) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (a : A R (S.obj m)) : ((simplicialMonad R).obj S).map θ a = Amap (S.map θ) a := rfl

end StableAdams.ArithmeticFractureSquare.Affine

end
