module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.InternalRightAction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nerve maps of coordinate internal functors between action categories

A coordinate
internal functor between right actions consists of an object map `F` and arrow labels `L(x, g)`
with `F(x g) = F(x) L(x, g)`, `L(x, 1) = 1` and `L(x, g h) = L(x, g) L(x g, h)`. It acts on nerves by
`(x, g₁, …, g_r) ↦ (F x, L(x, g₁), L(x g₁, g₂), …, L(x g₁ ⋯ g_{r-1}, g_r))`, commuting with every
simplicial operator. Equivariant pairs `(f, φ)` are the case `L(x, g) = φ(g)`. Internally the maps
`X ⊗ G^r ⟶ X' ⊗ G'^r` form a map of action nerves. When `F` and `L` are simplicial, they form a map
of bisimplicial objects, hence of diagonals.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite Simplicial

universe v u

namespace StableAdams.AlgebraicPermutativeCategories

section setLevel

variable {S S' H H' : Type*} [Group H] [Group H'] (A : RightActData S H) (A' : RightActData S' H')

/-- A coordinate functor between action categories. -/
structure CoordFunctor where
  /-- the object map -/
  F : S → S'
  /-- the arrow labels -/
  L : S → H → H'
  tgt : ∀ x g, F (A.act x g) = A'.act (F x) (L x g)
  one : ∀ x, L x 1 = 1
  mul : ∀ x g h, L x (g * h) = L x g * L (A.act x g) h

variable {A A'} (Φ : CoordFunctor A A')

/-- The action on `r`-simplices: successive sources. -/
def CoordFunctor.op {r : ℕ} (p : S × (Fin r → H)) : S' × (Fin r → H') :=
  (Φ.F p.1, fun k => Φ.L (A.act p.1 (prefixProd p.2 k.castSucc)) (p.2 k))

lemma CoordFunctor.prefixProd_op {r : ℕ} (p : S × (Fin r → H)) (m : Fin (r + 1)) :
    prefixProd (Φ.op p).2 m = Φ.L p.1 (prefixProd p.2 m) := by
  induction m using Fin.induction with
  | zero => simp [Φ.one]
  | succ k ih => rw [prefixProd_succ, ih, prefixProd_succ, Φ.mul]; rfl

lemma CoordFunctor.L_quot (x : S) (a b : H) : Φ.L (A.act x a) (a⁻¹ * b) = (Φ.L x a)⁻¹ * Φ.L x b := by
  have := Φ.mul x a (a⁻¹ * b)
  rw [mul_inv_cancel_left] at this
  rw [this, inv_mul_cancel_left]

/-- Coordinate functors commute with the nerve
operators. -/
theorem CoordFunctor.op_nerveOp {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) (p : S × (Fin r → H)) :
    Φ.op (nerveOp A α p) = nerveOp A' α (Φ.op p) := by
  obtain ⟨x, g⟩ := p
  refine Prod.ext ?_ (funext fun k => ?_)
  · show Φ.F (A.act x _) = A'.act (Φ.F x) (prefixProd (Φ.op (x, g)).2 _)
    rw [Φ.tgt, Φ.prefixProd_op]
  · show Φ.L (A.act (A.act x _) (prefixProd (nerveOp A α (x, g)).2 k.castSucc)) _ =
      (prefixProd (Φ.op (x, g)).2 _)⁻¹ * prefixProd (Φ.op (x, g)).2 _
    rw [prefixProd_nerveOp, A.act_mul, mul_inv_cancel_left, Φ.prefixProd_op, Φ.prefixProd_op]
    exact Φ.L_quot x _ _

/-- An equivariant pair `(f, φ)` as a coordinate functor with labels `L(x, g) = φ(g)`. -/
def CoordFunctor.ofEquivariant (f : S → S') (φ : H →* H') (hf : ∀ x g, f (A.act x g) = A'.act (f x) (φ g)) :
    CoordFunctor A A' where
  F := f
  L _ g := φ g
  tgt := hf
  one _ := φ.map_one
  mul _ g h := φ.map_mul g h

end setLevel

section internal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
  {X G X' G' : C} [GrpObj G] [GrpObj G'] (A : InternalRightAct X G) (A' : InternalRightAct X' G')

/-- An internal coordinate functor: `F : X ⟶ X'` and labels `L : X ⊗ G ⟶ G'`. -/
structure InternalCoordFunctor where
  /-- the object map -/
  F : X ⟶ X'
  /-- the arrow labels -/
  L : X ⊗ G ⟶ G'
  tgt : ∀ {T : C} (x : T ⟶ X) (g : T ⟶ G), (lift x g ≫ A.act) ≫ F = lift (x ≫ F) (lift x g ≫ L) ≫ A'.act
  one : ∀ {T : C} (x : T ⟶ X), lift x 1 ≫ L = 1
  mul : ∀ {T : C} (x : T ⟶ X) (g h : T ⟶ G),
    lift x (g * h) ≫ L = (lift x g ≫ L) * (lift (lift x g ≫ A.act) h ≫ L)

variable {A A'} (Φ : InternalCoordFunctor A A')

/-- The coordinate functor on `T`-points. -/
def InternalCoordFunctor.pts (T : C) : CoordFunctor (A.pts T) (A'.pts T) where
  F x := x ≫ Φ.F
  L x g := lift x g ≫ Φ.L
  tgt := Φ.tgt
  one := Φ.one
  mul := Φ.mul

lemma InternalCoordFunctor.op_comp {r : ℕ} {T T' : C} (f : T' ⟶ T) (p : (T ⟶ X) × (Fin r → (T ⟶ G))) :
    (Φ.pts T').op (f ≫ p.1, fun k => f ≫ p.2 k) =
      (f ≫ ((Φ.pts T).op p).1, fun k => f ≫ ((Φ.pts T).op p).2 k) := by
  refine Prod.ext (by exact Category.assoc f p.1 Φ.F) (funext fun k => ?_)
  show lift (lift (f ≫ p.1) (prefixProd (fun k => f ≫ p.2 k) k.castSucc) ≫ A.act) (f ≫ p.2 k) ≫ Φ.L =
    f ≫ lift (lift p.1 (prefixProd p.2 k.castSucc) ≫ A.act) (p.2 k) ≫ Φ.L
  rw [← comp_prefixProd, ← comp_lift, Category.assoc, ← comp_lift_assoc]

/-- The nerve map `X ⊗ G^r ⟶ X' ⊗ G'^r`. -/
noncomputable def InternalCoordFunctor.nerveFun (r : ℕ) : nerveObj X G r ⟶ nerveObj X' G' r :=
  (nervePts _).symm ((Φ.pts _).op (nervePts _ (𝟙 _)))

lemma InternalCoordFunctor.nervePts_nerveFun {r : ℕ} {T : C} (h : T ⟶ nerveObj X G r) :
    nervePts T (h ≫ Φ.nerveFun r) = (Φ.pts T).op (nervePts T h) := by
  rw [nerveFun, nervePts_comp, Equiv.apply_symm_apply, ← Φ.op_comp, ← nervePts_comp, Category.comp_id]

/-- The nerve maps commute with the nerve
operators. -/
theorem InternalCoordFunctor.nerveFun_nerveMap {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) :
    Φ.nerveFun r ≫ nerveMap A' α = nerveMap A α ≫ Φ.nerveFun q := by
  apply (nervePts _).injective
  rw [← Category.id_comp (Φ.nerveFun r ≫ _), ← Category.assoc, nervePts_nerveMap, Φ.nervePts_nerveFun,
    ← Category.id_comp (nerveMap A α ≫ _), ← Category.assoc, Φ.nervePts_nerveFun, nervePts_nerveMap,
    CoordFunctor.op_nerveOp]

/-- The induced map of action nerves. -/
noncomputable def InternalCoordFunctor.nerveHom : actionNerve A ⟶ actionNerve A' where
  app r := Φ.nerveFun r.unop.len
  naturality _ _ α := (Φ.nerveFun_nerveMap α.unop).symm

/-- The nerve map on points: `(x, g) ↦ (F x, L(x, g₁), L(x g₁, g₂), …)`. -/
lemma InternalCoordFunctor.nerveFun_pts {r : ℕ} {T : C} (x : T ⟶ X) (g : Fin r → (T ⟶ G)) :
    nervePts T (lift x (Pi.lift g) ≫ Φ.nerveFun r) =
      (x ≫ Φ.F, fun k => lift (lift x (prefixProd g k.castSucc) ≫ A.act) (g k) ≫ Φ.L) := by
  rw [Φ.nervePts_nerveFun]
  have : nervePts T (lift x (Pi.lift g)) = (x, g) := (nervePts T).apply_symm_apply (x, g)
  rw [this]
  rfl

/-- An internal equivariant pair `(f, φ)` as an internal coordinate functor. -/
def InternalCoordFunctor.ofEquivariant (f : X ⟶ X') (φ : G ⟶ G') [IsMonHom φ]
    (hf : ∀ {T : C} (x : T ⟶ X) (g : T ⟶ G), (lift x g ≫ A.act) ≫ f = lift (x ≫ f) (g ≫ φ) ≫ A'.act) :
    InternalCoordFunctor A A' where
  F := f
  L := snd _ _ ≫ φ
  tgt x g := by rw [hf, lift_snd_assoc]
  one x := by rw [lift_snd_assoc, MonObj.one_comp]
  mul x g h := by rw [lift_snd_assoc, lift_snd_assoc, lift_snd_assoc, MonObj.mul_comp]

end internal

section bisimplicial

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
  {X X' : SimplicialObject C} {G G' : C} [GrpObj G] [GrpObj G'] (A : SimplicialRightAct X G)
  (A' : SimplicialRightAct X' G')

/-- A simplicial family of internal coordinate functors. -/
structure SimplicialCoordFunctor where
  /-- the degreewise functors -/
  Φ : ∀ s, InternalCoordFunctor (A.act s) (A'.act s)
  F_natural : ∀ {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t), (Φ s).F ≫ X'.map α = X.map α ≫ (Φ t).F
  L_natural : ∀ {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t), (X.map α ▷ G) ≫ (Φ t).L = (Φ s).L

variable {A A'} (Ψ : SimplicialCoordFunctor A A')

lemma SimplicialCoordFunctor.nerveFun_natural {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (r : ℕ) :
    (Ψ.Φ s).nerveFun r ≫ (X'.map α ▷ ∏ᶜ fun _ : Fin r => G') =
      (X.map α ▷ ∏ᶜ fun _ : Fin r => G) ≫ (Ψ.Φ t).nerveFun r := by
  apply (nervePts _).injective
  rw [← Category.id_comp ((Ψ.Φ s).nerveFun r ≫ _), ← Category.assoc, nervePts_whiskerRight,
    (Ψ.Φ s).nervePts_nerveFun, ← Category.id_comp ((X.map α ▷ _) ≫ _), ← Category.assoc,
    (Ψ.Φ t).nervePts_nerveFun, nervePts_whiskerRight]
  refine Prod.ext ?_ (funext fun k => ?_)
  · show (_ ≫ (Ψ.Φ s).F) ≫ X'.map α = (_ ≫ X.map α) ≫ (Ψ.Φ t).F
    rw [Category.assoc, Ψ.F_natural, Category.assoc]
  · show lift (lift _ (prefixProd _ k.castSucc) ≫ (A.act s).act) _ ≫ (Ψ.Φ s).L =
      lift (lift (_ ≫ X.map α) (prefixProd _ k.castSucc) ≫ (A.act t).act) _ ≫ (Ψ.Φ t).L
    rw [← Ψ.L_natural α, ← Category.assoc, lift_whiskerRight, ← A.equivariant α]

/-- A simplicial family of coordinate functors
induces a map of bisimplicial action nerves, hence of their diagonals. -/
noncomputable def SimplicialCoordFunctor.bisimplicialHom : actionBisimplicial A ⟶ actionBisimplicial A' where
  app s := (Ψ.Φ s).nerveHom
  naturality s t α := by
    ext r
    exact (Ψ.nerveFun_natural α r.unop.len).symm

/-- The induced map of diagonals. -/
noncomputable def SimplicialCoordFunctor.diagHom :
    bisimplicialDiag.obj (actionBisimplicial A) ⟶ bisimplicialDiag.obj (actionBisimplicial A') :=
  bisimplicialDiag.map Ψ.bisimplicialHom

end bisimplicial

end StableAdams.AlgebraicPermutativeCategories
