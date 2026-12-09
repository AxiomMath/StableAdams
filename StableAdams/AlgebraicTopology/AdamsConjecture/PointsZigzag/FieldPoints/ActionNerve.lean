module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.CoordinateFunctor
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of internal action nerves

For a right action `A` of a group `H` on a set `S` (`RightActData`), the nerve `ptNerve A` is the
simplicial set with `r`-simplices `S × H^r` and the prefix-product operators `nerveOp` of the
model; coordinate functors act on it (`CoordFunctor.ptNerveHom`). A simplicial family of actions on a
simplicial set (`SimpActData`) has the diagonal nerve `ptDiag`, with `s`-simplices `X_s × H^s`.

For a simplicial internal right action `A` in a cartesian category `C` and a test object `T`, the
`T`-points of the diagonal of the bisimplicial action nerve are **literally** the diagonal nerve of
the action on `T`-points (`ptsData`): `diagPtsIso A T`, componentwise `nervePts`, natural in
simplicial coordinate functors (`diagPtsIso_diagHom`). This is the shape of every full and rigid
action nerve `D_J^S` of a graded permutative category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  Simplicial StableAdams.AlgebraicPermutativeCategories

universe v u w

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-! ### Set-level nerves -/

section setLevel

variable {S S' S'' : Type w} {H H' H'' : Type w} [Group H] [Group H'] [Group H'']

/-- **The nerve of a right action** as a simplicial set: `r`-simplices `S × H^r`. -/
def ptNerve (A : RightActData S H) : SSet.{w} where
  obj r := S × (Fin r.unop.len → H)
  map α := TypeCat.ofHom (nerveOp A α.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun p => nerveOp_id A p
  map_comp α β := ConcreteCategory.hom_ext _ _ fun p => nerveOp_comp A β.unop α.unop p

@[simp] lemma ptNerve_map_apply (A : RightActData S H) {r r' : SimplexCategoryᵒᵖ} (α : r ⟶ r')
    (p : S × (Fin r.unop.len → H)) : (ptNerve A).map α p = nerveOp A α.unop p := rfl

variable {A : RightActData S H} {A' : RightActData S' H'} {A'' : RightActData S'' H''}

/-- **The nerve map of a coordinate functor.** -/
def ptNerveHom (Φ : CoordFunctor A A') : ptNerve A ⟶ ptNerve A' where
  app _ := TypeCat.ofHom Φ.op
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun p => Φ.op_nerveOp α.unop p

@[simp] lemma ptNerveHom_app (Φ : CoordFunctor A A') (r : SimplexCategoryᵒᵖ)
    (p : S × (Fin r.unop.len → H)) : ((ptNerveHom Φ).app r) p = Φ.op p := rfl

/-- Composition of coordinate functors. -/
def coordComp (Φ : CoordFunctor A A') (Ψ : CoordFunctor A' A'') : CoordFunctor A A'' where
  F x := Ψ.F (Φ.F x)
  L x g := Ψ.L (Φ.F x) (Φ.L x g)
  tgt x g := by rw [Φ.tgt, Ψ.tgt]
  one x := by rw [Φ.one, Ψ.one]
  mul x g h := by rw [Φ.mul, Ψ.mul, Φ.tgt]

/-- A simplicial family of right actions of a constant group on a simplicial set. -/
structure SimpActData (X : SimplexCategoryᵒᵖ ⥤ Type w) (H : Type w) [Group H] where
  /-- the degreewise actions -/
  act : ∀ s, RightActData (X.obj s) H
  equivariant : ∀ {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (x : X.obj s) (g : H),
    X.map α ((act s).act x g) = (act t).act (X.map α x) g

variable {X : SimplexCategoryᵒᵖ ⥤ Type w} (D : SimpActData X H)

lemma SimpActData.nerveOp_map {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) {q r : ℕ} (c : ⦋q⦌ ⟶ ⦋r⦌)
    (p : X.obj s × (Fin r → H)) :
    nerveOp (D.act t) c (X.map α p.1, p.2) =
      (X.map α (nerveOp (D.act s) c p).1, (nerveOp (D.act s) c p).2) :=
  Prod.ext (D.equivariant α _ _).symm rfl

/-- **The diagonal action nerve**: `s`-simplices `X_s × H^s`, operator `(x, g) ↦ nerveOp α (X.map α x, g)`. -/
def ptDiag : SSet.{w} where
  obj s := X.obj s × (Fin s.unop.len → H)
  map {s t} α := TypeCat.ofHom fun p => nerveOp (D.act t) α.unop (X.map α p.1, p.2)
  map_id s := ConcreteCategory.hom_ext _ _ fun p => by
    change nerveOp (D.act s) (𝟙 _) (X.map (𝟙 s) p.1, p.2) = p
    rw [X.map_id]
    exact nerveOp_id _ p
  map_comp {s t u} α β := ConcreteCategory.hom_ext _ _ fun p => by
    change nerveOp (D.act u) (β.unop ≫ α.unop) (X.map (α ≫ β) p.1, p.2) =
      nerveOp (D.act u) β.unop (X.map β (nerveOp (D.act t) α.unop (X.map α p.1, p.2)).1,
        (nerveOp (D.act t) α.unop (X.map α p.1, p.2)).2)
    rw [nerveOp_comp, ← D.nerveOp_map β α.unop, X.map_comp]
    rfl

@[simp] lemma ptDiag_map_apply {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (p : X.obj s × (Fin s.unop.len → H)) :
    (ptDiag D).map α p = nerveOp (D.act t) α.unop (X.map α p.1, p.2) := rfl

variable {X' : SimplexCategoryᵒᵖ ⥤ Type w} {D' : SimpActData X' H'}

/-- A simplicial family of coordinate functors between simplicial actions. -/
structure SimpCoord (D : SimpActData X H) (D' : SimpActData X' H') where
  /-- the degreewise coordinate functors -/
  Φ : ∀ s, CoordFunctor (D.act s) (D'.act s)
  F_natural : ∀ {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (x : X.obj s), X'.map α ((Φ s).F x) = (Φ t).F (X.map α x)
  L_natural : ∀ {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (x : X.obj s) (g : H), (Φ t).L (X.map α x) g = (Φ s).L x g

/-- **The diagonal nerve map of a simplicial family of coordinate functors.** -/
def SimpCoord.ptDiagHom (Ψ : SimpCoord D D') : ptDiag D ⟶ ptDiag D' where
  app s := TypeCat.ofHom (Ψ.Φ s).op
  naturality {s t} α := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨x, g⟩ := p
    change (Ψ.Φ t).op (nerveOp (D.act t) α.unop (X.map α x, g)) =
      nerveOp (D'.act t) α.unop (X'.map α ((Ψ.Φ s).op (x, g)).1, ((Ψ.Φ s).op (x, g)).2)
    rw [CoordFunctor.op_nerveOp]
    congr 1
    refine Prod.ext (Ψ.F_natural α x).symm (funext fun k => ?_)
    change (Ψ.Φ t).L ((D.act t).act (X.map α x) (prefixProd g k.castSucc)) (g k) =
      (Ψ.Φ s).L ((D.act s).act x (prefixProd g k.castSucc)) (g k)
    rw [← D.equivariant, Ψ.L_natural]

@[simp] lemma SimpCoord.ptDiagHom_app (Ψ : SimpCoord D D') (s : SimplexCategoryᵒᵖ)
    (p : X.obj s × (Fin s.unop.len → H)) : (Ψ.ptDiagHom.app s) p = (Ψ.Φ s).op p := rfl

end setLevel

/-! ### Points of diagonal action nerves -/

section diag

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
  {X X' : SimplicialObject C} {G G' : C} [GrpObj G] [GrpObj G'] (A : SimplicialRightAct X G)
  (A' : SimplicialRightAct X' G')

/-- The action on `T`-points of a simplicial action. -/
def ptsData (T : C) : SimpActData (X ⋙ coyoneda.obj (op T)) (T ⟶ G) where
  act s := (A.act s).pts T
  equivariant α x g := A.equivariant α x g

lemma diag_map_eq {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) :
    (bisimplicialDiag.obj (actionBisimplicial A)).map α =
      (X.map α ▷ ∏ᶜ fun _ : Fin s.unop.len => G) ≫ nerveMap (A.act t) α.unop := rfl

/-- **The `T`-points of the diagonal action nerve are the diagonal nerve of the action on `T`-points.** -/
def diagPtsIso (T : C) :
    bisimplicialDiag.obj (actionBisimplicial A) ⋙ coyoneda.obj (op T) ≅ ptDiag (ptsData A T) :=
  NatIso.ofComponents (fun s => (nervePts (X := X.obj s) (G := G) (r := s.unop.len) T).toIso)
    fun {s t} α => by
      ext h
      have key : ∀ h' : T ⟶ nerveObj (X.obj s) G s.unop.len,
          nervePts T ((h' ≫ (X.map α ▷ ∏ᶜ fun _ : Fin s.unop.len => G)) ≫ nerveMap (A.act t) α.unop) =
            nerveOp ((A.act t).pts T) α.unop ((nervePts T h').1 ≫ X.map α, (nervePts T h').2) := fun h' => by
        rw [nervePts_nerveMap, nervePts_whiskerRight]
      exact (congrArg (nervePts T) (Category.assoc _ _ _).symm).trans (key h)

lemma diagPtsIso_hom_app (T : C) (s : SimplexCategoryᵒᵖ)
    (h : T ⟶ nerveObj (X.obj s) G s.unop.len) : ((diagPtsIso A T).hom.app s) h = nervePts T h := rfl

variable {A A'}

/-- The simplicial coordinate functor on `T`-points. -/
def ptsCoord (Ψ : SimplicialCoordFunctor A A') (T : C) :
    SimpCoord (ptsData A T) (ptsData A' T) where
  Φ s := (Ψ.Φ s).pts T
  F_natural α x := by
    change (x ≫ (Ψ.Φ _).F) ≫ X'.map α = (x ≫ X.map α) ≫ (Ψ.Φ _).F
    rw [Category.assoc, Ψ.F_natural, Category.assoc]
  L_natural α x g := by
    change lift (x ≫ X.map α) g ≫ (Ψ.Φ _).L = lift x g ≫ (Ψ.Φ _).L
    rw [← Ψ.L_natural α, ← Category.assoc, lift_whiskerRight]

/-- **Naturality of the diagonal points in simplicial coordinate functors** (May maps, rigid
insertions and retractions, and the maps induced by functors are all of this form). -/
theorem diagPtsIso_diagHom (Ψ : SimplicialCoordFunctor A A') (T : C) :
    Functor.whiskerRight Ψ.diagHom (coyoneda.obj (op T)) ≫ (diagPtsIso A' T).hom =
      (diagPtsIso A T).hom ≫ (ptsCoord Ψ T).ptDiagHom := by
  ext s h
  exact (Ψ.Φ s).nervePts_nerveFun h

end diag

end StableAdams.ArithmeticFractureSquare.PointNerve
