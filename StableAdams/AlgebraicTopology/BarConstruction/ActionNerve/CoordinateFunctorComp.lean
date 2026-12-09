module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.CoordinateFunctor
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identities and composition of coordinate functors and their nerve maps

Coordinate functors between right actions compose by
`(Ψ ∘ Φ)(x) = Ψ(Φ x)`, `L_{Ψ∘Φ}(x, g) = L_Ψ(Φ x, L_Φ(x, g))`, with the identity `(x, g) ↦ (x, g)`.
The induced maps on represented action nerves, bisimplicial nerves and diagonals are functorial.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite Simplicial

universe v u

namespace StableAdams.AlgebraicPermutativeCategories

set_option linter.unusedSectionVars false

section setLevel

variable {S S' S'' H H' H'' : Type*} [Group H] [Group H'] [Group H''] {A : RightActData S H}
  {A' : RightActData S' H'} {A'' : RightActData S'' H''}

lemma CoordFunctor.ext' {Φ Ψ : CoordFunctor A A'} (hF : Φ.F = Ψ.F) (hL : Φ.L = Ψ.L) : Φ = Ψ := by
  cases Φ; cases Ψ; cases hF; cases hL; rfl

/-- The identity coordinate functor. -/
def CoordFunctor.id (A : RightActData S H) : CoordFunctor A A where
  F x := x
  L _ g := g
  tgt _ _ := rfl
  one _ := rfl
  mul _ _ _ := rfl

/-- Composition of coordinate functors. -/
def CoordFunctor.comp (Φ : CoordFunctor A A') (Ψ : CoordFunctor A' A'') : CoordFunctor A A'' where
  F x := Ψ.F (Φ.F x)
  L x g := Ψ.L (Φ.F x) (Φ.L x g)
  tgt x g := by rw [Φ.tgt, Ψ.tgt]
  one x := by rw [Φ.one, Ψ.one]
  mul x g h := by rw [Φ.mul, Ψ.mul, Φ.tgt]

lemma CoordFunctor.op_id {r : ℕ} (p : S × (Fin r → H)) : (CoordFunctor.id A).op p = p := by
  obtain ⟨x, g⟩ := p
  rfl

lemma CoordFunctor.op_comp' (Φ : CoordFunctor A A') (Ψ : CoordFunctor A' A'') {r : ℕ} (p : S × (Fin r → H)) :
    (Φ.comp Ψ).op p = Ψ.op (Φ.op p) := by
  obtain ⟨x, g⟩ := p
  refine Prod.ext rfl (funext fun k => ?_)
  show Ψ.L (Φ.F (A.act x _)) _ = Ψ.L (A'.act (Φ.F x) (prefixProd (Φ.op (x, g)).2 k.castSucc)) _
  rw [Φ.prefixProd_op, ← Φ.tgt]
  rfl

end setLevel

section internal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
  {X G X' G' X'' G'' : C} [GrpObj G] [GrpObj G'] [GrpObj G''] {A : InternalRightAct X G}
  {A' : InternalRightAct X' G'} {A'' : InternalRightAct X'' G''}

lemma InternalCoordFunctor.ext' {Φ Ψ : InternalCoordFunctor A A'} (hF : Φ.F = Ψ.F) (hL : Φ.L = Ψ.L) :
    Φ = Ψ := by
  cases Φ; cases Ψ; cases hF; cases hL; rfl

variable (A) in
/-- The identity internal coordinate functor. -/
def InternalCoordFunctor.id : InternalCoordFunctor A A where
  F := 𝟙 _
  L := snd _ _
  tgt x g := by simp
  one x := lift_snd _ _
  mul x g h := by simp

/-- Composition of internal coordinate functors. -/
def InternalCoordFunctor.comp (Φ : InternalCoordFunctor A A') (Ψ : InternalCoordFunctor A' A'') :
    InternalCoordFunctor A A'' where
  F := Φ.F ≫ Ψ.F
  L := lift (fst _ _ ≫ Φ.F) Φ.L ≫ Ψ.L
  tgt x g := by
    rw [← Category.assoc, Φ.tgt, ← Category.assoc, Ψ.tgt, comp_lift_assoc, lift_fst_assoc, Category.assoc]
  one x := by rw [comp_lift_assoc, lift_fst_assoc, Φ.one, Ψ.one]
  mul x g h := by
    simp only [comp_lift_assoc, lift_fst_assoc]
    rw [Φ.mul, Ψ.mul, ← Φ.tgt]

lemma InternalCoordFunctor.pts_id (T : C) : (InternalCoordFunctor.id A).pts T = CoordFunctor.id (A.pts T) :=
  CoordFunctor.ext' (funext fun _ => Category.comp_id _) (funext fun _ => funext fun _ => lift_snd _ _)

lemma InternalCoordFunctor.pts_comp (Φ : InternalCoordFunctor A A') (Ψ : InternalCoordFunctor A' A'') (T : C) :
    (Φ.comp Ψ).pts T = (Φ.pts T).comp (Ψ.pts T) :=
  CoordFunctor.ext' (funext fun _ => (Category.assoc _ _ _).symm)
    (funext fun x => funext fun g => by
      show lift x g ≫ lift (fst _ _ ≫ Φ.F) Φ.L ≫ Ψ.L = lift (x ≫ Φ.F) (lift x g ≫ Φ.L) ≫ Ψ.L
      rw [← Category.assoc, comp_lift, lift_fst_assoc])

lemma InternalCoordFunctor.nerveFun_id (r : ℕ) : (InternalCoordFunctor.id A).nerveFun r = 𝟙 _ := by
  apply (nervePts _).injective
  rw [← Category.id_comp ((InternalCoordFunctor.id A).nerveFun r), nervePts_nerveFun, pts_id, CoordFunctor.op_id]

lemma InternalCoordFunctor.nerveFun_comp (Φ : InternalCoordFunctor A A') (Ψ : InternalCoordFunctor A' A'')
    (r : ℕ) : (Φ.comp Ψ).nerveFun r = Φ.nerveFun r ≫ Ψ.nerveFun r := by
  apply (nervePts _).injective
  rw [← Category.id_comp ((Φ.comp Ψ).nerveFun r), nervePts_nerveFun, pts_comp, CoordFunctor.op_comp',
    ← Category.id_comp (Φ.nerveFun r ≫ _), ← Category.assoc, Ψ.nervePts_nerveFun, Φ.nervePts_nerveFun]

end internal

section bisimplicial

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
  {X X' X'' : SimplicialObject C} {G G' G'' : C} [GrpObj G] [GrpObj G'] [GrpObj G'']
  {A : SimplicialRightAct X G} {A' : SimplicialRightAct X' G'} {A'' : SimplicialRightAct X'' G''}

variable (A) in
/-- The identity simplicial coordinate functor. -/
def SimplicialCoordFunctor.id : SimplicialCoordFunctor A A where
  Φ s := InternalCoordFunctor.id (A.act s)
  F_natural α := by simp [InternalCoordFunctor.id]
  L_natural α := by simp [InternalCoordFunctor.id]

/-- Composition of simplicial coordinate functors. -/
def SimplicialCoordFunctor.comp (Φ : SimplicialCoordFunctor A A') (Ψ : SimplicialCoordFunctor A' A'') :
    SimplicialCoordFunctor A A'' where
  Φ s := (Φ.Φ s).comp (Ψ.Φ s)
  F_natural α := by
    show ((Φ.Φ _).F ≫ (Ψ.Φ _).F) ≫ _ = _ ≫ (Φ.Φ _).F ≫ (Ψ.Φ _).F
    rw [Category.assoc, Ψ.F_natural, ← Category.assoc, Φ.F_natural, Category.assoc]
  L_natural {s t} α := by
    show (X.map α ▷ G) ≫ lift (fst _ _ ≫ (Φ.Φ t).F) (Φ.Φ t).L ≫ (Ψ.Φ t).L = lift (fst _ _ ≫ (Φ.Φ s).F) (Φ.Φ s).L ≫ (Ψ.Φ s).L
    have e : (X.map α ▷ G) ≫ lift (fst _ _ ≫ (Φ.Φ t).F) (Φ.Φ t).L =
        lift (fst _ _ ≫ (Φ.Φ s).F) (Φ.Φ s).L ≫ (X'.map α ▷ G') := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, whiskerRight_fst_assoc, whiskerRight_fst, lift_fst_assoc]
        rw [Φ.F_natural]
      · simp only [Category.assoc, lift_snd, whiskerRight_snd]
        exact Φ.L_natural α
    rw [← Category.assoc, e, Category.assoc, Ψ.L_natural]

lemma SimplicialCoordFunctor.ext' {Ψ Ψ' : SimplicialCoordFunctor A A'} (hF : ∀ s, (Ψ.Φ s).F = (Ψ'.Φ s).F)
    (hL : ∀ s, (Ψ.Φ s).L = (Ψ'.Φ s).L) : Ψ = Ψ' := by
  cases Ψ; cases Ψ'
  congr
  funext s
  exact InternalCoordFunctor.ext' (hF s) (hL s)

lemma SimplicialCoordFunctor.diagHom_app (Ψ : SimplicialCoordFunctor A A') (s : SimplexCategoryᵒᵖ) :
    Ψ.diagHom.app s = (Ψ.Φ s).nerveFun s.unop.len := rfl

lemma SimplicialCoordFunctor.diagHom_id : (SimplicialCoordFunctor.id A).diagHom = 𝟙 _ := by
  ext s : 2
  rw [diagHom_app]
  exact InternalCoordFunctor.nerveFun_id _

lemma SimplicialCoordFunctor.diagHom_comp (Φ : SimplicialCoordFunctor A A') (Ψ : SimplicialCoordFunctor A' A'') :
    (Φ.comp Ψ).diagHom = Φ.diagHom ≫ Ψ.diagHom := by
  ext s : 2
  rw [NatTrans.comp_app, diagHom_app, diagHom_app, diagHom_app]
  exact InternalCoordFunctor.nerveFun_comp _ _ _

end bisimplicial

end StableAdams.AlgebraicPermutativeCategories
