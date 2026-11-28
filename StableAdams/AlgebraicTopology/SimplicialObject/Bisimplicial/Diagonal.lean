module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The diagonal of bisimplicial sets and its right adjoint

A bisimplicial set is `A : Δᵒᵖ ⥤ Δᵒᵖ ⥤ Type`, with `A_{m,n} = (A.obj [m]).obj [n]`. Its diagonal
is `(diag A)_n = A_{n,n}`. The explicit right adjoint is
`D(K)_{m,n} = Hom_{sSet}(Δ[m] × Δ[n], K)`, with operators given by precomposition in the indicated
factor, and there is a natural bijection `Hom(diag A, K) ≃ Hom(A, D K)`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Bisimplicial

/-- Bisimplicial sets. -/
abbrev BisSet := SimplexCategoryᵒᵖ ⥤ SSet.{u}

/-- The diagonal functor `bisSet ⥤ sSet`. -/
@[simps]
def diag : BisSet.{u} ⥤ SSet.{u} where
  obj A := diagonal A
  map φ := diagonalMap φ

/-- `Δ[m] × Δ[n]`. -/
abbrev box (m n : SimplexCategory) : SSet.{u} := SSet.stdSimplex.obj m ⊗ SSet.stdSimplex.obj n

/-- The simplicial set `n ↦ Hom(Δ[m] × Δ[n], K)` for fixed `m`. -/
@[simps]
def DObj (K : SSet.{u}) (M : SimplexCategoryᵒᵖ) : SSet.{u} where
  obj N := box M.unop N.unop ⟶ K
  map β := TypeCat.ofHom fun g => (SSet.stdSimplex.obj M.unop ◁ SSet.stdSimplex.map β.unop) ≫ g
  map_id N := by
    refine ConcreteCategory.hom_ext _ _ fun g => ?_
    change (SSet.stdSimplex.obj M.unop ◁ SSet.stdSimplex.map (𝟙 N.unop)) ≫ g = g
    simp
  map_comp {N N' N''} β β' := by
    refine ConcreteCategory.hom_ext _ _ fun g => ?_
    change (SSet.stdSimplex.obj M.unop ◁ SSet.stdSimplex.map (β'.unop ≫ β.unop)) ≫ g =
      (SSet.stdSimplex.obj M.unop ◁ SSet.stdSimplex.map β'.unop) ≫
        (SSet.stdSimplex.obj M.unop ◁ SSet.stdSimplex.map β.unop) ≫ g
    simp

/-- The bisimplicial set `D(K)_{m,n} = Hom(Δ[m] × Δ[n], K)`. -/
@[simps]
def DBis (K : SSet.{u}) : BisSet.{u} where
  obj M := DObj K M
  map {M M'} α :=
    { app N := TypeCat.ofHom fun g =>
        (SSet.stdSimplex.map α.unop ▷ SSet.stdSimplex.obj N.unop) ≫ g
      naturality N N' β := by
        refine ConcreteCategory.hom_ext _ _ fun g => ?_
        change (SSet.stdSimplex.obj M'.unop ◁ SSet.stdSimplex.map β.unop) ≫
            (SSet.stdSimplex.map α.unop ▷ SSet.stdSimplex.obj N.unop) ≫ g =
          (SSet.stdSimplex.map α.unop ▷ SSet.stdSimplex.obj N'.unop) ≫
            (SSet.stdSimplex.obj M.unop ◁ SSet.stdSimplex.map β.unop) ≫ g
        exact whisker_exchange_assoc _ _ g }
  map_id M := by
    refine NatTrans.ext (funext fun N => ConcreteCategory.hom_ext _ _ fun g => ?_)
    change (SSet.stdSimplex.map (𝟙 M.unop) ▷ SSet.stdSimplex.obj N.unop) ≫ g = g
    simp only [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight]
    exact Category.id_comp _
  map_comp {M M' M''} α α' := by
    refine NatTrans.ext (funext fun N => ConcreteCategory.hom_ext _ _ fun g => ?_)
    change (SSet.stdSimplex.map (α'.unop ≫ α.unop) ▷ SSet.stdSimplex.obj N.unop) ≫ g =
      (SSet.stdSimplex.map α'.unop ▷ SSet.stdSimplex.obj N.unop) ≫
        (SSet.stdSimplex.map α.unop ▷ SSet.stdSimplex.obj N.unop) ≫ g
    simp only [CategoryTheory.Functor.map_comp, MonoidalCategory.comp_whiskerRight]
    exact Category.assoc _ _ _

/-- The right adjoint `D : sSet ⥤ bisSet`. -/
@[simps]
def D : SSet.{u} ⥤ BisSet.{u} where
  obj := DBis
  map {K K'} h :=
    { app M :=
        { app N := TypeCat.ofHom fun (g : box M.unop N.unop ⟶ K) => g ≫ h
          naturality N N' β := by
            refine ConcreteCategory.hom_ext _ _ fun g => ?_
            change ((SSet.stdSimplex.obj M.unop ◁ SSet.stdSimplex.map β.unop) ≫ g) ≫ h =
              (SSet.stdSimplex.obj M.unop ◁ SSet.stdSimplex.map β.unop) ≫ g ≫ h
            exact Category.assoc _ _ _ }
      naturality M M' α := by
        refine NatTrans.ext (funext fun N => ConcreteCategory.hom_ext _ _ fun g => ?_)
        change ((SSet.stdSimplex.map α.unop ▷ SSet.stdSimplex.obj N.unop) ≫ g) ≫ h =
          (SSet.stdSimplex.map α.unop ▷ SSet.stdSimplex.obj N.unop) ≫ g ≫ h
        exact Category.assoc _ _ _ }
  map_id K := by
    refine NatTrans.ext (funext fun M => NatTrans.ext (funext fun N =>
      ConcreteCategory.hom_ext _ _ fun g => ?_))
    exact Category.comp_id (X := box M.unop N.unop) (Y := K) g
  map_comp f f' := by
    refine NatTrans.ext (funext fun M => NatTrans.ext (funext fun N =>
      ConcreteCategory.hom_ext _ _ fun g => ?_))
    exact (Category.assoc (W := box M.unop N.unop) g f f').symm

variable {A : BisSet.{u}} {K : SSet.{u}}

/-- The simplex `A(α, β)(a) ∈ A_{p,p}` for `a ∈ A_{m,n}`, `α : [p] → [m]`, `β : [p] → [n]`. -/
def restrict (A : BisSet.{u}) {M N : SimplexCategoryᵒᵖ} (p : SimplexCategoryᵒᵖ)
    (α : p.unop ⟶ M.unop) (β : p.unop ⟶ N.unop) (a : (A.obj M).obj N) :
    (diagonal A).obj p :=
  (A.map α.op).app p ((A.obj M).map β.op a)

lemma restrict_naturality (A : BisSet.{u}) {M N : SimplexCategoryᵒᵖ} {p q : SimplexCategoryᵒᵖ}
    (θ : p ⟶ q) (α : p.unop ⟶ M.unop) (β : p.unop ⟶ N.unop) (a : (A.obj M).obj N) :
    (diagonal A).map θ (restrict A p α β a) = restrict A q (θ.unop ≫ α) (θ.unop ≫ β) a := by
  change (A.obj q).map θ ((A.map θ).app p ((A.map α.op).app p ((A.obj M).map β.op a))) =
    (A.map (α.op ≫ θ)).app q ((A.obj M).map (β.op ≫ θ) a)
  rw [A.map_comp, NatTrans.comp_app_apply, Functor.map_comp_apply,
    NatTrans.naturality_apply (A.map α.op) θ, NatTrans.naturality_apply (A.map θ) θ]

/-- The map `Δ[m] × Δ[n] → K` attached to `f : diag A → K` and `a ∈ A_{m,n}`. -/
def boxMap (f : diagonal A ⟶ K) (M N : SimplexCategoryᵒᵖ) (a : (A.obj M).obj N) :
    box M.unop N.unop ⟶ K where
  app p := TypeCat.ofHom fun x =>
    f.app p (restrict A p (SSet.stdSimplex.objEquiv x.1) (SSet.stdSimplex.objEquiv x.2) a)
  naturality p q θ := by
    ext x
    change f.app q (restrict A q (SSet.stdSimplex.objEquiv
        ((SSet.stdSimplex.obj M.unop).map θ x.1))
      (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.obj N.unop).map θ x.2)) a) =
      K.map θ (f.app p (restrict A p (SSet.stdSimplex.objEquiv x.1)
        (SSet.stdSimplex.objEquiv x.2) a))
    rw [← NatTrans.naturality_apply, restrict_naturality]
    rfl

/-- The simplex `(id, id) ∈ (Δ[p] × Δ[p])_p`. -/
def idSimplex (p : SimplexCategoryᵒᵖ) : (box p.unop p.unop).obj p :=
  (SSet.stdSimplex.objEquiv.symm (𝟙 p.unop), SSet.stdSimplex.objEquiv.symm (𝟙 p.unop))

lemma bis_naturality_apply {B C : BisSet.{u}} (g : B ⟶ C) {M M' : SimplexCategoryᵒᵖ}
    (θ : M ⟶ M') (N : SimplexCategoryᵒᵖ) (a : (B.obj M).obj N) :
    (g.app M').app N ((B.map θ).app N a) = (C.map θ).app N ((g.app M).app N a) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, g.naturality]

/-- The map `diag A → K` attached to `g : A → D K`: evaluate at `(id, id)`. -/
def diagMap (g : A ⟶ DBis K) : diagonal A ⟶ K where
  app p := TypeCat.ofHom fun a => ((g.app p).app p a).app p (idSimplex p)
  naturality p q θ := by
    refine ConcreteCategory.hom_ext _ _ fun (a : (A.obj p).obj p) => ?_
    change ((g.app q).app q ((A.obj q).map θ ((A.map θ).app p a))).app q (idSimplex q) =
      K.map θ (((g.app p).app p a).app p (idSimplex p))
    rw [NatTrans.naturality_apply (g.app q) θ, bis_naturality_apply g θ]
    let G : box p.unop p.unop ⟶ K := (g.app p).app p a
    change G.app q (SSet.stdSimplex.objEquiv.symm (𝟙 q.unop ≫ θ.unop),
      SSet.stdSimplex.objEquiv.symm (𝟙 q.unop ≫ θ.unop)) = K.map θ (G.app p (idSimplex p))
    rw [← NatTrans.naturality_apply G θ]
    change _ = G.app q (SSet.stdSimplex.objEquiv.symm (θ.unop ≫ 𝟙 p.unop),
      SSet.stdSimplex.objEquiv.symm (θ.unop ≫ 𝟙 p.unop))
    simp only [Category.id_comp, Category.comp_id]

/-- The adjunction bijection `Hom(diag A, K) ≃ Hom(A, D K)`. -/
def homEquiv (A : BisSet.{u}) (K : SSet.{u}) : (diagonal A ⟶ K) ≃ (A ⟶ DBis K) where
  toFun f :=
    { app M :=
        { app N := TypeCat.ofHom fun a => boxMap f M N a
          naturality N N' β := by
            refine ConcreteCategory.hom_ext _ _ fun a => ?_
            refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun x => ?_)
            change f.app p (restrict A p (SSet.stdSimplex.objEquiv x.1)
                (SSet.stdSimplex.objEquiv x.2) ((A.obj M).map β a)) =
              f.app p (restrict A p (SSet.stdSimplex.objEquiv x.1)
                (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map β.unop).app p x.2)) a)
            refine congrArg (f.app p) ?_
            change (A.map _).app p ((A.obj M).map _ ((A.obj M).map β a)) = _
            rw [← Functor.map_comp_apply]
            rfl }
      naturality M M' α := by
        refine NatTrans.ext (funext fun N => ConcreteCategory.hom_ext _ _ fun a => ?_)
        refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun x => ?_)
        change f.app p (restrict A p (SSet.stdSimplex.objEquiv x.1)
            (SSet.stdSimplex.objEquiv x.2) ((A.map α).app N a)) =
          f.app p (restrict A p (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map α.unop).app p x.1))
            (SSet.stdSimplex.objEquiv x.2) a)
        refine congrArg (f.app p) ?_
        change (A.map _).app p ((A.obj M').map _ ((A.map α).app N a)) = _
        rw [← NatTrans.naturality_apply, ← NatTrans.comp_app_apply, ← A.map_comp]
        rfl }
  invFun g := diagMap g
  left_inv f := by
    refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun a => ?_)
    change f.app p ((A.map (𝟙 p.unop).op).app p ((A.obj p).map (𝟙 p.unop).op a)) = f.app p a
    simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
    rfl
  right_inv g := by
    refine NatTrans.ext (funext fun M => NatTrans.ext (funext fun N =>
      ConcreteCategory.hom_ext _ _ fun a => ?_))
    refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change ((g.app p).app p ((A.map (SSet.stdSimplex.objEquiv x.1).op).app p
        ((A.obj M).map (SSet.stdSimplex.objEquiv x.2).op a))).app p (idSimplex p) =
      ((g.app M).app N a).app p x
    rw [bis_naturality_apply g, NatTrans.naturality_apply (g.app M)]
    change ((g.app M).app N a).app p
        ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x.1)).app p
          (SSet.stdSimplex.objEquiv.symm (𝟙 p.unop)),
         (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x.2)).app p
          (SSet.stdSimplex.objEquiv.symm (𝟙 p.unop))) = _
    rw [← SSet.stdSimplex.objEquiv_symm_comp, ← SSet.stdSimplex.objEquiv_symm_comp]
    simp only [Category.id_comp, Equiv.symm_apply_apply]
    rfl

/-- The diagonal is left adjoint to `D`. -/
def adjunction : diag.{u} ⊣ D.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun φ g => by
        refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun a => ?_)
        rfl
      homEquiv_naturality_right := fun f h => by
        refine NatTrans.ext (funext fun M => NatTrans.ext (funext fun N =>
          ConcreteCategory.hom_ext _ _ fun a => ?_))
        refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun x => ?_)
        rfl }

end Bisimplicial

end StableAdams.GammaSpaceHomotopyTheory
