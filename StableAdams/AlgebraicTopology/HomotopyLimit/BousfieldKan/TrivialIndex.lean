module

public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Homotopy limits over a trivial index category

If `J` has exactly one object and is thin, the nerves `N(J/j)` are points, so
`holim F = hom(N(J/–), F)` is the (lifted) value of `F`: evaluation at the generating simplex
`(pt, id_n)` of `N(J/j₀) × Δ[n]` is an isomorphism `holim F ≅ F(j₀)`.
-/

universe w v₁ u₁

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

variable {J : Type u₁} [Category.{v₁} J] [Unique J] [Quiver.IsThin J]

instance subsingleton_over (j : J) : Subsingleton (Over j) :=
  ⟨fun a b => by
    obtain ⟨al, ⟨⟨⟩⟩, ah⟩ := a
    obtain ⟨bl, ⟨⟨⟩⟩, bh⟩ := b
    obtain rfl : al = bl := Subsingleton.elim _ _
    obtain rfl : ah = bh := Subsingleton.elim _ _
    rfl⟩

instance (j : J) (a b : Over j) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

instance subsingleton_composableArrows_over (j : J) (k : ℕ) :
    Subsingleton (ComposableArrows (Over j) k) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
      (fun _ _ _ => Subsingleton.elim _ _)⟩

instance subsingleton_overNerve_obj (j : J) (m : SimplexCategoryᵒᵖ) :
    Subsingleton (((overNerve.{w} J).obj j).obj m) :=
  ⟨fun a b => by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    congr 1
    exact (subsingleton_composableArrows_over j m.unop.len).elim a b⟩

/-- The unique simplex of `N(J/j)` in degree `m`. -/
noncomputable def pt (j : J) (m : SimplexCategoryᵒᵖ) : ((overNerve.{w} J).obj j).obj m :=
  ULift.up ((Functor.const _).obj (Over.mk (𝟙 j)))

/-- The generating simplex `(pt, id)` of `N(J/j) × Δ[n]` in degree `n`. -/
noncomputable def gen (j : J) (n : SimplexCategoryᵒᵖ) :
    ((cyl.{w} (J := J) n.unop).obj j).obj n :=
  (pt j n, SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))

variable (F : J ⥤ SSet.{w})

/-- Evaluation at the generating simplex. -/
noncomputable def evalH :
    (holim J).obj F ⟶ SSet.uliftFunctor.{max u₁ v₁, w}.obj (F.obj default) where
  app n := TypeCat.ofHom fun η =>
    ((η : cyl.{w} (J := J) n.unop ⟶ lift F).app default).app n (gen default n)
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun η => ?_
    let η' : cyl.{w} (J := J) n.unop ⟶ lift F := η
    have h := ConcreteCategory.congr_hom ((η'.app default).naturality f) (gen default n)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    have harg : ((cylMap.{w} (J := J) f.unop).app default).app m (gen default m) =
        ((cyl.{w} (J := J) n.unop).obj default).map f (gen default n) := by
      refine Prod.ext (Subsingleton.elim _ _) ?_
      change SSet.stdSimplex.objEquiv.symm (𝟙 m.unop ≫ f.unop) =
        SSet.stdSimplex.objEquiv.symm (f.unop ≫ 𝟙 n.unop)
      rw [Category.id_comp, Category.comp_id]
    change ((η'.app default).app m) (((cylMap.{w} (J := J) f.unop).app default).app m
        (gen default m)) = ((lift F).obj default).map f (((η'.app default).app n) (gen default n))
    rw [harg]
    exact h

/-- The unique map from the chosen object. -/
noncomputable def uMap (j : J) : (default : J) ⟶ j := eqToHom (Subsingleton.elim _ _)

/-- The homotopy-limit simplex determined by a simplex of `F(j₀)`. -/
noncomputable def ofVal {n : SimplexCategoryᵒᵖ}
    (x : (SSet.uliftFunctor.{max u₁ v₁, w}.obj (F.obj default)).obj n) :
    cyl.{w} (J := J) n.unop ⟶ lift F where
  app j :=
    { app := fun k => TypeCat.ofHom fun p =>
        ((lift F).map (uMap j)).app k
          ((SSet.uliftFunctor.obj (F.obj default)).map (SSet.stdSimplex.objEquiv p.2).op x)
      naturality := fun k k' f => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        obtain ⟨σ, t⟩ := p
        have e1 := ConcreteCategory.congr_hom (((lift F).map (uMap j)).naturality f)
          ((SSet.uliftFunctor.obj (F.obj default)).map (SSet.stdSimplex.objEquiv t).op x)
        simp only [ConcreteCategory.comp_apply] at e1
        have e2 : (SSet.uliftFunctor.obj (F.obj default)).map
            ((SSet.stdSimplex.objEquiv t).op ≫ f) x = (SSet.uliftFunctor.obj (F.obj default)).map f
              ((SSet.uliftFunctor.obj (F.obj default)).map (SSet.stdSimplex.objEquiv t).op x) := by
          rw [CategoryTheory.Functor.map_comp]; rfl
        change ((lift F).map (uMap j)).app k' ((SSet.uliftFunctor.obj (F.obj default)).map
            ((SSet.stdSimplex.objEquiv t).op ≫ f) x) =
          ((lift F).obj j).map f (((lift F).map (uMap j)).app k
            ((SSet.uliftFunctor.obj (F.obj default)).map (SSet.stdSimplex.objEquiv t).op x))
        rw [e2]
        exact e1 }
  naturality j j' g := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => ?_)
    obtain ⟨σ, t⟩ := p
    change ((lift F).map (uMap j')).app k
        ((SSet.uliftFunctor.obj (F.obj default)).map (SSet.stdSimplex.objEquiv t).op x) =
      ((lift F).map g).app k (((lift F).map (uMap j)).app k
        ((SSet.uliftFunctor.obj (F.obj default)).map (SSet.stdSimplex.objEquiv t).op x))
    rw [Subsingleton.elim (uMap j') (uMap j ≫ g), CategoryTheory.Functor.map_comp,
      NatTrans.comp_app, ConcreteCategory.comp_apply]

lemma evalH_ofVal {n : SimplexCategoryᵒᵖ}
    (x : (SSet.uliftFunctor.{max u₁ v₁, w}.obj (F.obj default)).obj n) :
    (evalH F).app n (ofVal F x) = x := by
  change ((lift F).map (uMap default)).app n
    ((SSet.uliftFunctor.obj (F.obj default)).map (𝟙 n.unop).op x) = x
  rw [Subsingleton.elim (uMap (default : J)) (𝟙 _), CategoryTheory.Functor.map_id]
  erw [CategoryTheory.Functor.map_id]
  rfl

lemma ofVal_evalH {n : SimplexCategoryᵒᵖ} (η : (holim J).obj F |>.obj n) :
    ofVal F ((evalH F).app n η) = η := by
  let η' : cyl.{w} (J := J) n.unop ⟶ lift F := η
  change ofVal F ((evalH F).app n η) = η'
  ext j k p
  obtain rfl : j = default := Subsingleton.elim _ _
  have hp : p = ((cyl.{w} (J := J) n.unop).obj default).map (SSet.stdSimplex.objEquiv p.2).op
      (gen default n) := by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    change p.2 = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2 ≫ 𝟙 n.unop)
    rw [Category.comp_id, Equiv.symm_apply_apply]
  have h := ConcreteCategory.congr_hom ((η'.app default).naturality
    (SSet.stdSimplex.objEquiv p.2).op) (gen default n)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  change ((lift F).map (uMap default)).app k
      ((SSet.uliftFunctor.obj (F.obj default)).map (SSet.stdSimplex.objEquiv p.2).op
        (((η'.app default).app n) (gen default n))) = ((η'.app default).app k) p
  rw [Subsingleton.elim (uMap (default : J)) (𝟙 _), CategoryTheory.Functor.map_id]
  conv_rhs => rw [hp]
  rw [h]
  rfl

/-- **The homotopy limit over a trivial index category is the value of the diagram.** -/
noncomputable def holimTrivialIso :
    (holim J).obj F ≅ SSet.uliftFunctor.{max u₁ v₁, w}.obj (F.obj default) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := (evalH F).app n
      invFun := fun x => ofVal F x
      left_inv := fun η => ofVal_evalH F η
      right_inv := fun x => evalH_ofVal F x }) (fun f => (evalH F).naturality f)

lemma holimTrivialIso_hom : (holimTrivialIso F).hom = evalH F := rfl

/-- Evaluation is natural in the diagram. -/
lemma evalH_map {F F' : J ⥤ SSet.{w}} (α : F ⟶ F') :
    (holim J).map α ≫ evalH F' = evalH F ≫ SSet.uliftFunctor.map (α.app default) := rfl


end HoLim

end StableAdams.EtaleHomotopyType
