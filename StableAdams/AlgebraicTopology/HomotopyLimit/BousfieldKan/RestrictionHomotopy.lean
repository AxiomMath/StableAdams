module

public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Restriction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Natural transformations of index functors give homotopies of restrictions

Let `G G₂ : J' ⥤ J` be functors between thin categories and `θ : G ⟶ G₂`. For a simplex
`σ = (b₀ → ⋯ → b_k)` of `N(J'/a)` and a monotone `s : [k] → [1]`, interpolating between
`J'/a ⥤ J/G₂(a)` given by `b ↦ (G b → G a → G₂ a)` (where `s = 0`) and `b ↦ (G₂ b → G₂ a)`
(where `s = 1`), using `θ` at the switch, gives a simplex of `N(J/G₂(a))`. This defines a
simplicial homotopy

`H : holim F ⊗ Δ[1] ⟶ holim (G₂ ⋙ F)`

from `res G ≫ holim(F θ)` (vertex `0`) to `res G₂` (vertex `1`) (BK XI.3, in the thin case).
-/

universe w v₁ u₁

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

variable {J J' : Type u₁} [Category.{v₁} J] [Category.{v₁} J'] [Quiver.IsThin J]

instance over_isThin (j : J) : Quiver.IsThin (Over j) :=
  fun _ _ => ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

variable {G G₂ : J' ⥤ J} (θ : G ⟶ G₂)

/-- The interpolated objects. -/
noncomputable def interpObj {a : J'} {k : ℕ} (σ : ComposableArrows (Over a) k)
    (s : Fin (k + 1) →o Fin 2) (i : Fin (k + 1)) : Over (G₂.obj a) :=
  if s i = 0 then (Over.map (θ.app a)).obj ((Over.post G).obj (σ.obj i))
  else (Over.post G₂).obj (σ.obj i)

omit [Quiver.IsThin J] in
lemma interpObj_le {a : J'} {k : ℕ} (σ : ComposableArrows (Over a) k)
    (s : Fin (k + 1) →o Fin 2) {i j : Fin (k + 1)} (h : i ≤ j) :
    Nonempty (interpObj θ σ s i ⟶ interpObj θ σ s j) := by
  have m := σ.map (homOfLE h)
  unfold interpObj
  by_cases hi : s i = 0 <;> by_cases hj : s j = 0 <;> simp only [hi, hj, ite_true, ite_false]
  · exact ⟨(Over.post G ⋙ Over.map (θ.app a)).map m⟩
  · exact ⟨(Over.map (θ.app a)).map ((Over.post G).map m) ≫ (Over.postMap θ).app (σ.obj j)⟩
  · exfalso
    have := s.monotone h
    rw [hj] at this
    exact hi (Fin.le_zero_iff.mp this)
  · exact ⟨(Over.post G₂).map m⟩

/-- The interpolated simplex of `N(J/G₂(a))`. -/
noncomputable def interp {a : J'} {k : ℕ} (σ : ComposableArrows (Over a) k)
    (s : Fin (k + 1) →o Fin 2) : ComposableArrows (Over (G₂.obj a)) k where
  obj := interpObj θ σ s
  map f := (interpObj_le θ σ s (leOfHom f)).some
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Functors into a thin category agreeing on objects are equal. -/
lemma functor_eq_of_obj {C D : Type*} [Category C] [Category D] [Quiver.IsThin D]
    {F₁ F₂ : C ⥤ D} (h : ∀ c, F₁.obj c = F₂.obj c) : F₁ = F₂ :=
  CategoryTheory.Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

/-- An element of `N(J/j) × Δ[n]` from its two components. -/
def cylElt {I : Type u₁} [Category.{v₁} I] {n : SimplexCategory} (j : I) {k : SimplexCategoryᵒᵖ}
    (σ : ((overNerve.{w} I).obj j).obj k) (t : (SSet.stdSimplex.obj n).obj k) :
    ((cyl.{w} (J := I) n).obj j).obj k :=
  (σ, t)

variable (F : J ⥤ SSet.{w})

/-- The homotopy evaluated at a simplex `η` of `holim F` and a path parameter `s : [n] → [1]`. -/
noncomputable def homotopyVal {n : SimplexCategory} (η : cyl.{w} (J := J) n ⟶ lift F)
    (s : n ⟶ ⦋1⦌) : cyl.{w} (J := J') n ⟶ lift (G₂ ⋙ F) where
  app a :=
    { app := fun k => TypeCat.ofHom fun p =>
        (η.app (G₂.obj a)).app k (cylElt (G₂.obj a) (ULift.up (interp θ p.1.down
          (s.toOrderHom.comp (SSet.stdSimplex.objEquiv p.2).toOrderHom))) p.2)
      naturality := fun k k' f => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        obtain ⟨⟨σ⟩, t⟩ := p
        have h := ConcreteCategory.congr_hom ((η.app (G₂.obj a)).naturality f)
          (cylElt (G₂.obj a) (ULift.up (interp θ σ
            (s.toOrderHom.comp (SSet.stdSimplex.objEquiv t).toOrderHom))) t)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
        refine Eq.trans ?_ h
        change (η.app (G₂.obj a)).app k' (cylElt (G₂.obj a) (ULift.up (interp θ
          (σ.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor)
          ((s.toOrderHom.comp (SSet.stdSimplex.objEquiv t).toOrderHom).comp f.unop.toOrderHom)))
          (((SSet.stdSimplex.obj n)).map f t)) = _
        congr 1 }
  naturality a b g := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => ?_)
    obtain ⟨⟨σ⟩, t⟩ := p
    have h := ConcreteCategory.congr_hom
      (congrArg (fun φ => NatTrans.app φ k) (η.naturality (G₂.map g)))
      (cylElt (G₂.obj a) (ULift.up (interp θ σ
        (s.toOrderHom.comp (SSet.stdSimplex.objEquiv t).toOrderHom))) t)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    refine Eq.trans ?_ h
    change (η.app (G₂.obj b)).app k (cylElt (G₂.obj b) (ULift.up (interp θ (σ ⋙ Over.map g)
      (s.toOrderHom.comp (SSet.stdSimplex.objEquiv t).toOrderHom))) t) = _
    congr 3
    refine functor_eq_of_obj (fun i => ?_)
    change interpObj θ (σ ⋙ Over.map g) _ i = (Over.map (G₂.map g)).obj (interpObj θ σ _ i)
    unfold interpObj
    split_ifs
    · change Over.mk (G.map ((σ.obj i).hom ≫ g) ≫ θ.app b) =
        Over.mk ((G.map (σ.obj i).hom ≫ θ.app a) ≫ G₂.map g)
      rw [G.map_comp, Category.assoc, θ.naturality, Category.assoc]
    · change Over.mk (G₂.map ((σ.obj i).hom ≫ g)) = Over.mk (G₂.map (σ.obj i).hom ≫ G₂.map g)
      rw [G₂.map_comp]

/-- **The homotopy** `H : holim F ⊗ Δ[1] ⟶ holim (G₂ ⋙ F)` induced by `θ : G ⟶ G₂`. -/
noncomputable def homotopy :
    (holim J).obj F ⊗ SSet.stdSimplex.obj ⦋1⦌ ⟶ (holim J').obj (G₂ ⋙ F) where
  app n := TypeCat.ofHom fun q => homotopyVal θ F q.1 (SSet.stdSimplex.objEquiv q.2)
  naturality n m f := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun k =>
      ConcreteCategory.hom_ext _ _ fun p => ?_))
    rfl

/-- At the vertex `0`, the homotopy is restriction along `G` followed by `F(θ)`. -/
lemma homotopyVal_zero {n : SimplexCategory} (η : cyl.{w} (J := J) n ⟶ lift F) :
    homotopyVal θ F η (SimplexCategory.const n ⦋1⦌ 0) =
      ((holimRestrict G F ≫ (holim J').map (Functor.whiskerRight θ F)).app (op n)) η := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun k =>
    ConcreteCategory.hom_ext _ _ fun p => ?_))
  obtain ⟨⟨σ⟩, t⟩ := p
  have h := ConcreteCategory.congr_hom
    (congrArg (fun φ => NatTrans.app φ k) (η.naturality (θ.app a)))
    (cylElt (G.obj a) (ULift.up (σ ⋙ Over.post G)) t)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  refine Eq.trans ?_ h
  change (η.app (G₂.obj a)).app k (cylElt (G₂.obj a) (ULift.up (interp θ σ _)) t) = _
  congr 3
  exact functor_eq_of_obj (fun i => by
    dsimp only [interp, interpObj]
    split_ifs with hc
    · rfl
    · exact absurd rfl hc)

/-- At the vertex `1`, the homotopy is restriction along `G₂`. -/
lemma homotopyVal_one {n : SimplexCategory} (η : cyl.{w} (J := J) n ⟶ lift F) :
    homotopyVal θ F η (SimplexCategory.const n ⦋1⦌ 1) = ((holimRestrict G₂ F).app (op n)) η := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun k =>
    ConcreteCategory.hom_ext _ _ fun p => ?_))
  obtain ⟨⟨σ⟩, t⟩ := p
  change (η.app (G₂.obj a)).app k (cylElt (G₂.obj a) (ULift.up (interp θ σ _)) t) =
    (η.app (G₂.obj a)).app k (cylElt (G₂.obj a) (ULift.up (σ ⋙ Over.post G₂)) t)
  congr 3
  exact functor_eq_of_obj (fun i => by
    dsimp only [interp, interpObj]
    split_ifs with hc
    · exact ((show ¬ ((1 : Fin 2) = 0) by decide) hc).elim
    · rfl)

end HoLim

end StableAdams.EtaleHomotopyType
