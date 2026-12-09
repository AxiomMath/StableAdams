module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.HomotopyInvariance
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fubini for iterated totalizations

Supporting API for `affine-completion-finite-product-projections` (the "actual Fubini
isomorphism" of `double-affine-resolution-product-span`).

For a bicosimplicial simplicial set `W : SimplexCategory ⥤ CosimplicialObject SSet`, an
`r`-simplex of either iterated totalization `Tot (W ⋙ Tot)` or `Tot (W.flip ⋙ Tot)` is, through
the adjunction `K ⊗ Δ[•] ⊣ Tot` applied objectwise, a natural family of maps
`(Δ[r] ⊗ Δ[j]) ⊗ Δ[i] ⟶ W^{j,i}`; exchanging the two last factors gives

* `fubiniIso W : Tot (W ⋙ Tot) ≅ Tot (W.flip ⋙ Tot)`, natural in `W` (`fubiniIso_naturality`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.AffineProducts

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient

/-! ### Flipping natural transformations -/

section Flip

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- A natural transformation of bifunctors, flipped. -/
@[simps]
def flipHom {F G : C ⥤ D ⥤ E} (η : F ⟶ G) : F.flip ⟶ G.flip where
  app d := { app c := (η.app c).app d, naturality _ _ f := (congrArg (fun g => g.app d)
    (η.naturality f)) }
  naturality _ _ f := by ext c; exact (η.app c).naturality f

/-- Unflipping. -/
@[simps]
def unflipHom {F G : C ⥤ D ⥤ E} (η : F.flip ⟶ G.flip) : F ⟶ G where
  app c := { app d := (η.app d).app c, naturality _ _ f := (congrArg (fun g => g.app c)
    (η.naturality f)) }
  naturality _ _ f := by ext d; exact (η.app d).naturality f

/-- `(F ⟶ G) ≃ (F.flip ⟶ G.flip)`. -/
def flipHomEquiv (F G : C ⥤ D ⥤ E) : (F ⟶ G) ≃ (F.flip ⟶ G.flip) where
  toFun := flipHom
  invFun := unflipHom
  left_inv _ := rfl
  right_inv _ := rfl

lemma flipHom_comp {F G H : C ⥤ D ⥤ E} (η : F ⟶ G) (θ : G ⟶ H) :
    flipHom (η ≫ θ) = flipHom η ≫ flipHom θ := rfl

end Flip

/-! ### The bicylinder and its exchange symmetry -/

/-- `P_r = (j ↦ (i ↦ (Δ[r] ⊗ Δ[j]) ⊗ Δ[i]))`. -/
abbrev bicyl (r : SimplexCategory) : SimplexCategory ⥤ CosimplicialObject SSet.{u} :=
  cyl.obj r ⋙ tensorDeltaFunctor

/-- The exchange `(A ⊗ B) ⊗ C ⟶ (A ⊗ C) ⊗ B`. -/
abbrev exch (A B C : SSet.{u}) : (A ⊗ B) ⊗ C ⟶ (A ⊗ C) ⊗ B :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- The exchange as a map of bicosimplicial objects `P_r.flip ⟶ P_r`. -/
def bicylExch (r : SimplexCategory) : (bicyl.{u} r).flip ⟶ bicyl.{u} r where
  app i :=
    { app j := exch (SSet.stdSimplex.obj r) (SSet.stdSimplex.obj j) (SSet.stdSimplex.obj i)
      naturality _ _ _ := by ext n ⟨⟨a, b⟩, c⟩ ; rfl }
  naturality _ _ _ := by ext j n ⟨⟨a, b⟩, c⟩  <;> rfl

/-- The exchange as an isomorphism `P_r.flip ≅ P_r`. -/
def bicylExchIso (r : SimplexCategory) : (bicyl.{u} r).flip ≅ bicyl.{u} r where
  hom := bicylExch r
  inv := unflipHom (bicylExch r)
  hom_inv_id := by ext i j n ⟨⟨a, b⟩, c⟩  <;> rfl
  inv_hom_id := by ext i j n ⟨⟨a, b⟩, c⟩  <;> rfl

/-! ### The Fubini isomorphism -/

variable (W : SimplexCategory ⥤ CosimplicialObject SSet.{u})

/-- The objectwise adjunction `K ⊗ Δ[•] ⊣ Tot`. -/
abbrev totAdjW := totAdjunction.{u}.whiskerRight SimplexCategory

/-- `(cyl r ⟶ W ⋙ Tot) ≃ (P_r ⟶ W)`. -/
def biEquiv (r : SimplexCategory) : (cyl.obj r ⟶ W ⋙ Tot) ≃ (bicyl r ⟶ W) :=
  (totAdjW.homEquiv (cyl.obj r) W).symm

/-- The Fubini bijection on `r`-simplices. -/
def fubiniEquiv (r : SimplexCategory) :
    (cyl.obj r ⟶ W ⋙ Tot) ≃ (cyl.obj r ⟶ W.flip ⋙ Tot) :=
  (biEquiv W r).trans <| (flipHomEquiv _ _).trans <|
    ((bicylExchIso r).homCongr (Iso.refl _)).trans (biEquiv W.flip r).symm

lemma fubiniEquiv_apply (r : SimplexCategory) (z : cyl.obj r ⟶ W ⋙ Tot) :
    fubiniEquiv W r z = totAdjW.homEquiv (cyl.obj r) W.flip
      ((bicylExchIso r).inv ≫ flipHom ((totAdjW.homEquiv (cyl.obj r) W).symm z)) := by
  simp [fubiniEquiv, biEquiv, flipHomEquiv, Iso.homCongr_apply]
  rfl

lemma fubiniEquiv_precomp {r r' : SimplexCategory} (f : r' ⟶ r) (z : cyl.obj r ⟶ W ⋙ Tot) :
    fubiniEquiv W r' (cyl.map f ≫ z) = cyl.map f ≫ fubiniEquiv W r z := by
  rw [fubiniEquiv_apply, fubiniEquiv_apply, Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_left]
  congr 1

lemma fubiniEquiv_postcomp {W' : SimplexCategory ⥤ CosimplicialObject SSet.{u}} (g : W ⟶ W')
    (r : SimplexCategory) (z : cyl.obj r ⟶ W ⋙ Tot) :
    fubiniEquiv W' r (z ≫ Functor.whiskerRight g Tot) =
      fubiniEquiv W r z ≫ Functor.whiskerRight (flipHom g) Tot := by
  rw [fubiniEquiv_apply, fubiniEquiv_apply]
  have h1 := totAdjW.homEquiv_naturality_right_symm z g
  have h2 := totAdjW.homEquiv_naturality_right
    ((bicylExchIso r).inv ≫ flipHom ((totAdjW.homEquiv (cyl.obj r) W).symm z)) (flipHom g)
  change (totAdjW.homEquiv (cyl.obj r) W').symm (z ≫ Functor.whiskerRight g Tot) = _ at h1
  rw [h1, flipHom_comp, ← Category.assoc]
  exact h2

/-- **The Fubini isomorphism** `Tot_j Tot_i W ≅ Tot_i Tot_j W`. -/
def fubiniIso : Tot.obj (W ⋙ Tot) ≅ Tot.obj (W.flip ⋙ Tot) :=
  NatIso.ofComponents (fun r => Equiv.toIso (fubiniEquiv W r.unop))
    (fun {r r'} f => by
      ext z
      exact fubiniEquiv_precomp W f.unop z)

lemma fubiniIso_hom_app (r : SimplexCategoryᵒᵖ) (z : (Tot.obj (W ⋙ Tot)).obj r) :
    (fubiniIso W).hom.app r z = fubiniEquiv W r.unop z := rfl

/-- **Naturality of the Fubini isomorphism** in the bicosimplicial object. -/
theorem fubiniIso_naturality {W' : SimplexCategory ⥤ CosimplicialObject SSet.{u}}
    (g : W ⟶ W') :
    Tot.map (Functor.whiskerRight g Tot) ≫ (fubiniIso W').hom =
      (fubiniIso W).hom ≫ Tot.map (Functor.whiskerRight (flipHom g) Tot) := by
  ext r z
  exact fubiniEquiv_postcomp W g r.unop z

end StableAdams.ArithmeticFractureSquare.AffineProducts
