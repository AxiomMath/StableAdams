module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.MarkedSimplicialCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.RelativeSimplicialFunctor
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict simplicial coefficient families over the degreewise marked arrows

Generic layer for `degreewise-hammock-relative-homotopy-invariance`.

* `ContraFam M`, `CovFam M`: for every degree `k` a functor `Γ_k : W_kᵒᵖ ⥤ Cat` (resp.
  `W_k ⥤ Cat`) on the marked arrows `W_k = WCat (M.U k)` with transition functors
  `T_θ(z) : Γ_k(z) ⥤ Γ_{k'}(θ^* z)` compatible with the actions, strictly functorial in `θ`;
* `ContraFam.toF`, `CovFam.toG`: the corresponding `TwoSidedGrothendieckInvariance.FixedObj` coefficient families over the
  fixed-object simplicial category `mSCat M ob`;
* `ContraFamMap`, `CovFamMap`: entrywise maps along a relative simplicial functor, compatible
  with actions and transitions, and the resulting `FMap`, `GMap` over `markedSFun`.
-/

open CategoryTheory Limits Opposite Simplicial SimplicialCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
  StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamGrRel

lemma natTrans_heq {J K : Type*} [Category J] [Category K] {P Q Q' : J ⥤ K} (h : Q = Q')
    (α : P ⟶ Q) (β : P ⟶ Q') (hc : ∀ x, HEq (α.app x) (β.app x)) : HEq α β := by
  subst h
  exact heq_of_eq (NatTrans.ext (funext fun x => eq_of_heq (hc x)))

section Fam

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (M : DegMarking C)

/-- The marked arrows in degree `k`. -/
abbrev Wk (k : SimplexCategoryᵒᵖ) : Type u := WCat (M.U k.unop.len)

/-- The simplex operator on marked arrows. -/
abbrev wθ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') : Wk M k ⥤ Wk M k' :=
  wMap (opF θ.unop) (M.compat θ.unop)

/-- **A strict simplicial family of contravariant coefficients.** -/
structure ContraFam where
  Γ : ∀ k : SimplexCategoryᵒᵖ, (Wk M k)ᵒᵖ ⥤ Cat.{u, u}
  T : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (z : Wk M k),
    (Γ k).obj (op z) ⥤ (Γ k').obj (op ((wθ M θ).obj z))
  hT : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {z z' : Wk M k} (u : z ⟶ z'),
    ((Γ k).map u.op).toFunctor ⋙ T θ z = T θ z' ⋙ ((Γ k').map ((wθ M θ).map u).op).toFunctor
  T_id : ∀ (k : SimplexCategoryᵒᵖ) (z : Wk M k), T (𝟙 k) z = 𝟭 _
  T_comp : ∀ {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'') (z : Wk M k),
    T (θ ≫ θ') z = T θ z ⋙ T θ' ((wθ M θ).obj z)

/-- **A strict simplicial family of covariant coefficients.** -/
structure CovFam where
  Γ : ∀ k : SimplexCategoryᵒᵖ, Wk M k ⥤ Cat.{u, u}
  T : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (z : Wk M k),
    (Γ k).obj z ⥤ (Γ k').obj ((wθ M θ).obj z)
  hT : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {z z' : Wk M k} (u : z ⟶ z'),
    ((Γ k).map u).toFunctor ⋙ T θ z' = T θ z ⋙ ((Γ k').map ((wθ M θ).map u)).toFunctor
  T_id : ∀ (k : SimplexCategoryᵒᵖ) (z : Wk M k), T (𝟙 k) z = 𝟭 _
  T_comp : ∀ {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'') (z : Wk M k),
    T (θ ≫ θ') z = T θ z ⋙ T θ' ((wθ M θ).obj z)

variable {M} {O : Type u} (ob : O → C)

/-- The contravariant coefficient family over `mSCat M ob`. -/
def ContraFam.toF (Φ : ContraFam M) : FCoeff (mSCat M ob) where
  F k := (eW M ob k).op ⋙ Φ.Γ k
  φ {k k'} θ :=
    { app z := (Φ.T θ ((eW M ob k).obj z.unop)).toCatHom
      naturality z z' u := Cat.Hom.ext (Φ.hT θ ((eW M ob k).map u.unop)) }
  φ_id k := natTrans_heq (by rw [trF_id]; rfl) _ _ fun z =>
    heq_of_eq (congrArg Functor.toCatHom (Φ.T_id k _))
  φ_comp θ θ' := natTrans_heq (by rw [trF_comp]; rfl) _ _ fun z =>
    heq_of_eq (congrArg Functor.toCatHom (Φ.T_comp θ θ' _))

/-- The covariant coefficient family over `mSCat M ob`. -/
def CovFam.toG (Φ : CovFam M) : GCoeff (mSCat M ob) where
  G k := eW M ob k ⋙ Φ.Γ k
  ψ {k k'} θ :=
    { app z := (Φ.T θ ((eW M ob k).obj z)).toCatHom
      naturality z z' u := Cat.Hom.ext (Φ.hT θ ((eW M ob k).map u)) }
  ψ_id k := natTrans_heq (by rw [trF_id]; rfl) _ _ fun z =>
    heq_of_eq (congrArg Functor.toCatHom (Φ.T_id k _))
  ψ_comp θ θ' := natTrans_heq (by rw [trF_comp]; rfl) _ _ fun z =>
    heq_of_eq (congrArg Functor.toCatHom (Φ.T_comp θ θ' _))

end Fam

/-! ### Maps of families along a relative simplicial functor -/

section Maps

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]
  {D : Type u} [Category.{u} D] [SimplicialCategory D]
  {M : DegMarking C} {M' : DegMarking D} (F : RelSF M M')

/-- `F` on the marked arrows in degree `k`. -/
abbrev wF (k : SimplexCategoryᵒᵖ) : Wk M k ⥤ Wk M' k :=
  wMap (degF F k.unop.len) (degF_rel F _)

/-- **`F` restricted to marked simplices**, an identity-on-objects simplicial functor over the
object set `C`. -/
def markedSFun : SFun (mSCat M id) (mSCat M' F.obj) where
  app a b :=
    { app k := TypeCat.ofHom fun f => ⟨(F.hom a b).app k f.1, F.rel _ f.1 f.2⟩
      naturality k k' θ := by
        ext f
        apply Subtype.ext
        change (F.hom a b).app k' ((sHom a b).map θ f.1) =
          (sHom (F.obj a) (F.obj b)).map θ ((F.hom a b).app k f.1)
        exact ConcreteCategory.congr_hom ((F.hom a b).naturality θ) f.1 }
  map_id z k := Subtype.ext (F.map_id k.unop.len z)
  map_comp f g := Subtype.ext (F.map_comp _ f.1 g.1)

/-- **An entrywise map of contravariant families along `F`.** -/
structure ContraFamMap (Φ : ContraFam M) (Φ' : ContraFam M') where
  μ : ∀ (k : SimplexCategoryᵒᵖ) (z : Wk M k), (Φ.Γ k).obj (op z) ⥤ (Φ'.Γ k).obj (op ((wF F k).obj z))
  hμ : ∀ (k : SimplexCategoryᵒᵖ) {z z' : Wk M k} (u : z ⟶ z'),
    ((Φ.Γ k).map u.op).toFunctor ⋙ μ k z = μ k z' ⋙ ((Φ'.Γ k).map ((wF F k).map u).op).toFunctor
  comm : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (z : Wk M k),
    Φ.T θ z ⋙ μ k' ((wθ M θ).obj z) = μ k z ⋙ Φ'.T θ ((wF F k).obj z)

/-- **An entrywise map of covariant families along `F`.** -/
structure CovFamMap (Φ : CovFam M) (Φ' : CovFam M') where
  μ : ∀ (k : SimplexCategoryᵒᵖ) (z : Wk M k), (Φ.Γ k).obj z ⥤ (Φ'.Γ k).obj ((wF F k).obj z)
  hμ : ∀ (k : SimplexCategoryᵒᵖ) {z z' : Wk M k} (u : z ⟶ z'),
    ((Φ.Γ k).map u).toFunctor ⋙ μ k z' = μ k z ⋙ ((Φ'.Γ k).map ((wF F k).map u)).toFunctor
  comm : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (z : Wk M k),
    Φ.T θ z ⋙ μ k' ((wθ M θ).obj z) = μ k z ⋙ Φ'.T θ ((wF F k).obj z)

variable {F}

/-- The induced `FMap`. -/
def ContraFamMap.toFMap {Φ : ContraFam M} {Φ' : ContraFam M'} (m : ContraFamMap F Φ Φ') :
    FMap (markedSFun F) (Φ.toF id) (Φ'.toF F.obj) where
  m k :=
    { app z := (m.μ k ((eW M id k).obj z.unop)).toCatHom
      naturality z z' u := Cat.Hom.ext (m.hμ k ((eW M id k).map u.unop)) }
  nat θ := natTrans_heq (FMap_comp_obj_eq _ _ θ) _ _ fun z => heq_of_eq (congrArg Functor.toCatHom (m.comm θ _))

/-- The induced `GMap`. -/
def CovFamMap.toGMap {Φ : CovFam M} {Φ' : CovFam M'} (m : CovFamMap F Φ Φ') :
    GMap (markedSFun F) (Φ.toG id) (Φ'.toG F.obj) where
  m k :=
    { app z := (m.μ k ((eW M id k).obj z)).toCatHom
      naturality z z' u := Cat.Hom.ext (m.hμ k ((eW M id k).map u)) }
  nat θ := natTrans_heq (GMap_comp_obj_eq _ _ θ) _ _ fun z =>
    heq_of_eq (congrArg Functor.toCatHom (m.comm θ _))

end Maps

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
