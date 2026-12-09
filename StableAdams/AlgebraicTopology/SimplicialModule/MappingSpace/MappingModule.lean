module

public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Fiber
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Fibration
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mapping spaces into simplicial modules, and the fibres of the Tot tower

* `homSub K M`: the natural families `K → M` (maps of simplicial sets `K ⟶ U M`) as an
  `R`-submodule of `Π r, K_r → M_r`; `homSubEquiv : homSub K M ≃ (K ⟶ U M)`;
* `mapMod A M`: the simplicial module `r ↦ homSub (Δ[r] ⊗ A) M`, with
  `mapModIso : U (mapMod A M) ≅ Map(A, U M)` (`mapS`), the restriction `mapModRes` and the
  postcomposition `mapModPost` (linear);
* **`totSSuccFibreModIso`**: for a cosimplicial simplicial set `Z` with a linear structure `L`, the
  fibre of `Tot_{s+1} Z ⟶ Tot_s Z` over the image of any vertex is isomorphic to the underlying
  simplicial set of a simplicial `R`-module (the joint kernel of the restriction to `∂Δ[s+1]` and
  of the linear matching map on `Map(Δ[s+1], Z^{s+1})`): the fibre square of the tower
  (`totSSucc_isPullback`), conjugation of `Map(Δ[s+1], Z^{s+1}) ⟶ Map(∂Δ[s+1], Z^{s+1}) ×
  Map(Δ[s+1], M^{s+1} Z)` to the linear pair `(res, m)`, and translation (`fibreLinIso`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy

/-! ### Natural families into a simplicial module -/

section HomSub

variable {R : Type u} [Ring R]

/-- The natural families `K → M`, as a submodule of `Π r, K_r → M_r`. -/
def homSub (K : SSet.{u}) (M : SimplicialObject (ModuleCat.{u} R)) :
    Submodule R (∀ r : SimplexCategoryᵒᵖ, K.obj r → M.obj r) where
  carrier := {g | ∀ ⦃r r' : SimplexCategoryᵒᵖ⦄ (θ : r ⟶ r') (x : K.obj r),
    g r' (K.map θ x) = (M.map θ).hom (g r x)}
  zero_mem' := by
    intro r r' θ x
    simp
  add_mem' := by
    intro g h hg hh r r' θ x
    simp [hg θ x, hh θ x]
  smul_mem' := by
    intro c g hg r r' θ x
    simp [hg θ x]

variable {K K' : SSet.{u}} {M M' : SimplicialObject (ModuleCat.{u} R)}

/-- A natural family as a map of simplicial sets. -/
def homSubToHom (g : homSub K M) : K ⟶ SimplicialModel.U M where
  app r := TypeCat.ofHom (g.1 r)
  naturality r r' θ := by
    ext x
    exact g.2 θ x

/-- A map of simplicial sets as a natural family. -/
def homToHomSub (f : K ⟶ SimplicialModel.U M) : homSub K M :=
  ⟨fun r x => f.app r x, fun _ _ θ x => congrArg (fun φ => φ x) (f.naturality θ)⟩

/-- `homSub K M ≃ (K ⟶ U M)`. -/
def homSubEquiv (K : SSet.{u}) (M : SimplicialObject (ModuleCat.{u} R)) :
    homSub K M ≃ (K ⟶ SimplicialModel.U M) where
  toFun := homSubToHom
  invFun := homToHomSub
  left_inv _ := rfl
  right_inv _ := rfl

/-- Precomposition, as a linear map. -/
def homSubPre (φ : K' ⟶ K) (M : SimplicialObject (ModuleCat.{u} R)) :
    homSub K M →ₗ[R] homSub K' M where
  toFun g := ⟨fun r x => g.1 r (φ.app r x), fun r r' θ x => by
    have h := congrArg (fun ψ => ψ x) (φ.naturality θ)
    change g.1 r' (φ.app r' (K'.map θ x)) = _
    rw [show φ.app r' (K'.map θ x) = K.map θ (φ.app r x) from h]
    exact g.2 θ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Postcomposition, as a linear map. -/
def homSubPost (K : SSet.{u}) (ψ : M ⟶ M') : homSub K M →ₗ[R] homSub K M' where
  toFun g := ⟨fun r x => (ψ.app r).hom (g.1 r x), fun r r' θ x => by
    change (ψ.app r').hom (g.1 r' (K.map θ x)) = _
    rw [g.2 θ x]
    change ((M.map θ ≫ ψ.app r').hom) (g.1 r x) = ((ψ.app r ≫ M'.map θ).hom) (g.1 r x)
    rw [ψ.naturality]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_smul _ _ _)

lemma homSubToHom_pre (φ : K' ⟶ K) (g : homSub K M) :
    homSubToHom (homSubPre φ M g) = φ ≫ homSubToHom g := rfl

lemma homSubToHom_post (ψ : M ⟶ M') (g : homSub K M) :
    homSubToHom (homSubPost K ψ g) = homSubToHom g ≫ Umap ψ := rfl

end HomSub

/-! ### The mapping simplicial module -/

section MapMod

variable {R : Type u} [Ring R]

/-- **The mapping simplicial module** `Map(A, M)`: `r`-simplices the natural families
`Δ[r] ⊗ A → M`. -/
def mapMod (A : SSet.{u}) (M : SimplicialObject (ModuleCat.{u} R)) :
    SimplicialObject (ModuleCat.{u} R) where
  obj r := ModuleCat.of R (homSub (SSet.stdSimplex.obj r.unop ⊗ A) M)
  map θ := ModuleCat.ofHom (homSubPre (SSet.stdSimplex.map θ.unop ▷ A) M)
  map_id r := by
    ext g k x
    change g.1 k ((SSet.stdSimplex.map (𝟙 r.unop) ▷ A).app k x) = g.1 k x
    rw [CategoryTheory.Functor.map_id, id_whiskerRight]
    rfl
  map_comp θ θ' := by
    ext g k x
    change g.1 k ((SSet.stdSimplex.map (θ'.unop ≫ θ.unop) ▷ A).app k x) =
      g.1 k ((SSet.stdSimplex.map θ.unop ▷ A).app k ((SSet.stdSimplex.map θ'.unop ▷ A).app k x))
    rw [CategoryTheory.Functor.map_comp, comp_whiskerRight]
    rfl

variable (A : SSet.{u}) (M : SimplicialObject (ModuleCat.{u} R))

/-- `U (Map(A, M)) ≅ Map(A, U M)`. -/
def mapModIso : SimplicialModel.U (mapMod A M) ≅ mapS A (SimplicialModel.U M) :=
  NatIso.ofComponents (fun r => (homSubEquiv (SSet.stdSimplex.obj r.unop ⊗ A) M).toIso)
    (fun _ => rfl)

@[simp] lemma mapModIso_hom_app (r : SimplexCategoryᵒᵖ) (g : (mapMod A M).obj r) :
    (mapModIso A M).hom.app r g = homSubToHom g := rfl

variable {A M}

/-- Restriction along `i : A' ⟶ A`, linear. -/
def mapModRes {A' : SSet.{u}} (i : A' ⟶ A) (M : SimplicialObject (ModuleCat.{u} R)) :
    mapMod A M ⟶ mapMod A' M where
  app r := ModuleCat.ofHom (homSubPre (SSet.stdSimplex.obj r.unop ◁ i) M)
  naturality r r' θ := by
    ext g
    apply Subtype.ext
    funext k x
    change g.1 k ((SSet.stdSimplex.map θ.unop ▷ A).app k ((SSet.stdSimplex.obj r'.unop ◁ i).app k x)) =
      g.1 k ((SSet.stdSimplex.obj r.unop ◁ i).app k ((SSet.stdSimplex.map θ.unop ▷ A').app k x))
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, whisker_exchange]

/-- Postcomposition with `ψ : M ⟶ M'`, linear. -/
def mapModPost (A : SSet.{u}) {M' : SimplicialObject (ModuleCat.{u} R)} (ψ : M ⟶ M') :
    mapMod A M ⟶ mapMod A M' where
  app _ := ModuleCat.ofHom (homSubPost _ ψ)
  naturality _ _ _ := rfl

end MapMod

/-! ### Mapping spaces: functoriality in the target -/

/-- Postcomposition `Map(A, Y) ⟶ Map(A, Y')`. -/
def mapSPost (A : SSet.{u}) {Y Y' : SSet.{u}} (g : Y ⟶ Y') : mapS A Y ⟶ mapS A Y' where
  app r := TypeCat.ofHom fun y => (y : SSet.stdSimplex.obj r.unop ⊗ A ⟶ Y) ≫ g
  naturality _ _ _ := by
    ext y
    exact Category.assoc _ _ _

/-- An isomorphism `Y ≅ Y'` induces `Map(A, Y) ≅ Map(A, Y')`. -/
def mapSIso (A : SSet.{u}) {Y Y' : SSet.{u}} (e : Y ≅ Y') : mapS A Y ≅ mapS A Y' where
  hom := mapSPost A e.hom
  inv := mapSPost A e.inv
  hom_inv_id := by
    ext r y
    exact (Category.assoc (y : SSet.stdSimplex.obj r.unop ⊗ A ⟶ Y) _ _).trans
      ((congrArg _ e.hom_inv_id).trans (Category.comp_id _))
  inv_hom_id := by
    ext r y
    exact (Category.assoc (y : SSet.stdSimplex.obj r.unop ⊗ A ⟶ Y') _ _).trans
      ((congrArg _ e.inv_hom_id).trans (Category.comp_id _))

/-! ### Fibres over equal vertices -/

/-- Fibres over equal vertices are isomorphic. -/
def fibreIsoOfEq {E B : SSet.{u}} (p : E ⟶ B) {y y' : B _⦋0⦌} (h : y = y') :
    (fibre p y : SSet.{u}) ≅ (fibre p y' : SSet.{u}) :=
  eqToIso (by rw [h])

/-! ### The fibre of the Tot tower -/

section TotFibre

variable {R : Type u} [Ring R] {Z : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)
  (m : ℕ)

/-- The linear matching map, conjugated to `matchMapAt`. -/
lemma e_matchMapAt :
    (L.e (m + 1)).hom ≫ matchMapAt reedy Z (deg_eq (m + 1)).le =
      Umap (L.matchingMapMod m) ≫ (L.matchingIso m ≪≫ matchFIso Z m).hom := by
  change (L.e (m + 1)).hom ≫ matchMap reedy Z ⦋m + 1⦌ = _
  rw [← matchingMapSSet_matchFIso, ← Category.assoc, ← L.matchingIso_comm, Iso.trans_hom,
    Category.assoc]

/-- The total simplicial module `Map(Δ[m+1], M^{m+1})`. -/
abbrev stageA : SimplicialObject (ModuleCat.{u} R) := mapMod Δ[m + 1] (L.M (m + 1))

/-- The restriction to `∂Δ[m+1]`. -/
abbrev stageF₁ : stageA L m ⟶ mapMod (∂Δ[m + 1] : SSet.{u}) (L.M (m + 1)) :=
  mapModRes (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι (L.M (m + 1))

/-- The linear matching map. -/
abbrev stageF₂ : stageA L m ⟶ mapMod Δ[m + 1] (L.matchingMod m) :=
  mapModPost _ (L.matchingMapMod m)

/-- `U (Map(Δ[m+1], M^{m+1})) ≅ Map(Δ[m+1], Z^{m+1})`. -/
def stageEA : SimplicialModel.U (stageA L m) ≅ mapS Δ[m + 1] (Z.obj ⦋m + 1⦌) :=
  mapModIso _ _ ≪≫ mapSIso _ (L.e (m + 1))

/-- `U (Map(∂Δ[m+1], M^{m+1})) ≅ Map(∂Δ[m+1], Z^{m+1})`. -/
def stageE₁ : SimplicialModel.U (mapMod (∂Δ[m + 1] : SSet.{u}) (L.M (m + 1))) ≅
    mapS (∂Δ[m + 1] : SSet.{u}) (Z.obj ⦋m + 1⦌) :=
  mapModIso _ _ ≪≫ mapSIso _ (L.e (m + 1))

/-- `U (Map(Δ[m+1], matching module)) ≅ Map(Δ[m+1], M^{m+1} Z)`. -/
def stageE₂ : SimplicialModel.U (mapMod Δ[m + 1] (L.matchingMod m)) ≅
    mapS Δ[m + 1] (matchObj Z (m + 1)) :=
  mapModIso _ _ ≪≫ mapSIso _ (L.matchingIso m ≪≫ matchFIso Z m)

/-- **The right map of the fibre square is conjugate to the linear pair `(res, m)`.** -/
lemma stage_conj :
    (stageEA L m).hom ≫ totStageRight Z (m + 1) =
      pairU (stageF₁ L m) (stageF₂ L m) ≫ ((stageE₁ L m).hom ⊗ₘ (stageE₂ L m).hom) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · ext r g
    change SSet.stdSimplex.{u}.obj r.unop ◁ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫
        (homSubToHom g ≫ (L.e (m + 1)).hom) =
      (SSet.stdSimplex.{u}.obj r.unop ◁ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫
        homSubToHom g) ≫ (L.e (m + 1)).hom
    rw [Category.assoc]
  · ext r g
    change (homSubToHom g ≫ (L.e (m + 1)).hom) ≫ matchMapAt reedy Z (deg_eq (m + 1)).le =
      (homSubToHom g ≫ Umap (L.matchingMapMod m)) ≫ (L.matchingIso m ≪≫ matchFIso Z m).hom
    rw [Category.assoc, e_matchMapAt]
    rfl

/-- The joint kernel of the stage. -/
abbrev stageKer : SimplicialObject (ModuleCat.{u} R) := ker₂ (stageF₁ L m) (stageF₂ L m)

/-- **The fibre of `Tot_{m+1} Z ⟶ Tot_m Z`** over the image of a vertex `e` is isomorphic to the
underlying simplicial set of the simplicial module `stageKer L m`. -/
def totSSuccFibreModIso (e : ((TotS (m + 1)).obj Z) _⦋0⦌) :
    (fibre ((totSSucc m).app Z) (((totSSucc m).app Z).app _ e) : SSet.{u}) ≅
      SimplicialModel.U (stageKer L m) :=
  let e' := (stageEA L m).inv.app _ ((totStageTop Z (m + 1)).app _ e)
  have he : (stageEA L m).hom.app _ e' = (totStageTop Z (m + 1)).app _ e := by
    change ((stageEA L m).inv ≫ (stageEA L m).hom).app _ _ = _
    rw [Iso.inv_hom_id]
    rfl
  fibreIsoOfIsPullback (totSSucc_isPullback Z m) e ≪≫
    fibreIsoOfEq _ (by rw [he]) ≪≫
    (fibreIsoOfConj (stageEA L m) (tensorIso (stageE₁ L m) (stageE₂ L m)) _ _
      (stage_conj L m) e').symm ≪≫
    fibreLinIso (stageF₁ L m) (stageF₂ L m) e'

end TotFibre

end StableAdams.ArithmeticFractureSquare.BKCompleteness
