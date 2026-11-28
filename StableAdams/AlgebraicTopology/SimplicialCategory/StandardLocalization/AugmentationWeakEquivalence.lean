module

public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.HammockResolution
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ExtraDegeneracy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The augmentation map `a : D(C, W) ⥤ H(C, W)` is homwise weak

For a relative
category `(C, W)` (`X : Cat.{u, u}`, `W` multiplicative):

* `epsR X W`: the augmentation `ε : (R_• C, R_• W) → (C, W)` as an actual relative simplicial
  functor (`DegreewiseHammockInvariance.HamInv.RelSF`) into the constant simplicial relative category
  (`DegreewiseHammockInvariance.HamInv.ConstSC`, `constMarking W`), identity on the object set;
* `weak_epsR_hom`: on hom simplicial sets it is the augmentation `R_• C(x, y) → c C(x, y)`
  followed by the vertex bijection; the explicit extra degeneracy (`NormalizedFreeResolution.FreeRes.extraDegeneracy`)
  makes it weak (`MonadicBarRectification.Cyl.weak_hom_of_extraDegeneracy`, the product-cylinder argument);
* `weak_epsR_marked`: the same on the marked subcategory `R_• W → W`, using the restricted extra
  degeneracy `NormalizedFreeResolution.FreeRes.extraDegeneracyW`;
* `aFun_eq_HqMap`: the adapter: `a` on the hom `D(C,W)(x,y)` *is* the diagonal of the
  degreewise hammock map `diag (HqMap (epsR X W) x y)`;
* `weak_aFun`: hence `a` is weak on every hom simplicial set
  (`DegreewiseHammockInvariance.HamInv.degreewise_hammock_relative_homotopy_invariance_const`).

The homwise sections are used only for the hom weak equivalences; no section is claimed to
preserve composition.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionHammockComparison.AugW

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat
  StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordFamily

/-- A map of simplicial sets which is bijective in every degree is an isomorphism. -/
lemma isIso_of_bijective_app {A B : SSet.{u}} (f : A ⟶ B)
    (h : ∀ n, Function.Bijective (f.app n)) : IsIso f :=
  (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 (h n)

lemma weak_of_bijective_app {A B : SSet.{u}} (f : A ⟶ B)
    (h : ∀ n, Function.Bijective (f.app n)) : SSetW.IsWeakEquivalence f := by
  have := isIso_of_bijective_app f h
  exact SSetW.isWeakEquivalence_of_isIso f

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **The augmentation `ε : (R_• C, R_• W) → (C, W)`** as a relative simplicial functor into the
constant simplicial relative category, identity on objects. -/
def epsR : RelSF (markR X W) (constMarking (B := (X : Type u)) W) where
  obj x := (show X from x)
  hom x y := (epsF X).map x y
  map_id q x := (evF X q).map_id x
  map_comp q _ _ _ f g := (evF X q).map_comp f g
  rel q _ _ f hf := evF_rel X W q f hf

lemma epsR_obj_bijective : Function.Bijective (epsR X W).obj :=
  Function.bijective_id

/-- The vertex bijection `c (F C)(x, y)_{deg 0} ⟶ c C(x, y)`. -/
def cMap (x y : X) :
    (SimplicialObject.const (Type u)).obj (HomAt X 0 x y) ⟶
      SimplicialCategory.sHom (C := ConstSC (X : Type u)) x y where
  app _ := TypeCat.ofHom fun f => homAtEquiv X 0 x y f
  naturality _ _ _ := rfl

/-- **`ε` on homs is the augmentation `R_• C(x,y) → c C(x,y)` followed by the vertex
bijection.** -/
lemma epsR_hom_eq (x y : RC X) :
    (epsR X W).hom x y = (homAug X (show X from x) (show X from y)).hom ≫ cMap X _ _ := rfl

/-- **`ε` is weak on every hom simplicial set.** -/
theorem weak_epsR_hom (x y : RC X) : SSetW.IsWeakEquivalence ((epsR X W).hom x y) := by
  rw [epsR_hom_eq]
  refine (MonadicBarRectification.Cyl.weak_hom_of_extraDegeneracy _ (extraDegeneracy X _ _)).comp ?_
  exact weak_of_bijective_app _ fun _ => (homAtEquiv X 0 _ _).bijective

/-! ### The marked part -/

lemma isW_iff_zero {x y : X} (f : HomAt X 0 x y) : IsW W f ↔ W (homAtEquiv X 0 x y f) := by
  obtain ⟨⟨a, b, g⟩, ha, hb⟩ := f
  subst ha hb
  have e : homAtEquiv X 0 (toX X a) (toX X b) ⟨⟨a, b, g⟩, rfl, rfl⟩ = g :=
    homAtEquiv_zero_mk (X := X) (x := a) (y := b) g
  rw [e]
  rfl

/-- The marked hom of `R_• C` compared with `R_• W(x, y)`. -/
def iMap (a b : RC X) :
    DegreewiseHammockInvariance.HamInv.mHom (markR X W) id a b ⟶ homSSetW X W (show X from a) (show X from b) where
  app _ := TypeCat.ofHom fun f => f
  naturality _ _ _ := rfl

/-- The marked vertex bijection `c W(x,y)_{F} ⟶ c W(x,y)`. -/
def cMapW (a b : RC X) :
    (SimplicialObject.const (Type u)).obj {f : HomAt X 0 (show X from a) (show X from b) // IsW W f} ⟶
      DegreewiseHammockInvariance.HamInv.mHom (constMarking (B := (X : Type u)) W) (epsR X W).obj a b where
  app _ := TypeCat.ofHom fun f => ⟨homAtEquiv X 0 _ _ f.1, (isW_iff_zero X W f.1).1 f.2⟩
  naturality _ _ _ := rfl

lemma cMapW_bijective (a b : RC X) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((cMapW X W a b).app n) := by
  constructor
  · intro f g h
    exact Subtype.ext ((homAtEquiv X 0 _ _).injective (congrArg Subtype.val h))
  · intro g
    refine ⟨⟨(homAtEquiv X 0 _ _).symm g.1, (isW_iff_zero X W _).2 ?_⟩, ?_⟩
    · erw [Equiv.apply_symm_apply]; exact g.2
    · exact Subtype.ext ((homAtEquiv X 0 _ _).apply_symm_apply g.1)

lemma markedSFun_epsR_eq (a b : RC X) :
    (markedSFun (epsR X W)).app a b =
      iMap X W a b ≫ (homAugW X W (show X from a) (show X from b)).hom ≫ cMapW X W a b := rfl

/-- **`ε` is weak on every marked hom simplicial set** `R_• W(x,y) → W(x,y)`. -/
theorem weak_epsR_marked (a b : RC X) :
    SSetW.IsWeakEquivalence ((markedSFun (epsR X W)).app a b) := by
  rw [markedSFun_epsR_eq]
  refine (weak_of_bijective_app _ fun _ => Function.bijective_id).comp
    ((MonadicBarRectification.Cyl.weak_hom_of_extraDegeneracy _ (extraDegeneracyW X W _ _)).comp ?_)
  exact weak_of_bijective_app _ (cMapW_bijective X W a b)

/-! ### The adapter: `a` is the diagonal of the degreewise hammock map -/

/-- `D(C,W)(x,y)` compared with the diagonal of `q ↦ H(R_q C, R_q W)(x,y)`. -/
def e1 (x y : DC X W) :
    SimplicialCategory.sHom x y ⟶ Bisimplicial.diag.obj (Hq (markR X W) x y) where
  app _ := TypeCat.ofHom fun w => w
  naturality _ _ θ := by
    ext w
    exact (RWord.map_restrict (opF θ.unop) ((markR X W).compat θ.unop) θ.unop w).symm

lemma opF_const {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    (opF θ : Deg (ConstSC (X : Type u)) q ⥤ Deg (ConstSC (X : Type u)) p) =
      (𝟭 (Deg (ConstSC (X : Type u)) q) : Deg (ConstSC (X : Type u)) q ⥤
        Deg (ConstSC (X : Type u)) p) :=
  CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

instance constMarking_mult (q : ℕ) :
    ((constMarking (B := (X : Type u)) W).U q).IsMultiplicative :=
  (constMarking (B := (X : Type u)) W).mult q

lemma map_opF_const {p q n : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (x y : X)
    (w : RWord ((constMarking (B := (X : Type u)) W).U q) n (toDeg q x) (toDeg q y)) :
    w.map (opF θ) ((constMarking (B := (X : Type u)) W).compat θ) = w := by
  exact eq_of_heq ((map_heq_of_eq w (V'' := (constMarking (B := (X : Type u)) W).U p)
    (G := (𝟭 (Deg (ConstSC (X : Type u)) q) :
      Deg (ConstSC (X : Type u)) q ⥤ Deg (ConstSC (X : Type u)) p))
    (hF := (constMarking (B := (X : Type u)) W).compat θ) (hG := fun _ _ _ h => h)
    (opF_const X θ)).trans (heq_of_eq (RWord.map_id w)))

/-- The diagonal of the constant `q ↦ H(C, W)(x,y)` compared with `H(C,W)(x,y)`. -/
def e2 (x y : X) :
    Bisimplicial.diag.obj (Hq (constMarking (B := (X : Type u)) W) x y) ⟶
      SimplicialCategory.sHom (C := HCat W) x y where
  app _ := TypeCat.ofHom fun w => w
  naturality n m θ := by
    ext w
    exact congrArg (RWord.restrict θ.unop) (map_opF_const X W θ.unop x y w)

/-- **The adapter**: `a` on `D(C,W)(x,y)` is the diagonal of the degreewise hammock map
`HqMap ε x y`, up to the identity comparisons `e1`, `e2`. -/
lemma aFun_eq_HqMap (x y : DC X W) :
    (aFun X W).map x y = e1 X W x y ≫ Bisimplicial.diag.map (HqMap (epsR X W) x y) ≫
      e2 X W (show X from x) (show X from y) := by
  ext n w
  rfl

/-- **Part `a`**: the augmentation map `a : D(C, W) ⥤ H(C, W)` is weak on every hom
simplicial set. -/
theorem weak_aFun (x y : DC X W) : SSetW.IsWeakEquivalence ((aFun X W).map x y) := by
  rw [aFun_eq_HqMap]
  refine (weak_of_bijective_app _ fun _ => Function.bijective_id).comp
    ((degreewise_hammock_relative_homotopy_invariance_const W (epsR X W)
      (epsR_obj_bijective X W) (weak_epsR_marked X W) (weak_epsR_hom X W) x y).comp ?_)
  exact weak_of_bijective_app _ fun _ => Function.bijective_id

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionHammockComparison.AugW
