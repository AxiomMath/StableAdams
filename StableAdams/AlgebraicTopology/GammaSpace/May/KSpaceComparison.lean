module

public import StableAdams.AlgebraicTopology.GammaSpace.May.SingularNerve
public import StableAdams.AlgebraicTopology.GammaSpace.May.KSpaceSingularNerve

@[expose] public section

/-!
# The continuous and the k-native May Γ-spaces agree

A continuous internal (permutative) category is an internal (permutative) category in k-spaces whose
spaces are also weak Hausdorff: `ContArrowCat.toKArrowCat`, `ContPermCat.toKPermCat` forget this.
The two constructions of May's singular-nerve Γ-space use the same formulas, so they agree
definitionally, step by step:

* the pointed singular nerves: `ptSingFunctor_eq` (`PtContArrowCat.toPtKArrowCat` forgets weak
  Hausdorffness);
* the Γ-categories: `mayGammaOnGammaSkeleton_comp_toPtKArrowCat`, the continuous Γ-category pointed
  at the unit
  is `mayGammaK` of the underlying k-permutative category;
* the composites: **`maySingFunctor_eq_kSpace`**, **`maySingGamma_eq_kSpace`**.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.KBar

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification

/-- A continuous internal category, forgetting that its spaces are weak Hausdorff. -/
def ContArrowCat.toKArrowCat (C : ContArrowCat.{u}) : KArrowCat.{u} where
  toArrowCat := C.toArrowCat
  cgOb := C.cgOb
  cgMor := C.cgMor
  continuous_src := C.continuous_src
  continuous_tgt := C.continuous_tgt
  continuous_ident := C.continuous_ident
  continuous_comp := C.continuous_comp

/-- A continuous internal functor, as an internal functor of internal categories in k-spaces. -/
def ContArrowFunctor.toKArrowFunctor {A B : ContArrowCat.{u}} (Φ : ContArrowFunctor A B) :
    KArrowFunctor A.toKArrowCat B.toKArrowCat where
  obMap := Φ.obMap
  morMap := Φ.morMap
  continuous_obMap := Φ.continuous_obMap
  continuous_morMap := Φ.continuous_morMap
  src_morMap := Φ.src_morMap
  tgt_morMap := Φ.tgt_morMap
  morMap_ident := Φ.morMap_ident
  morMap_comp := Φ.morMap_comp

/-- A continuous permutative category, forgetting that its spaces are weak Hausdorff. -/
def ContPermCat.toKPermCat (P : ContPermCat.{u}) : KPermCat.{u} where
  toPermCat := P.toPermCat
  cgOb := P.cgOb
  cgMor := P.cgMor
  continuous_src := P.continuous_src
  continuous_tgt := P.continuous_tgt
  continuous_ident := P.continuous_ident
  continuous_comp := P.continuous_comp
  continuous_tensorOb := P.continuous_tensorOb
  continuous_tensorMor := P.continuous_tensorMor
  continuous_sym := P.continuous_sym

/-- The singular nerve does not see the weak Hausdorff condition. -/
theorem ContArrowCat.toKArrowCat_singNerve (C : ContArrowCat.{u}) :
    C.toKArrowCat.singNerve = C.singNerve :=
  rfl

end StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

/-- Forgetting weak Hausdorffness of a pointed continuous internal category. -/
def PtContArrowCat.toPtKArrowCat : PtContArrowCat.{u} ⥤ MayGamma.PtKArrowCat.{u} where
  obj A := ⟨A.cat.toKArrowCat, A.pt⟩
  map F := ⟨F.functor.toKArrowFunctor, F.map_pt⟩

/-- **The two pointed singular nerves agree**: the continuous one is the k-space one after
forgetting weak
Hausdorffness. -/
theorem ptSingFunctor_eq :
    ptSingFunctor.{u} = PtContArrowCat.toPtKArrowCat ⋙ MayGamma.ptSingFunctor := rfl

/-- **The two Γ-categories agree**: May's continuous Γ-category, pointed at the unit object and
with weak
Hausdorffness forgotten, is the k-native Γ-category of the underlying k-permutative category. -/
theorem mayGammaOnGammaSkeleton_comp_toPtKArrowCat (P : ContPermCat.{u}) :
    mayGammaOnGammaSkeleton P ⋙ ContPermCat.toPtContArrowCat ⋙ PtContArrowCat.toPtKArrowCat =
      MayGamma.mayGammaK P.toKPermCat := rfl

/-- **The two singular-nerve Γ-objects agree.** -/
theorem maySingFunctor_eq_kSpace (P : ContPermCat.{u}) :
    maySingFunctor P = MayGamma.maySingFunctor P.toKPermCat := rfl

/-- **The two singular-nerve May Γ-spaces agree**: `maySingGamma P` is the k-native
`maySingGamma` of the
underlying k-permutative category. -/
theorem maySingGamma_eq_kSpace (P : ContPermCat.{u}) :
    maySingGamma P = MayGamma.maySingGamma P.toKPermCat := rfl

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
