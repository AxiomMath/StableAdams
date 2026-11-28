module

public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.PathComponent
public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.LevelOne
public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.Connected

@[expose] public section

/-!
# The Γ-space `Sing |Z(-)|`

For a Γ-space `Z`:

* `SgB Z (T) = Sing |Z(T)|`, with the unit `uB Z : Z ⟶ SgB Z`, objectwise weak (`uB_weak`);
* `SgB Z` is special for special `Z` (`sgB_isSpecial`).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PtTop
 StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap

/-! ### The functor `Sing |-|` -/

/-- `K ↦ Sing |K|`. -/
def sgF : PtSSet.{u} ⥤ PtSSet.{u} := rpF ⋙ singFunctor

/-- The unit `K ⟶ Sing |K|`. -/
def uF : 𝟭 PtSSet.{u} ⟶ sgF where
  app K := OmegaSpectrumReplacement.uK K
  naturality _ _ f := OmegaSpectrumReplacement.uK_naturality f

lemma isReduced_sgF (F : FinPt ⥤ PtSSet.{u}) (hF : IsReduced F) : IsReduced (F ⋙ sgF) :=
  fun K => by
    have : Subsingleton (rpF.obj (F.obj (FinPt.of 0))).X := subsingleton_real _ hF
    exact subsingleton_sing _ K

/-- **`Sing |Z(-)|`** as a Γ-space. -/
def SgB (Z : GammaSpace.{u}) : GammaSpace.{u} := ⟨Z.obj ⋙ sgF, isReduced_sgF Z.obj Z.property⟩

/-- The unit `uB Z : Z ⟶ SgB Z`. -/
def uB (Z : GammaSpace.{u}) : Z ⟶ SgB Z := ObjectProperty.homMk (Functor.whiskerLeft Z.obj uF)

lemma uB_weak (Z : GammaSpace.{u}) (T : FinPt) :
    SSetW.IsWeakEquivalence (toSSet.map ((uB Z).hom.app T)) :=
  KanQuillen.isWeakEquivalence_unit _

lemma sgB_isSpecial (Z : GammaSpace.{u}) (hZ : Z.IsSpecial) : (SgB Z).IsSpecial :=
  (GammaSpace.isSpecial_iff_of_isLevelWeakEquivalence (uB Z).hom (uB_weak Z)).1 hZ

/-! ### The composite `A(T) ⟶ Z(T) ⟶ Sing |Z(T)|` -/

section LiftGamma

variable {A Z : GammaSpace.{u}} (a : A ⟶ Z) (hA : IsConnectedG A)

/-- The underlying map `A(T) ⟶ Z(T) ⟶ Sing |Z(T)|`. -/
abbrev gT (T : FinPt) : toSSet.obj (A.obj.obj T) ⟶
    TopCat.toSSet.obj (OmegaSpectrumReplacement.rp (Z.obj.obj T)).X :=
  toSSet.map (a.hom.app T ≫ OmegaSpectrumReplacement.uK (Z.obj.obj T))

end LiftGamma

end StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover
