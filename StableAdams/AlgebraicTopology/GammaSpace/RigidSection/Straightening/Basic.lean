module

public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import Aesop.Main
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# One straightening step for diagrams of simplicial sets

The simplicial-set construction of the proof of the straightening lemma, carried out for diagrams
`C ⥤ SSet` (so that it applies sectionwise and naturally to the rigid-section functors
`RS n ⥤ SSet`). For a cospan `X →f₀ Y₀ ←g₀ X₁` of natural transformations:

* `ObjWeak`: objectwise weak natural transformations;
* `mid`, `iM`, `qM`: factor `f₀ = q ∘ i` functorially (`iM_qM`), with `i : X ⟶ X̃` anodyne and
  `q : X̃ ⟶ Y₀` a Kan fibration, through the chosen functorial factorization `ffd`; `i` is
  objectwise weak because anodyne extensions are weak equivalences (`weq_iM`);
* `hat`, `prM`, `jM`: the straightened source `X̂ = X̃ ×_{Y₀} X₁`, the pullback of `q` along `g₀`,
  with its projections `pr : X̂ ⟶ X̃` and `j : X̂ ⟶ X₁`; the pullback is objectwise
  (`isPullback_app`);
* `weq_prM`: if `g₀` is objectwise weak, then `pr` is objectwise weak, by right properness.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory

noncomputable section

universe w v u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

variable {C : Type w} [Category.{v} C]

/-- The weak equivalences of simplicial sets. -/
abbrev W : MorphismProperty SSet.{u} := SSetW.weakEquivalences.{u}

/-- The localization functor to the homotopy category of simplicial sets. -/
abbrev L : SSet.{u} ⥤ (W.{u}).Localization := (W.{u}).Q

/-- **Objectwise weak** natural transformations of diagrams of simplicial sets. -/
def ObjWeak {X Y : C ⥤ SSet.{u}} (θ : X ⟶ Y) : Prop := ∀ c, SSetW.IsWeakEquivalence (θ.app c)

/-- The chosen functorial (anodyne, Kan fibration) factorization of maps of simplicial sets. -/
abbrev ffd : FunctorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u}) :=
  functorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u})

/-- The diagram of arrows of a natural transformation. -/
@[simps]
def arrowF {X Y : C ⥤ SSet.{u}} (f : X ⟶ Y) : C ⥤ Arrow SSet.{u} where
  obj c := Arrow.mk (f.app c)
  map h := Arrow.homMk (X.map h) (Y.map h) (f.naturality h)

/-! ### One step -/

section Step

variable {X Y₀ X₁ : C ⥤ SSet.{u}} (f₀ : X ⟶ Y₀) (g₀ : X₁ ⟶ Y₀)

/-- The middle object `X̃` of the functorial factorization of `f₀`. -/
abbrev mid : C ⥤ SSet.{u} := arrowF f₀ ⋙ ffd.Z

/-- The anodyne part `i : X ⟶ X̃`. -/
def iM : X ⟶ mid f₀ := Functor.whiskerLeft (arrowF f₀) ffd.i

/-- The fibration part `q : X̃ ⟶ Y₀`. -/
def qM : mid f₀ ⟶ Y₀ := Functor.whiskerLeft (arrowF f₀) ffd.p

theorem iM_qM : iM f₀ ≫ qM f₀ = f₀ :=
  NatTrans.ext (funext fun c => ffd.fac_app (f := arrowF f₀ |>.obj c))

instance fibration_qM_app (c : C) : Fibration ((qM f₀).app c) :=
  (fibration_iff _).2 (ffd.hp ((arrowF f₀).obj c))

theorem weq_iM : ObjWeak (iM f₀) := fun c =>
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences _ (ffd.hi ((arrowF f₀).obj c))

/-- The straightened source `X̂ = X̃ ×_{Y₀} X₁`. -/
abbrev hat : C ⥤ SSet.{u} := pullback (qM f₀) g₀

/-- The projection `X̂ ⟶ X̃`. -/
abbrev prM : hat f₀ g₀ ⟶ mid f₀ := pullback.fst (qM f₀) g₀

/-- The map `j : X̂ ⟶ X₁`. -/
abbrev jM : hat f₀ g₀ ⟶ X₁ := pullback.snd (qM f₀) g₀

theorem isPullback_app (c : C) :
    IsPullback ((prM f₀ g₀).app c) ((jM f₀ g₀).app c) ((qM f₀).app c) (g₀.app c) :=
  (IsPullback.of_hasPullback (qM f₀) g₀).map ((evaluation C SSet.{u}).obj c)

/-- **Right properness**: the projection `X̂ ⟶ X̃` is objectwise weak. -/
theorem weq_prM (hg : ObjWeak g₀) : ObjWeak (prM f₀ g₀) := fun c =>
  StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration (isPullback_app f₀ g₀ c).flip (hg c)

end Step

end StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
