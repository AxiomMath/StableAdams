module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.SphereSystemMaps
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Section maps of morphisms of Γ-spaces with rigid sections, and the legs of the glued zigzag

* `secNat h n I`: the map of rigid-section functors `RS n ⥤ SSet` at `(𝐧, I)` of a morphism `h` of
  Γ-spaces with rigid sections (`secNat_app`, `secNat_comp`); it is objectwise weak when `h` is an
  equivalence (`objWeak_secNat`);
* `ZWeak`, `isEquiv_rigZ`: the backward leg `z = rigZ` is an equivalence given the sectionwise
  weakness of `Ét_p` of the induced maps of rigid nerves of `z`;
* `etS`, `ptS`, `etGL`: `Ét_p` of the normalizer Γ-space of a sphere system, the normalizer Γ-space
  of the complex points, and `Ét_p` of the general-linear Γ-space, each at a vertex;
* `ptsToEt`: the forward map `ptS ⟶ etS`, the lift `η̃` of the completion pairing followed by `α̃`.
-/

open CategoryTheory Limits Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### Maps of rigid-section functors -/

/-- The map of rigid-section functors at `(𝐧, I)`. -/
def secNat {A B : RigSObj.{u}} (h : A ⟶ B) (n : ℕ) (I : Vec n) : A.X.sec n I ⟶ B.X.sec n I where
  app S := (show RigSHom _ _ from h).φ n I S
  naturality _ _ g := (show RigSHom _ _ from h).φ_natural n I g

theorem secNat_app {A B : RigSObj.{u}} (h : A ⟶ B) (n : ℕ) (I : Vec n) (S : RS n) :
    (secNat h n I).app S = (show RigSHom _ _ from h).φ n I S := rfl

theorem secNat_comp {A B D : RigSObj.{u}} (h : A ⟶ B) (k : B ⟶ D) (n : ℕ) (I : Vec n) :
    secNat (h ≫ k) n I = secNat h n I ≫ secNat k n I := rfl

theorem objWeak_secNat {A B : RigSObj.{u}} {h : A ⟶ B} (hh : RigSObj.IsEquiv h) (n : ℕ) (I : Vec n) :
    ObjWeak (secNat h n I) := fun S => hh n I S

/-! ### The legs of the paper's glued zigzag -/

variable (p : ℕ) [Fact p.Prime]

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p
local notation "Kt" => etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)

/-- The genuine external input on `z`: `Ét_p` of the induced maps of rigid nerves `𝒟¹ → 𝒮` are weak. -/
def ZWeak (E : LFTSimp ⥤ SSet.{1}) : Prop :=
  ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)),
    SSetW.IsWeakEquivalence (E.map (homRC goodFactors_EN goodFactors_SN (sphereZHom specC) J S))

/-- **`z` is an equivalence of Γ-spaces with rigid sections**, given the nerve-level input. -/
theorem isEquiv_rigZ {E : LFTSimp ⥤ SSet.{1}} (hz : ZWeak E) (e e' : Vtx E) :
    RigSObj.IsEquiv (rigZ E e e') := fun _ _ _ => weq_collapseMap _ _ (hz _ _)

/-- `Ét_p` of the normalizer Γ-space of a sphere system, at a vertex. -/
abbrev etS (e : Vtx (etF Cp ⋙ ihom Kt)) :=
  etRigObj _ goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) (etF Cp ⋙ ihom Kt) e

/-- The normalizer Γ-space of the complex points, at a vertex. -/
abbrev ptS (eP : Vtx (ptsF Cp)) :=
  etRigObj _ goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) (ptsF Cp) eP

/-- `Ét_p` of the general-linear Γ-space, at a vertex. -/
abbrev etGL (e : Vtx (etF Cp ⋙ ihom Kt)) :=
  etRigObj _ goodFactors_DGL (basepointFixed_DGL specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_DGL specC) (etF Cp ⋙ ihom Kt) e

/-- The forward map `𝓝(ℂ, 𝒮(ℂ)) → Ét_p 𝓝(𝒮)`: the lift `η̃` of the completion pairing followed by `α̃`. -/
abbrev ptsToEt (eP : Vtx (ptsF Cp)) (eS : Vtx (setF Cp ⋙ ihom Kt)) (eE : Vtx (etF Cp ⋙ ihom Kt)) :
    ptS p eP ⟶ etS p eE :=
  rowEta p goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) eP eS ≫
    rowAlpha p goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) eS eE

variable {P : GradedPermCat (Over specC)} (hP : GoodFactors P) (hpt : P.BasepointFixed) (hcs : ConstSymm P)

end StableAdams.ArithmeticFractureSquare.ModP.Et
