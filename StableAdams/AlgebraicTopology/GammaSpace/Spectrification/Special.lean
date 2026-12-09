module

public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Naturality
public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.DerivedPullback
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesFiniteLimits
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.FilteredColimit
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `G_A^s` is special for every special `A`

With no
grouplikeness hypothesis: for a special Γ-space `A` (any universe) the Γ-space
`G_A^s : S ↦ (Q ∇ A_S)₀` is special (`GAs_isSpecial`).

Route. Let `Π = ∏ᵢ A_𝟏` (`n` factors, the categorical product of Γ-spaces) and
`σ = (A_{pᵢ})ᵢ : A_𝐧 → Π`.

* `σ` is an objectwise weak equivalence: after the canonical iso `Π(T) ≅ A(𝟏 ∧ T)ⁿ` it is the
  parameter Segal map `segR` (`sig_weak`);
* `τ = (∇ πᵢ)ᵢ : ∇ Π → ∏ᵢ ∇ A_𝟏` is a level weak equivalence, being a degreewise bijection
  (`tau_levelWeak`);
* `Q` preserves level weak equivalences and finite products
  (`Spectrum.qFunctor_preservesFiniteLimits`), and level `0` preserves products, so the Segal
  map of `G_A^s` at `𝐧` is `Q(∇σ ≫ τ)₀` followed by the canonical iso
  `(Q ∏ ∇A_𝟏)₀ ≅ ((Q ∇ A_𝟏)₀)ⁿ` (`segalMap_GAs_eq`).

Generic tools: `powFanIsLimit` (the degreewise power `SSetPow X n` is a product in `SSet`),
`isIso_toPow` (the comparison of any product fan with `SSetPow` is an iso).
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification

/-! ### The degreewise power is a product -/

section Pow

variable (X : SSet.{u}) (n : ℕ)

/-- The projection `Xⁿ → X`. -/
def powProj (i : Fin n) : SSetPow X n ⟶ X where
  app _ := TypeCat.ofHom fun x => x i
  naturality _ _ _ := rfl

/-- The fan `(Xⁿ, (prᵢ))`. -/
def powFan : Fan (fun _ : Fin n => X) := Fan.mk (SSetPow X n) (powProj X n)

/-- **`SSetPow X n` is the product of `n` copies of `X`.** -/
def powFanIsLimit : IsLimit (powFan X n) :=
  Fan.IsLimit.mk _ (fun s =>
    { app := fun K => TypeCat.ofHom fun y i => (s.proj i).app K y
      naturality := fun K L θ => by
        ext y
        funext i
        exact ConcreteCategory.congr_hom ((s.proj i).naturality θ) y })
    (fun s i => rfl)
    (fun s m hm => by
      ext K y
      funext i
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm i) K) y)

variable {X n}

/-- The comparison of a fan with `Xⁿ`. -/
def toPow (c : Fan (fun _ : Fin n => X)) : c.pt ⟶ SSetPow X n := (powFanIsLimit X n).lift c

lemma toPow_app (c : Fan (fun _ : Fin n => X)) (K : SimplexCategoryᵒᵖ) (y : c.pt.obj K)
    (i : Fin n) : (toPow c).app K y i = (c.proj i).app K y := rfl

/-- **The comparison of a product fan with `Xⁿ` is an isomorphism.** -/
lemma isIso_toPow {c : Fan (fun _ : Fin n => X)} (hc : IsLimit c) : IsIso (toPow c) := by
  change IsIso (hc.conePointUniqueUpToIso (powFanIsLimit X n)).hom
  infer_instance

end Pow

instance preservesDiscrete_toSSet (J : Type) [Finite J] :
    PreservesLimitsOfShape (Discrete J) PtSSet.toSSet.{u} := by
  change PreservesLimitsOfShape (Discrete J) ((Functor.whiskeringRight _ _ _).obj PtSSet.forgetPt)
  have : PreservesLimitsOfShape (Discrete J) PtSSet.forgetPt.{u} :=
    preservesLimitsOfShape_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
      forget Pointed.{u} ≅ PtSSet.forgetPt)
  infer_instance

/-! ### The product Γ-space `Π = ∏ A_𝟏` and `σ : A_𝐧 → Π` -/

section Sigma

variable (A : GammaSpace.{u}) (n : ℕ)

/-- The product Γ-space `Π = ∏ᵢ A_𝟏`. -/
abbrev PiG : GammaSpace.{u} := ∏ᶜ fun _ : Fin n => shift A (FinPt.of 1)

/-- `σ = (A_{pᵢ})ᵢ : A_𝐧 → Π`. -/
def sig : shift A (FinPt.of n) ⟶ PiG A n := Pi.lift fun i => shiftMap A (FinPt.proj n i)

/-- The evaluated product fan of `Π(T)`, on underlying simplicial sets. -/
def piFanT (T : FinPt) : Fan (fun _ : Fin n => PtSSet.toSSet.obj ((shift A (FinPt.of 1)).obj.obj T)) :=
  Fan.mk (PtSSet.toSSet.obj ((PiG A n).obj.obj T))
    (fun i => PtSSet.toSSet.map ((Pi.π (fun _ : Fin n => shift A (FinPt.of 1)) i).hom.app T))

def piFanT_isLimit (T : FinPt) : IsLimit (piFanT A n T) :=
  (isLimitMapConeFanMkEquiv (BFReal.evalS T ⋙ PtSSet.toSSet) _ _)
    (isLimitOfPreserves (BFReal.evalS T ⋙ PtSSet.toSSet) (productIsProduct _))

lemma sig_comp_toPow (T : FinPt) :
    PtSSet.toSSet.map ((sig A n).hom.app T) ≫ toPow (piFanT A n T) = segR A n T := by
  ext K x
  funext i
  change ((((sig A n) ≫ Pi.π (fun _ : Fin n => shift A (FinPt.of 1)) i).hom.app T).app K).toFun x =
    _
  rw [sig, Pi.lift_comp_π]
  rfl

/-- **`σ` is an objectwise weak equivalence** for special `A`. -/
theorem sig_weak (hA : A.IsSpecial) (T : FinPt) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((sig A n).hom.app T)) := by
  have := isIso_toPow (piFanT_isLimit A n T)
  have h := segR_weak A hA n T
  rw [← sig_comp_toPow] at h
  exact SSetW.IsWeakEquivalence.of_comp_left
    (SSetW.isWeakEquivalence_of_isIso (toPow (piFanT A n T))) h

end Sigma

/-! ### `∇` of the product -/

section Tau

variable (A : GammaSpace.{u}) (n : ℕ)

/-- The product spectrum `∏ᵢ ∇ A_𝟏`. -/
abbrev PiSp : Spectrum.{u} := ∏ᶜ fun _ : Fin n => nablaFunctor.obj (shift A (FinPt.of 1))

/-- `τ = (∇ πᵢ)ᵢ : ∇ Π → ∏ᵢ ∇ A_𝟏`. -/
def tau : nablaFunctor.obj (PiG A n) ⟶ PiSp A n :=
  Pi.lift fun i => nablaFunctor.map (Pi.π (fun _ : Fin n => shift A (FinPt.of 1)) i)

/-- The level-`m` product fan of `∏ ∇ A_𝟏`, on underlying simplicial sets. -/
def spFan (m : ℕ) :
    Fan (fun _ : Fin n => PtSSet.toSSet.obj ((nablaFunctor.obj (shift A (FinPt.of 1))).E m)) :=
  Fan.mk (PtSSet.toSSet.obj ((PiSp A n).E m))
    (fun i => PtSSet.toSSet.map ((Pi.π (fun _ : Fin n => nablaFunctor.obj (shift A (FinPt.of 1)))
      i).f m))

def spFan_isLimit (m : ℕ) : IsLimit (spFan A n m) :=
  (isLimitMapConeFanMkEquiv (Spectrum.level m ⋙ PtSSet.toSSet) _ _)
    (isLimitOfPreserves (Spectrum.level m ⋙ PtSSet.toSSet) (productIsProduct _))

/-- The degreewise comparison `∇Π_m → (∇A_𝟏)_mⁿ`. -/
def psi (m : ℕ) : PtSSet.toSSet.obj ((nablaFunctor.obj (PiG A n)).E m) ⟶
    SSetPow (PtSSet.toSSet.obj ((nablaFunctor.obj (shift A (FinPt.of 1))).E m)) n where
  app K := (toPow (piFanT A n ((sphere m).obj K))).app K
  naturality K L θ := by
    ext y
    funext i
    exact ConcreteCategory.congr_hom
      ((PtSSet.toSSet.map ((nablaFunctor.map
        (Pi.π (fun _ : Fin n => shift A (FinPt.of 1)) i)).f m)).naturality θ) y

lemma isIso_psi (m : ℕ) : IsIso (psi A n m) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K => ?_
  have := isIso_toPow (piFanT_isLimit A n ((sphere m).obj K))
  change IsIso ((toPow (piFanT A n ((sphere m).obj K))).app K)
  infer_instance

lemma tau_comp_toPow (m : ℕ) :
    PtSSet.toSSet.map ((tau A n).f m) ≫ toPow (spFan A n m) = psi A n m := by
  ext K y
  funext i
  change ((((tau A n) ≫ Pi.π (fun _ : Fin n => nablaFunctor.obj (shift A (FinPt.of 1))) i).f m).app
    K).toFun y = _
  rw [tau, Pi.lift_comp_π]
  rfl

/-- **`τ` is a level weak equivalence** (a degreewise bijection). -/
theorem tau_levelWeak : Spectrum.IsLevelWeakEquivalence (tau A n) := fun m => by
  have := isIso_toPow (spFan_isLimit A n m)
  have := isIso_psi A n m
  have h : SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((tau A n).f m) ≫ toPow (spFan A n m)) := by
    rw [tau_comp_toPow]
    exact SSetW.isWeakEquivalence_of_isIso (psi A n m)
  exact SSetW.IsWeakEquivalence.of_comp_left
    (SSetW.isWeakEquivalence_of_isIso (toPow (spFan A n m))) h

end Tau

/-! ### The Segal maps of `G_A^s` -/

section Segal

variable (A : GammaSpace.{u}) (n : ℕ)

/-- The level-`0` product fan of `Q ∏ ∇ A_𝟏`, on underlying simplicial sets. -/
def qFan : Fan (fun _ : Fin n => PtSSet.toSSet.obj ((GAs A).obj.obj (FinPt.of 1))) :=
  Fan.mk (PtSSet.toSSet.obj ((Spectrum.qFunctor.obj (PiSp A n)).E 0))
    (fun i => PtSSet.toSSet.map ((Spectrum.qFunctor.map
      (Pi.π (fun _ : Fin n => nablaFunctor.obj (shift A (FinPt.of 1))) i)).f 0))

def qFan_isLimit : IsLimit (qFan A n) :=
  (isLimitMapConeFanMkEquiv (Spectrum.qFunctor ⋙ Spectrum.level 0 ⋙ PtSSet.toSSet) _ _)
    (isLimitOfPreserves (Spectrum.qFunctor ⋙ Spectrum.level 0 ⋙ PtSSet.toSSet)
      (productIsProduct _))

/-- **The Segal map of `G_A^s` at `𝐧` is `Q(∇σ ≫ τ)₀` followed by the product comparison.** -/
lemma segalMap_GAs_eq :
    (GAs A).segalMap n = PtSSet.toSSet.map ((Spectrum.qFunctor.map
      (nablaFunctor.map (sig A n) ≫ tau A n)).f 0) ≫ toPow (qFan A n) := by
  ext K x
  funext i
  change ((Spectrum.qMap (GammaSpace.nablaMap (shiftMap A (FinPt.proj n i))) 0).app K).toFun x =
    ((Spectrum.qFunctor.map (nablaFunctor.map (sig A n) ≫ tau A n) ≫ Spectrum.qFunctor.map
      (Pi.π (fun _ : Fin n => nablaFunctor.obj (shift A (FinPt.of 1))) i)).f 0 |>.app K).toFun x
  rw [← Functor.map_comp, Category.assoc, tau, Pi.lift_comp_π, ← Functor.map_comp, sig,
    Pi.lift_comp_π]
  rfl

/-- **`G_A^s` is special for every special `A`** (no grouplikeness hypothesis). -/
theorem GAs_isSpecial (hA : A.IsSpecial) : (GAs A).IsSpecial := fun n => by
  have hn : Spectrum.IsLevelWeakEquivalence (nablaFunctor.map (sig A n) ≫ tau A n) := fun m => by
    rw [Spectrum.comp_f, Functor.map_comp]
    exact (nabla_isLevelWeakEquivalence (sig A n) (sig_weak A n hA) m).comp (tau_levelWeak A n m)
  have hq := TwoSidedGrothendieckInvariance.isLevelWeak_qMap_of_isLevelWeak hn 0
  have := isIso_toPow (qFan_isLimit A n)
  rw [segalMap_GAs_eq]
  exact hq.comp (SSetW.isWeakEquivalence_of_isIso (toPow (qFan A n)))

end Segal

end StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
