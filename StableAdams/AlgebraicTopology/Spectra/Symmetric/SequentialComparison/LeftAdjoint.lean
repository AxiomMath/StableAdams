module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.Forget
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The left adjoint `V` of the forgetful functor `U` to sequential spectra

`V X = coeq( ∐_n L_{n+1}(C ∧ X_n) ⇉ ∐_n L_n X_n )`,

one arrow induced by `σ_n`, the other the free shift map (adjoint to
`C ∧ X_n → C ∧ (L_n X_n)_n → (L_n X_n)_{n+1}`, the retained structure map of `U L_n X_n`).
`V ⊣ U` (`forgetSeqAdj`), with the hom bijection given levelwise by the free adjunctions.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

/-- `L_n : PtSSet ⥤ SymmetricSpectrum`, the free spectrum on the transported level. -/
noncomputable abbrev Lfree (n : ℕ) : PtSSet.{0} ⥤ SymmetricSpectrum :=
  PointedSSet.fromSimplicialPointed ⋙ freeSpectrum n

/-- `U(-)_n : SymmetricSpectrum ⥤ PtSSet` (objects written exactly as the levels of `U`). -/
noncomputable abbrev Rlev (n : ℕ) : SymmetricSpectrum ⥤ PtSSet.{0} where
  obj Z := PointedSSet.toSimplicialPointed.obj (Z.X.functor.obj (FiniteBijection.mk n))
  map φ := PointedSSet.toSimplicialPointed.map (φ.hom.natTrans.app (FiniteBijection.mk n))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `L_n ⊣ U(-)_n`. -/
noncomputable def adjN (n : ℕ) : Lfree n ⊣ Rlev n :=
  (PointedSSet.simplicialPointedEquivalence.symm.toAdjunction.comp (freeSpectrumAdj n)).ofNatIsoRight
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))

variable (X : Spectrum.{0})

/-- The free shift map `L_{n+1}(C ∧ X_n) ⟶ L_n X_n`. -/
noncomputable def shiftMap (n : ℕ) :
    (Lfree (n + 1)).obj (PtSSet.smash ptCircle (X.E n)) ⟶ (Lfree n).obj (X.E n) :=
  ((adjN (n + 1)).homEquiv _ _).symm
    (PtSSet.smashMap (𝟙 _) ((adjN n).unit.app (X.E n)) ≫ forgetσ ((Lfree n).obj (X.E n)) n)

/-- The source `∐_n L_{n+1}(C ∧ X_n)`. -/
noncomputable abbrev vSrc : SymmetricSpectrum :=
  ∐ fun n : ℕ => (Lfree (n + 1)).obj (PtSSet.smash ptCircle (X.E n))

/-- The target `∐_n L_n X_n`. -/
noncomputable abbrev vTgt : SymmetricSpectrum := ∐ fun n : ℕ => (Lfree n).obj (X.E n)

/-- The arrow induced by the structure maps. -/
noncomputable def vArrSigma : vSrc X ⟶ vTgt X :=
  Sigma.desc fun n => (Lfree (n + 1)).map (X.σ n) ≫
    Sigma.ι (fun n : ℕ => (Lfree n).obj (X.E n)) (n + 1)

/-- The free shift arrow. -/
noncomputable def vArrShift : vSrc X ⟶ vTgt X :=
  Sigma.desc fun n => shiftMap X n ≫ Sigma.ι (fun n : ℕ => (Lfree n).obj (X.E n)) n

/-- `V X = coeq(∐ L_{n+1}(C ∧ X_n) ⇉ ∐ L_n X_n)`. -/
noncomputable abbrev VObj : SymmetricSpectrum := coequalizer (vArrSigma X) (vArrShift X)

variable {X}

/-- The structure compatibility of the adjoint family, in terms of the free maps. -/
theorem comm_iff (Z : SymmetricSpectrum) (n : ℕ) (h₀ : (Lfree n).obj (X.E n) ⟶ Z)
    (h₁ : (Lfree (n + 1)).obj (X.E (n + 1)) ⟶ Z) :
    (X.σ n ≫ (adjN (n + 1)).homEquiv _ _ h₁ =
        PtSSet.smashMap (𝟙 _) ((adjN n).homEquiv _ _ h₀) ≫ forgetσ Z n) ↔
      ((Lfree (n + 1)).map (X.σ n) ≫ h₁ = shiftMap X n ≫ h₀) := by
  have e : PtSSet.smashMap (𝟙 _) ((adjN n).homEquiv _ _ h₀) ≫ forgetσ Z n =
      (adjN (n + 1)).homEquiv _ _ (shiftMap X n ≫ h₀) := by
    have key : forgetσ ((Lfree n).obj (X.E n)) n ≫ (Rlev (n + 1)).map h₀ =
        PtSSet.smashMap (𝟙 _) ((Rlev n).map h₀) ≫ forgetσ Z n := forgetσ_natural h₀ n
    rw [Adjunction.homEquiv_naturality_right, shiftMap, Equiv.apply_symm_apply,
      Adjunction.homEquiv_unit, Category.assoc, key, ← Category.assoc,
      StableAdams.GammaSpaceHomotopyTheory.Spectrum.smashMap_id_comp]
  rw [e, ← Adjunction.homEquiv_naturality_left]
  exact (Adjunction.homEquiv _ _ _).injective.eq_iff

lemma ι_vArrSigma (n : ℕ) :
    Sigma.ι (fun n : ℕ => (Lfree (n + 1)).obj (PtSSet.smash ptCircle (X.E n))) n ≫ vArrSigma X =
      (Lfree (n + 1)).map (X.σ n) ≫ Sigma.ι (fun n : ℕ => (Lfree n).obj (X.E n)) (n + 1) :=
  Sigma.ι_desc _ _

lemma ι_vArrShift (n : ℕ) :
    Sigma.ι (fun n : ℕ => (Lfree (n + 1)).obj (PtSSet.smash ptCircle (X.E n))) n ≫ vArrShift X =
      shiftMap X n ≫ Sigma.ι (fun n : ℕ => (Lfree n).obj (X.E n)) n :=
  Sigma.ι_desc _ _

variable (X)

/-- The component of a map out of `V X` on the `n`-th free summand. -/
noncomputable abbrev vComp {Z : SymmetricSpectrum} (φ : VObj X ⟶ Z) (n : ℕ) :
    (Lfree n).obj (X.E n) ⟶ Z :=
  Sigma.ι (fun n : ℕ => (Lfree n).obj (X.E n)) n ≫ coequalizer.π _ _ ≫ φ

lemma vComp_comm {Z : SymmetricSpectrum} (φ : VObj X ⟶ Z) (n : ℕ) :
    (Lfree (n + 1)).map (X.σ n) ≫ vComp X φ (n + 1) = shiftMap X n ≫ vComp X φ n := by
  simp only [vComp]
  rw [← Category.assoc ((Lfree (n + 1)).map (X.σ n)), ← ι_vArrSigma,
    ← Category.assoc (shiftMap X n), ← ι_vArrShift, Category.assoc, Category.assoc,
    coequalizer.condition_assoc]

/-- Maps out of `V X` give maps of sequential spectra into `U Z`. -/
noncomputable def vTo {Z : SymmetricSpectrum} (φ : VObj X ⟶ Z) : X ⟶ forgetSeq.obj Z where
  f n := (adjN n).homEquiv _ _ (vComp X φ n)
  comm n := (comm_iff Z n _ _).2 (vComp_comm X φ n)

lemma vTo_f {Z : SymmetricSpectrum} (φ : VObj X ⟶ Z) (n : ℕ) :
    (vTo X φ).f n = (adjN n).homEquiv _ _ (vComp X φ n) := rfl

/-- The descended map out of `V X`. -/
noncomputable def vFrom {Z : SymmetricSpectrum} (f : X ⟶ forgetSeq.obj Z) : VObj X ⟶ Z :=
  let g : ∀ n, X.E n ⟶ (Rlev n).obj Z := f.f
  coequalizer.desc
    (Sigma.desc fun n => ((adjN n).homEquiv _ _).symm (g n)) (by
      refine Sigma.hom_ext _ _ fun n => ?_
      rw [← Category.assoc, ι_vArrSigma, ← Category.assoc, ι_vArrShift, Category.assoc,
        Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
      refine (comm_iff Z n _ _).1 ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact f.comm n)

lemma vComp_vFrom {Z : SymmetricSpectrum} (f : X ⟶ forgetSeq.obj Z) (n : ℕ) :
    vComp X (vFrom X f) n = ((adjN n).homEquiv _ _).symm (f.f n) := by
  simp only [vComp, vFrom, coequalizer.π_desc, Sigma.ι_desc]

/-- `Hom(V X, Z) ≃ Hom(X, U Z)`. -/
noncomputable def vHomEquiv (Z : SymmetricSpectrum) : (VObj X ⟶ Z) ≃ (X ⟶ forgetSeq.obj Z) where
  toFun := vTo X
  invFun := vFrom X
  left_inv φ := by
    refine coequalizer.hom_ext (Sigma.hom_ext _ _ fun n => ?_)
    have h := vComp_vFrom X (vTo X φ) n
    rw [vTo_f, Equiv.symm_apply_apply] at h
    simpa only [vComp, Category.assoc] using h
  right_inv f := by
    ext n : 1
    rw [vTo_f, vComp_vFrom]
    exact Equiv.apply_symm_apply _ _

lemma vHomEquiv_naturality {Z Z' : SymmetricSpectrum} (φ : VObj X ⟶ Z) (ψ : Z ⟶ Z') :
    vHomEquiv X Z' (φ ≫ ψ) = vHomEquiv X Z φ ≫ forgetSeq.map ψ := by
  ext n : 1
  have e : vComp X (φ ≫ ψ) n = vComp X φ n ≫ ψ := by simp only [vComp, Category.assoc]
  exact (congrArg ((adjN n).homEquiv _ _) e).trans ((adjN n).homEquiv_naturality_right _ _)

/-- The left adjoint `V : StableAdams.GammaSpaceHomotopyTheory.Spectrum ⥤ SymmetricSpectrum`. -/
noncomputable def forgetSeqLeft : Spectrum.{0} ⥤ SymmetricSpectrum :=
  Adjunction.leftAdjointOfEquiv (G := forgetSeq) (F_obj := VObj) vHomEquiv
    fun X _ _ ψ φ => vHomEquiv_naturality X φ ψ

/-- `V ⊣ U`. -/
noncomputable def forgetSeqAdj : forgetSeqLeft ⊣ forgetSeq :=
  Adjunction.adjunctionOfEquivLeft _ _

lemma forgetSeqLeft_obj : forgetSeqLeft.obj X = VObj X := rfl

end StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

/-- `U(-)_n` is the level `n` of `U`. -/
noncomputable def forgetLevelIso (n : ℕ) : forgetSeq ⋙ Spectrum.level n ≅ Rlev n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- For any free sequential spectrum functor `F_n^{seq} ⊣ (-)_n`, `V F_n^{seq} ≅ L_n`
(i.e. `V F_n^{seq} K ≅ F_n K` for the transported `K`), by uniqueness of left adjoints. -/
noncomputable def vFreeIso (n : ℕ) {Fseq : PtSSet.{0} ⥤ Spectrum.{0}}
    (adj : Fseq ⊣ Spectrum.level n) : Fseq ⋙ forgetSeqLeft ≅ Lfree n :=
  Adjunction.leftAdjointUniq ((adj.comp forgetSeqAdj).ofNatIsoRight (forgetLevelIso n)) (adjN n)

end StableAdams.SectionedFibrationClassification.SymSp
