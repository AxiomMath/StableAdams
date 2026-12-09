module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelFormula
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all Mathlib.CategoryTheory.Limits.HasLimits
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic

@[expose] public section

/-!
# The forgetful functor `U` to the retained strict sequential spectra

`U : SymmetricSpectrum ⥤ StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}` forgets the symmetric actions.  Level `n` is the
level `E_n` transported to `StableAdams.GammaSpaceHomotopyTheory.PtSSet` by `PointedSSet.toSimplicialPointed`; the
structure map `C ∧ E_n → E_{n+1}` is the action of the first sphere coordinate,
`C ≅ C^{∧1}` (`toSmashPowOne`), the Day restriction `η` at `(1, n)` followed by the sphere
action, and the ordered identification `Fin (1 + n) = Fin (n + 1)` (`finCongr`).  The retained
circle is identified with the circle of `PointedSSet` by the explicit isomorphism `ptCircleIso`.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor

local notation "𝔪" => FiniteBijection.mk

/-- The sphere action restricted along the Day unit at `(p, q)`. -/
noncomputable def actionAt (E : SymmetricSpectrum) (p q : ℕ) :
    Sph p ⊗ E.X.functor.obj (𝔪 q) ⟶ E.X.functor.obj (𝔪 (p + q)) :=
  (DayFunctor.η SymmetricSequence.sphere E.X).app (𝔪 p, 𝔪 q) ≫
    (ModObj.smul (M := SymmetricSequence.sphere) (X := E.X)).natTrans.app (𝔪 p ⊗ 𝔪 q)

lemma actionAt_natural {E E' : SymmetricSpectrum} (f : E ⟶ E') (p q : ℕ) :
    actionAt E p q ≫ f.hom.natTrans.app (𝔪 (p + q)) =
      Sph p ◁ f.hom.natTrans.app (𝔪 q) ≫ actionAt E' p q := by
  have h := congrArg (fun φ => φ.natTrans.app (𝔪 p ⊗ 𝔪 q)) f.isModHom.smul_hom
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at h
  rw [actionAt, actionAt, Category.assoc]
  erw [h]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact DayFunctor.η_app_comp_whiskerLeft_natTrans_app SymmetricSequence.sphere f.hom (𝔪 p) (𝔪 q)

/-- The ordered identification `mk (1 + n) ⟶ mk (n + 1)`. -/
def ordCast (n : ℕ) : 𝔪 (1 + n) ⟶ 𝔪 (n + 1) :=
  (FiniteBijection.isoMk (finCongr (Nat.add_comm 1 n))).hom

/-- The structure map `C^{∧1} ∧ E_n → E_{n+1}`. -/
noncomputable def seqStructure (E : SymmetricSpectrum) (n : ℕ) :
    Sph 1 ⊗ E.X.functor.obj (𝔪 n) ⟶ E.X.functor.obj (𝔪 (n + 1)) :=
  actionAt E 1 n ≫ E.X.functor.map (ordCast n)

lemma seqStructure_natural {E E' : SymmetricSpectrum} (f : E ⟶ E') (n : ℕ) :
    seqStructure E n ≫ f.hom.natTrans.app (𝔪 (n + 1)) =
      Sph 1 ◁ f.hom.natTrans.app (𝔪 n) ≫ seqStructure E' n := by
  rw [seqStructure, seqStructure, Category.assoc, f.hom.natTrans.naturality,
    ← Category.assoc, actionAt_natural, Category.assoc]

/-- The comparison of the retained circle with `C^{∧1}` in `PointedSSet`. -/
noncomputable def ptCircleToSph1 :
    StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0} ⟶ PointedSSet.toSimplicialPointed.obj (Sph 1) :=
  ptCircleToPort ≫ PointedSSet.toSimplicialPointed.map (toSmashPowOne PointedSSet.circle)

/-- The retained structure map `C ∧ (U E)_n → (U E)_{n+1}`. -/
noncomputable def forgetσ (E : SymmetricSpectrum) (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.smash StableAdams.GammaSpaceHomotopyTheory.ptCircle
        (PointedSSet.toSimplicialPointed.obj (E.X.functor.obj (𝔪 n))) ⟶
      PointedSSet.toSimplicialPointed.obj (E.X.functor.obj (𝔪 (n + 1))) :=
  StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashMap ptCircleToSph1 (𝟙 _) ≫ smashCmp (Sph 1) (E.X.functor.obj (𝔪 n)) ≫
    PointedSSet.toSimplicialPointed.map (seqStructure E n)

/-- `U E`: the underlying strict sequential spectrum. -/
noncomputable def forgetObj (E : SymmetricSpectrum) : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0} where
  E n := PointedSSet.toSimplicialPointed.obj (E.X.functor.obj (𝔪 n))
  σ n := forgetσ E n

lemma forgetσ_natural {E E' : SymmetricSpectrum} (f : E ⟶ E') (n : ℕ) :
    forgetσ E n ≫ PointedSSet.toSimplicialPointed.map (f.hom.natTrans.app (𝔪 (n + 1))) =
      StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashMap (𝟙 _)
        (PointedSSet.toSimplicialPointed.map (f.hom.natTrans.app (𝔪 n))) ≫ forgetσ E' n := by
  refine NatTrans.ext (funext fun d => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext fun c e => ?_)
  have h := congrArg (fun φ => φ.right.app d (PointedSSet.smashMk
    ((ptCircleToSph1.app d).toFun c) e)) (seqStructure_natural f n)
  exact h.trans (congrArg ((seqStructure E' n).right.app d)
    (PointedSSet.whiskerLeft_app_smashMk (f.hom.natTrans.app (𝔪 n)) _ e))

/-- The forgetful functor `U : SymmetricSpectrum ⥤ StableAdams.GammaSpaceHomotopyTheory.Spectrum`. -/
noncomputable def forgetSeq : SymmetricSpectrum ⥤ StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0} where
  obj := forgetObj
  map f := ⟨fun n => PointedSSet.toSimplicialPointed.map (f.hom.natTrans.app (𝔪 n)),
    fun n => forgetσ_natural f n⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end StableAdams.SectionedFibrationClassification.SymSp
