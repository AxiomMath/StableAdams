module

public import StableAdams.Topology.Homotopy.HomotopyGroup.SpherePermutationSign
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.RealizedStructureMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.WellPointed
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.RealizedStructureMapReflection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reflection symmetry of the retained structure maps of `U F₀K` in smash coordinates

`tau n : |(U F₀K)_n| → C_t^{∧n} ∧ |K|` is `RealizedFreeZeroLevel.homeo` (after the componentwise
identity `spIso`); the native coordinates factor as `nu = genHomeo ∘ coordinateHomeo ∘ tau`.

* `coord_leftMap`: `coordinateHomeo` intertwines `leftMap f` (`f ∧ 1` on `TopSmash`) with `f ∧ 1` on the
  native smash;
* **`realStruct_symm_top`**: reversing the retained loop coordinate of the realized structure map of
  `U F₀K` is `leftMap (reflC 0)` in smash coordinates — the hypothesis form of `leftMap_reindex_eq_zpow`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TauCoord

open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp StableAdams.SectionedFibrationClassification.PointedSingularMapping
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevelEquivalence
open StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumHomeomorph
open StableAdams.ConnectiveComplexKTheory.SymStab.RealFreeStruct StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot
open StableAdams.ConnectiveComplexKTheory.SymStab.SmashRot StableAdams.ConnectiveComplexKTheory.SymStab.ReflSwap
open StableAdams.ConnectiveComplexKTheory.SymStab.RealStructSymm StableAdams.ConnectiveComplexKTheory.SymStab.ReflPerm
open scoped Topology.Homotopy

variable (K : PointedSSet.{0})

/-- The smash coordinates of `|(U F₀K)_n|`. -/
def tau (n : ℕ) (z : |PtSSet.toSSet.obj ((EK K).E n)|) : TopSmash (TopSp.Sph.{0} n).pt (base K) :=
  homeo n K (SSet.toTop.map (RealizedSphereConcatenation.spIso (level n K)).hom z)

lemma nu_eq (n : ℕ) (z : |PtSSet.toSSet.obj ((EK K).E n)|) :
    nu K n z = genHomeo n (realObj K) (coordinateHomeo n K (tau K n z)) := rfl

/-- `coordinateHomeo` intertwines the left maps. -/
lemma coord_leftMap (n : ℕ) (f : powObj Cir (Fin n) ⟶ powObj Cir (Fin n))
    (w : TopSmash (TopSp.Sph.{0} n).pt (base K)) :
    coordinateHomeo n K (leftMap (base K) (PtCGWH.Hom.toFun f) (PtCGWH.Hom.map_pt f) w) =
      tensorHom' f (𝟙 (realObj K)) (coordinateHomeo n K w) := by
  induction w using Quot.ind with
  | mk p => rfl

/-- **Reversing the retained loop coordinate is `leftMap (reflC 0)` in smash coordinates.** -/
theorem realStruct_symm_top (n : ℕ) (e : |PtSSet.toSSet.obj ((EK K).E n)|) (u : unitInterval) :
    tau K (n + 1) ((EK K).realStruct n (e, unitInterval.symm u)) =
      leftMap (base K) (reflC (0 : Fin (n + 1))) (reflC_pt (0 : Fin (n + 1)))
        (tau K (n + 1) ((EK K).realStruct n (e, u))) := by
  apply ((coordinateHomeo (n + 1) K).trans (genHomeo (n + 1) (realObj K))).injective
  change nu K (n + 1) _ = genHomeo (n + 1) (realObj K) (coordinateHomeo (n + 1) K
    (leftMap (base K) (PtCGWH.Hom.toFun (reflHom n)) (PtCGWH.Hom.map_pt (reflHom n)) _))
  rw [realStruct_symm, coord_leftMap, nu_eq]
  unfold R0
  rw [Homeomorph.symm_apply_apply]

/-! ### Sign of realized permutations on the retained suspension classes -/

/-- `tau` as a continuous map. -/
def tauC (n : ℕ) : C(|PtSSet.toSSet.obj ((EK K).E n)|, TopSmash (TopSp.Sph.{0} n).pt (base K)) :=
  ⟨tau K n, (homeo n K).continuous.comp (SSet.toTop.map (RealizedSphereConcatenation.spIso (level n K)).hom).hom.continuous⟩

lemma tau_rb (n : ℕ) : tau K n ((EK K).rb n) = smashBase (TopSp.Sph.{0} n).pt (base K) := by
  have h : SSet.toTop.map (RealizedSphereConcatenation.spIso (level n K)).hom ((EK K).rb n) = base (level n K) := by
    rw [Spectrum.rb, StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.realBase_eq_simplex _ default]
    erw [StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.simplex_naturality]
    rfl
  unfold tau
  rw [h, homeo_base]
  rfl

lemma tauLoop_apply' (n : ℕ) {N : Type*} (p : Ω^ N (|PtSSet.toSSet.obj ((EK K).E n)|) ((EK K).rb n))
    (t : N → unitInterval) :
    basedLoopMap (tauC K n) (tau_rb K n) p t = tau K n (p t) := rfl

/-- A retained loop in smash coordinates. -/
def tauLoop (n : ℕ) {N : Type*} (p : Ω^ N (|PtSSet.toSSet.obj ((EK K).E n)|) ((EK K).rb n)) :
    Ω^ N (TopSmash (TopSp.Sph.{0} n).pt (base K)) (smashBase _ (base K)) :=
  basedLoopMap (tauC K n) (tau_rb K n) p

/-- **The image of a retained suspension is reflection-symmetric in smash coordinates.** -/
lemma tauLoop_suspLoop_symm (n r : ℕ)
    (p : Ω^ (Fin r) (|PtSSet.toSSet.obj ((EK K).E n)|) ((EK K).rb n)) (t : Fin (r + 1) → unitInterval) :
    leftMap (base K) (reflC (0 : Fin (n + 1))) (reflC_pt (0 : Fin (n + 1)))
        (tauLoop K (n + 1) ((EK K).suspLoop n r p) t) =
      tauLoop K (n + 1) ((EK K).suspLoop n r p)
        (fun m => if m = Fin.last r then unitInterval.symm (t (Fin.last r)) else t m) := by
  unfold tauLoop
  rw [tauLoop_apply', tauLoop_apply', Spectrum.suspLoop_apply, Spectrum.suspLoop_apply]
  have hi : Fin.init (fun m : Fin (r + 1) => if m = Fin.last r then unitInterval.symm (t (Fin.last r))
      else t m) = Fin.init t := by
    funext j
    simp only [Fin.init]
    rw [ite_eq_right (Fin.castSucc_lt_last j).ne]
  rw [hi, ite_eq_left rfl, realStruct_symm_top]

/-- **Realized coordinate permutations act on retained suspension classes by the sign.** -/
theorem suspLoop_perm_sign (n r : ℕ) (e : Equiv.Perm (Fin (n + 1)))
    (p : Ω^ (Fin r) (|PtSSet.toSSet.obj ((EK K).E n)|) ((EK K).rb n)) :
    CubeSwap.cls (basedLoopMap (leftMap (base K) (reindexC e) (reindexC_pt e)) (leftMap_base (base K) _ _)
        (tauLoop K (n + 1) ((EK K).suspLoop n r p))) =
      CubeSwap.cls (tauLoop K (n + 1) ((EK K).suspLoop n r p)) ^ ((Equiv.Perm.sign e : ℤˣ) : ℤ) :=
  leftMap_reindex_eq_zpow (base K) (0 : Fin (n + 1)) (Fin.last r) e _
    (tauLoop_suspLoop_symm K n r p)

end StableAdams.ConnectiveComplexKTheory.SymStab.TauCoord
