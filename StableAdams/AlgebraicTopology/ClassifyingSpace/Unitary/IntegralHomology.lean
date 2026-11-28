module

public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.SphereBundle
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.UnitSphereHomology
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.RationalCohomology
import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.TransitiveCoefficients
import StableAdams.Topology.Algebra.UnitaryGroup.PathConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finitely generated integral homology of `B_sing U(ι)`

Coefficients `ℤ` (`intCoeff`), the actual singular bar `BU ι = singBar (U(ι))`.

* `isSerreClass_fgm`: finitely generated `ℤ`-modules form a Serre class;
* `fgm_homology_of_finite`: a simplicial set with finite levels has finitely generated homology;
* the integral homology of the unit sphere `S(ℂ^ι)` (`isZero_uSphereZ`, `uSphereTopIsoZ`,
  `isIso_uSphere_zeroZ`), from the coefficient-generic Tau Ceti computation;
* `isIso_homologyMap_kMapZ`: integral Shapiro `B_sing U(κ) ≃ B(U(ι), S(ℂ^ι))`;
* `fgm_BU_step`, **`fgm_BU`**: every `H_p(B_sing U(ι); ℤ)` is finitely generated, by induction on
  `|ι|` along the sphere bundle `B(U(ι), S(ℂ^ι)) ⟶ B_sing U(ι)` (cell-trivialized Serre spectral
  sequence, base edge), starting from the trivial group.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification Metric AlgebraicTopology
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre TauCeti
  StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

/-- Integral coefficients. -/
abbrev intCoeff : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **Finitely generated `ℤ`-modules form a Serre class.** -/
theorem isSerreClass_fgm : IsSerreClass (fun M : ModuleCat.{0} ℤ => FGM M) where
  of_mono f hf h := @fgm_of_mono _ _ _ _ f hf h
  of_epi f hf h := @fgm_of_epi _ _ _ _ f hf h
  of_shortExact S hS h1 h3 := fg_X₂_of_exact S hS.exact h1 h3

theorem fgm_intCoeff : FGM intCoeff := (fg_iff_moduleFinite).2 inferInstance

/-- Homology with isomorphic integral coefficients. -/
def homologyCoeffIsoZ (Y : SSet.{0}) {M M' : ModuleCat.{0} ℤ} (e : M ≅ M') (p : ℕ) :
    Y.homology M p ≅ Y.homology M' p :=
  (HomologicalComplex.homologyFunctor _ _ p).mapIso
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso e).app Y)

theorem isZero_homology_of_isZero_coeffZ (Y : SSet.{0}) {M : ModuleCat.{0} ℤ} (hM : IsZero M)
    (p : ℕ) : IsZero (Y.homology M p) := by
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
  change IsZero (∐ fun _ : Y _⦋p⦌ => M)
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun b => hM.eq_of_src _ _

/-- **Finite levels give finitely generated homology.** -/
theorem fgm_homology_of_finite (K : SSet.{0}) (n : ℕ) [Finite (K _⦋n⦌)] :
    FGM (K.homology intCoeff n) := by
  refine fg_homology_of_fg ((K.chainComplex intCoeff).sc n) ?_
  change FGM (∐ fun _ : K _⦋n⦌ => intCoeff)
  refine fgm_of_iso ((biproduct.isoCoproduct _).symm ≪≫ ModuleCat.biproductIsoPi _).symm ?_
  exact (fg_iff_moduleFinite).2 (by change Module.Finite ℤ (K _⦋n⦌ → ℤ); infer_instance)

/-! ### The integral homology of `S(ℂ^ι)` -/

section Sphere

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Integral homology along a homeomorphism. -/
def intHomologyHomeo {X Y : TopCat.{0}} (e : X ≃ₜ Y) (q : ℕ) :
    (TopCat.toSSet.obj X).homology intCoeff q ≅ (TopCat.toSSet.obj Y).homology intCoeff q :=
  (SSet.homologyFunctor intCoeff q).mapIso (TopCat.toSSet.mapIso (TopCat.isoOfHomeo e))

variable (n : ℕ) (hn : Fintype.card ι = n + 1)

include hn in
/-- **Vanishing** of `H_q(S(ℂ^ι); ℤ)` outside degrees `0` and `2n + 1`. -/
theorem isZero_uSphereZ (q : ℕ) (h0 : q ≠ 0) (hq : q ≠ 2 * n + 1) :
    IsZero ((fibreSSet (USphere ι)).homology intCoeff q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne (E := EuclideanSpace ℂ ι) intCoeff
    (finrank_ESph n hn) hq).of_iso ((intHomologyHomeo uSphereHomeo (k + 1)).trans
      ((reducedSingularHomologySuccIso intCoeff k).app _).symm)

/-- **The top integral homology** `H_{2n+1}(S(ℂ^ι); ℤ) ≅ ℤ`. -/
def uSphereTopIsoZ : (fibreSSet (USphere ι)).homology intCoeff (2 * n + 1) ≅ intCoeff :=
  intHomologyHomeo uSphereHomeo (2 * n + 1) ≪≫
    ((reducedSingularHomologySuccIso intCoeff (2 * n)).app _).symm ≪≫
      reducedSingularHomologySphereIso intCoeff (realBasis n hn)

include hn in
/-- `H_0` of the sphere, integrally: the map to a point is an isomorphism. -/
theorem isIso_uSphere_zeroZ :
    IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet (USphere ι)))
      intCoeff 0) := by
  have := pathConnected_uSphere n hn
  have hε : IsIso ((fibreSSet (USphere ι)).homology₀ε intCoeff) :=
    inferInstanceAs (IsIso ((TopCat.of (USphere ι)).singularHomology₀ε intCoeff))
  have h := SSet.homologyMap_homology₀ε intCoeff
    (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet (USphere ι)))
  have : IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet (USphere ι)))
      intCoeff 0 ≫ (Δ[0] : SSet.{0}).homology₀ε intCoeff) := by
    rw [h]; exact hε
  exact IsIso.of_isIso_comp_right _ ((Δ[0] : SSet.{0}).homology₀ε intCoeff)

end Sphere

/-! ### The induction -/

section Induction

variable {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)

/-- **Integral Shapiro for the unit sphere.** -/
theorem isIso_homologyMap_kMapZ (p : ℕ) : IsIso (SSet.homologyMap (kMap i₀) intCoeff p) := by
  have hq := quasiIso_stabIncl_coeff intCoeff sphereAction continuous_sphereAct (basePt i₀)
    (sphereStab i₀) (sphereAction_stab i₀) (fun q τ => sphere_lift i₀ q τ)
  have h1 : IsIso (SSet.homologyMap (stabIncl' i₀) intCoeff p) := by
    have : QuasiIsoAt (SSet.chainComplexMap (stabIncl' i₀) intCoeff) p := (quasiIso_iff _).1 hq p
    exact (quasiIsoAt_iff_isIso_homologyMap _ p).mp this
  exact isIso_homologyMap_comp_coeff intCoeff _ _ p (isIso_homologyMap_iso_coeff intCoeff _ p) h1

variable (c : ℕ) (hc : Fintype.card ι = c + 1)

include hc in
/-- **The induction step**: finite generation passes from `B_sing U(κ)` to `B_sing U(ι)`. -/
theorem fgm_BU_step (hκ : ∀ p, FGM ((BU (Kap i₀)).homology intCoeff p)) :
    ∀ p, FGM ((BU ι).homology intCoeff p) := by
  have := isIso_uSphere_zeroZ c hc
  let α := sphereAction (ι := ι)
  have hact := continuous_sphereAct (ι := ι)
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    have hE : FGM (α.actionCat.singNerve.homology intCoeff p) := by
      have := isIso_homologyMap_kMapZ i₀ p
      exact fgm_of_iso (asIso (SSet.homologyMap (kMap i₀) intCoeff p)) (hκ p)
    have h := serre_baseEdge intCoeff (fil (bundleProj α)) (fil_mono _) (fil_zero _) (fil_hfil _)
      isSerreClass_fgm p hE fun r hr hrp => by
        by_cases hb : r - 1 = 2 * c + 1
        · refine fgm_of_iso (((barCellTriv α hact).e2IsoHomology intCoeff (r - 1) (p - r)) ≪≫
            homologyCoeffIsoZ _ (hb ▸ uSphereTopIsoZ c hc) (p - r)).symm (ih (p - r) (by omega))
        · exact fgm_of_isZero ((isZero_homology_of_isZero_coeffZ _
            (isZero_uSphereZ c hc (r - 1) (by omega) hb) (p - r)).of_iso
              ((barCellTriv α hact).e2IsoHomology intCoeff (r - 1) (p - r)))
    exact fgm_of_iso ((barCellTriv α hact).row0Iso intCoeff p) h

end Induction

instance subsingleton_singBar_of_subsingleton {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SequentialSpace G] [T2Space G] [Subsingleton G] (m : ℕ) :
    Subsingleton (singBar G _⦋m⦌) :=
  ⟨fun _ _ => bar_ext fun _ => Subsingleton.elim _ _⟩

/-- **`H_p(B_sing U(ι); ℤ)` is finitely generated** for every finite `ι` and every `p`. -/
theorem fgm_BU : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    ∀ p, FGM ((BU ι).homology intCoeff p) := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ h p
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h
    have : Subsingleton (UG ι) := ⟨fun a b => Subtype.ext (Matrix.ext fun i => isEmptyElim i)⟩
    exact fgm_homology_of_finite _ p
  | succ c ih =>
    intro ι _ _ h p
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    exact fgm_BU_step i₀ c h (ih (Kap i₀) (card_kap i₀ c h)) p

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
