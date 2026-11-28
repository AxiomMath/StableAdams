module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.LevelHomeomorphStructureMap
import all Mathlib.AlgebraicTopology.Reedy.Basic
import all Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import all Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import all Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all Mathlib.Topology.Defs.Filter
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import all TauCeti.AlgebraicTopology.Singular.Subdivision.AffineChain
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import StableAdams.AlgebraicTopology.GammaSpace.Delooping.TwoShiftIdentity

@[expose] public section

/-!
# The realized structure maps of `U F₀K` in native coordinates

For a pointed simplicial set `K` and `E = U (F₀ K)` (the retained sequential spectrum underlying the free
symmetric spectrum), with the native level homeomorphisms
`nu n : |(U F₀K)_n| ≃ₜ nativeLevel n K = (F₀^{top} |K|)_n` (`RealizedFreeSpectrumHomeomorph.nativeHomeo`
after the componentwise identity `spIso`) and the realized circle coordinate
`circR : I → C_t^{∧1}` (the realized `ptCircleToSph1 ∘ quot`):

* **`realStruct_native`**: the retained realized structure map `E.realStruct n (e, u)`
  (`Spectrum.realStruct`, which defines the retained stable groups) is, in native coordinates, the native
  sequential structure `nativeSeqStructure n (circR u ∧ nu n e)`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RealFreeStruct

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumHomeomorph
open StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumSphereAction StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounitSequential
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.PointedSingularMapping

variable (K : PointedSSet.{0})

/-- `U F₀K`. -/
abbrev EK : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0} := forgetSeq.obj ((SymSp.freeSpectrum 0).obj K)

/-- The native level coordinates of `|(U F₀K)_n|`. -/
def nu (n : ℕ) (z : |PtSSet.toSSet.obj ((EK K).E n)|) : nativeLevel n K :=
  nativeHomeo n K (SSet.toTop.map (RealizedSphereConcatenation.spIso (level n K)).hom z)

/-- The realized circle coordinate of `u ∈ I`. -/
def circR (u : unitInterval) : TopSp.Sph.{0} 1 :=
  RealizedSmashPower.portSphereLevelHomeo 1 (SSet.toTop.map (RealizedSphereConcatenation.spIso (SymSp.Sph 1)).hom
    (SSet.toTop.map (PtSSet.toSSet.map ptCircleToSph1)
      (SSet.toTop.map CircleQuotient.quot (Spectrum.intervalHomeo u))))

lemma structSimplicial_app_eq (n m : ℕ) (x : (PtSSet.toSSet.obj ((EK K).E n)) _⦋m⦌)
    (d : (Δ[1] : SSet.{0}) _⦋m⦌) :
    ((EK K).structSimplicial n).app (op ⦋m⦌) (x, d) =
      (((EK K).σ n).app (op ⦋m⦌)).toFun (PointedSmash.mk (CircleQuotient.quot.app (op ⦋m⦌) d) x) := rfl

lemma sigma_app_eq (n m : ℕ) (x : (PtSSet.toSSet.obj ((EK K).E n)) _⦋m⦌)
    (q : (StableAdams.GammaSpaceHomotopyTheory.ptCircle.{0}.obj (op ⦋m⦌))) :
    (((EK K).σ n).app (op ⦋m⦌)).toFun (PointedSmash.mk q x) =
      (seqStructure ((SymSp.freeSpectrum 0).obj K) n).right.app (op ⦋m⦌)
        (PointedSSet.smashMk ((ptCircleToSph1.app _).toFun q) x) := (rfl)

omit K in
lemma spIso_hom_app (X : PointedSSet.{0}) (d : SimplexCategoryᵒᵖ)
    (v : (PtSSet.toSSet.obj (PointedSSet.toSimplicialPointed.obj X)).obj d) :
    (RealizedSphereConcatenation.spIso X).hom.app d v = v := rfl

omit K in
lemma toSSet_map_app {X Y : PtSSet.{0}} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) (v : (PtSSet.toSSet.obj X).obj d) :
    (PtSSet.toSSet.map f).app d v = (f.app d).toFun v := rfl

/-- **The retained realized structure map of `U F₀K` in native coordinates.** -/
theorem realStruct_native (n : ℕ) (e : |PtSSet.toSSet.obj ((EK K).E n)|) (u : unitInterval) :
    nu K (n + 1) ((EK K).realStruct n (e, u)) =
      nativeSeqStructure ((TopSp.freeSpectrum 0).obj (realObj K)) n
        (PtCGWH.sm (circR u) (nu K n e)) := by
  obtain ⟨m, p, w, hp⟩ := exists_simplex ((coordEquiv (PtSSet.toSSet.obj ((EK K).E n))
    (Δ[1] : SSet.{0})).symm (e, Spectrum.intervalHomeo.{0} u))
  have hc := congrArg (coordEquiv (PtSSet.toSSet.obj ((EK K).E n)) (Δ[1] : SSet.{0})) hp
  rw [Equiv.apply_symm_apply, coordEquiv_apply, coord_simplex] at hc
  have he : e = simplex p.1 w := congrArg Prod.fst hc.symm
  have hu : simplex p.2 w = Spectrum.intervalHomeo u := congrArg Prod.snd hc
  rw [he, StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap.realStruct_simplex _ n p.1 p.2 w u hu]
  unfold nu circR
  rw [← hu, simplex_naturality, simplex_naturality, simplex_naturality]
  erw [simplex_naturality (RealizedSphereConcatenation.spIso (level (n + 1) K)).hom,
    simplex_naturality (RealizedSphereConcatenation.spIso (level n K)).hom]
  have hs := nativeHomeo_seqStructure n K
    (simplex (PointedSSet.smashMk ((ptCircleToSph1.app _).toFun (CircleQuotient.quot.app _ p.2)) p.1) w)
  rw [simplex_naturality] at hs
  have ha := actionInputHomeo_simplex 1 n K
    (c := ((ptCircleToSph1.app (op ⦋m⦌)).toFun (CircleQuotient.quot.app (op ⦋m⦌) p.2) :
      (SymSp.Sph 1).right.obj (op ⦋m⦌)))
    (a := (p.1 : (level n K).right.obj (op ⦋m⦌))) w
  exact hs.trans (congrArg _ ha)

end StableAdams.ConnectiveComplexKTheory.SymStab.RealFreeStruct
