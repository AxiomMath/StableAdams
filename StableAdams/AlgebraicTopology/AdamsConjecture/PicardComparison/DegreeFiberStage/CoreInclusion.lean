module

public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.PointConcentratedLifting
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The original Picard degree fibre includes bijectively on higher homotopy

Kitchloo, proof of Theorem 5.12 (target coordinates of the stage maps). The inclusion
`originalPicardCoreDegreeFiberInclusion p d` of the degree fibre `originalPicardCoreDegreeFiber p d`
into the original core of the Picard presentation is bijective on positive homotopy groups, at
every vertex `a`.

* `degreeFiber_lift`: a simplex of the original core whose vertices all sit at the image of `a`
  factors through the degree fibre. The degree of a unary simplex is read off any of its vertices.
* `degreeFiber_mapπ_bijective`: hence the inclusion is bijective on `π_{n+1}` at `a`, by
  `StableAdams.PLocalStableAdamsConjecture.PiLift.mapπ_bijective`.
-/

open CategoryTheory Limits Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.DegreeFiberStable

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.KanCx

namespace PicardCoreInclusion

open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.PicardGammaSpace

variable (p : ℕ) [Fact p.Prime] (d : ℤ)

abbrev core := InvertibleFiberCore.invertibleCore (StableAdams.EvenPicardSpectrum.presentation p)
  (StableAdams.EvenPicardSpectrum.monoidalPresentation p)

abbrev incl := originalPicardCoreDegreeFiberInclusion p d

instance : Mono (incl p d) := by
  have : Mono (ambientPicardUnaryDegreeFiberInclusion p d) := by
    rw [NatTrans.mono_iff_mono_app]
    intro K
    rw [CategoryTheory.mono_iff_injective]
    exact Subtype.val_injective
  exact pullback.fst_of_mono

theorem degreeFiber_lift (a : (originalPicardCoreDegreeFiber p d) _⦋0⦌) (m : ℕ)
    (g : (Δ[m] : SSet.{1}) ⟶ core p) (hg : PiLift.AllAt g ((incl p d).app _ a)) :
    ∃ g', g' ≫ incl p d = g := by
  let s := SSet.yonedaEquiv (g ≫ originalPicardCoreToUnary p)
  have hdeg : ambientPicardUnaryDegree p (op ⦋m⦌) s = d := by
    let v : (Δ[0] : SSet.{1}) ⟶ Δ[m] := SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)
    have hv := hg v
    rw [← ambientPicardUnaryDegree_map p (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op s]
    rw [show s = SSet.yonedaEquiv (g ≫ originalPicardCoreToUnary p) from rfl,
      SSet.yonedaEquiv_naturality, ← Category.assoc, hv, SSet.const_comp, SSet.yonedaEquiv_const]
    have hc := congrArg (fun f => f.app (op ⦋0⦌) a)
      (pullback.condition (f := originalPicardCoreToUnary p) (g := ambientPicardUnaryDegreeFiberInclusion p d))
    simp only [NatTrans.comp_app, types_comp_apply] at hc
    rw [hc]
    exact ((pullback.snd _ _ : originalPicardCoreDegreeFiber p d ⟶ _).app _ a).property
  let h : (Δ[m] : SSet.{1}) ⟶ ambientPicardUnaryDegreeFiber p d := SSet.yonedaEquiv.symm ⟨s, hdeg⟩
  have comm : g ≫ originalPicardCoreToUnary p = h ≫ ambientPicardUnaryDegreeFiberInclusion p d := by
    apply SSet.yonedaEquiv.injective
    change (originalPicardCoreToUnary p).app _ (SSet.yonedaEquiv g) =
      (ambientPicardUnaryDegreeFiberInclusion p d).app _ (SSet.yonedaEquiv h)
    rw [show SSet.yonedaEquiv h = ⟨s, hdeg⟩ from Equiv.apply_symm_apply _ _]
    rfl
  exact ⟨pullback.lift g h comm, pullback.lift_fst _ _ _⟩

instance : SSet.KanComplex (originalPicardCoreDegreeFiber p d) := originalPicardCoreDegreeFiber_kan p d

instance : SSet.KanComplex (core p) :=
  InvertibleFiberCore.invertibleCore_kan (StableAdams.EvenPicardSpectrum.presentation p) (StableAdams.EvenPicardSpectrum.monoidalPresentation p)

theorem degreeFiber_mapπ_bijective (a : (originalPicardCoreDegreeFiber p d) _⦋0⦌) (n : ℕ) :
    Function.Bijective (mapπ (incl p d) rfl :
      KanCx.π (originalPicardCoreDegreeFiber p d) (n + 1) a → KanCx.π (core p) (n + 1) ((incl p d).app _ a)) :=
  PiLift.mapπ_bijective (incl p d) a (degreeFiber_lift p d a) n

end PicardCoreInclusion

end StableAdams.PLocalStableAdamsConjecture.DegreeFiberStable
