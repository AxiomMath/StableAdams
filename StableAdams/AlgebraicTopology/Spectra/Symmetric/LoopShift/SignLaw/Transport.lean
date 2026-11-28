module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.SymmetricGroupAction
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transport of the sign law along maps of symmetric spectra out of `F₀K`

For a symmetric spectrum `Z`, `actZ Z n σ` is the realization of the action of `σ ∈ Σ_n` on the level
`(U Z)_n = Z_n`.

* `actZ_natural`: realized actions commute with the realized levels of every map `f : Z ⟶ Z'`;
* **`suspLoop_image_sign`**: for every map `f : F₀K ⟶ Z` and every loop `q = |f_n| ∘ p` in the image,
  `σ_* [suspLoop q] = [suspLoop q] ^ sign σ` in `π_{r+1}(|(U Z)_{n+1}|)` (`suspLoop_actR_sign`);
* **`suspLoop_sign_of_surjective`**: if `|f_n|` is surjective on `π_r`, then `σ_* [suspLoop q] =
  [suspLoop q] ^ sign σ` for every `q ∈ Ω^r |(U Z)_n|`: the sign law for every level-weak replacement of
  `F₀K`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SignTransport

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ConnectiveComplexKTheory.SymStab.RealFreeStruct StableAdams.ConnectiveComplexKTheory.SymStab.PermTau
open scoped Topology.Homotopy

/-- The realized action of `σ ∈ Σ_n` on `|(U Z)_n|`. -/
def actZ (Z : SymmetricSpectrum) (n : ℕ) (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk n) :
    C(|PtSSet.toSSet.obj ((forgetSeq.obj Z).E n)|, |PtSSet.toSSet.obj ((forgetSeq.obj Z).E n)|) :=
  (SSet.toTop.map (PtSSet.toSSet.map (PointedSSet.toSimplicialPointed.map (Z.X.functor.map σ)))).hom

lemma actZ_rb (Z : SymmetricSpectrum) (n : ℕ) (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk n) :
    actZ Z n σ ((forgetSeq.obj Z).rb n) = (forgetSeq.obj Z).rb n :=
  Spectrum.realBase_naturality _

lemma actZ_EK (K : PointedSSet.{0}) (n : ℕ) (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk n) :
    actZ ((SymSp.freeSpectrum 0).obj K) n σ = actR K n σ := rfl

/-- Realized actions commute with realized maps of symmetric spectra. -/
lemma actZ_natural {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') (n : ℕ)
    (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk n) (x : |PtSSet.toSSet.obj ((forgetSeq.obj Z).E n)|) :
    (Spectrum.realMap (forgetSeq.map f) n).f (actZ Z n σ x) =
      actZ Z' n σ ((Spectrum.realMap (forgetSeq.map f) n).f x) := by
  change (SSet.toTop.map (PtSSet.toSSet.map (PointedSSet.toSimplicialPointed.map (Z.X.functor.map σ))) ≫
      SSet.toTop.map (PtSSet.toSSet.map (PointedSSet.toSimplicialPointed.map
        (f.hom.natTrans.app (FiniteBijection.mk n))))) x =
    (SSet.toTop.map (PtSSet.toSSet.map (PointedSSet.toSimplicialPointed.map
        (f.hom.natTrans.app (FiniteBijection.mk n)))) ≫
      SSet.toTop.map (PtSSet.toSSet.map (PointedSSet.toSimplicialPointed.map (Z'.X.functor.map σ)))) x
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    f.hom.natTrans.naturality σ, Functor.map_comp, Functor.map_comp]


lemma cls_basedLoopMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {N : Type} [DecidableEq N]
    [Nonempty N] (g : C(X, Y)) {x : X} {y : Y} (hg : g x = y) (p : Ω^ N X x) :
    CubeSwap.cls (basedLoopMap g hg p) = basedHomotopyGroupHom g hg (CubeSwap.cls p) := rfl

variable (K : PointedSSet.{0})

/-- **The sign law on retained suspensions of images of `F₀K`.** -/
theorem suspLoop_image_sign {Z : SymmetricSpectrum} (f : (SymSp.freeSpectrum 0).obj K ⟶ Z) (n r : ℕ)
    (σ : FiniteBijection.mk (n + 1) ⟶ FiniteBijection.mk (n + 1))
    (p : Ω^ (Fin r) (|PtSSet.toSSet.obj ((EK K).E n)|) ((EK K).rb n)) :
    CubeSwap.cls (basedLoopMap (actZ Z (n + 1) σ) (actZ_rb Z (n + 1) σ)
        ((forgetSeq.obj Z).suspLoop n r (basedLoopMap (Spectrum.realMap (forgetSeq.map f) n).f
          (Spectrum.realMap (forgetSeq.map f) n).map_pt p))) =
      CubeSwap.cls ((forgetSeq.obj Z).suspLoop n r (basedLoopMap (Spectrum.realMap (forgetSeq.map f) n).f
          (Spectrum.realMap (forgetSeq.map f) n).map_pt p)) ^ ((Equiv.Perm.sign σ.toEquiv : ℤˣ) : ℤ) := by
  rw [Spectrum.suspLoop_naturality]
  have h : basedLoopMap (actZ Z (n + 1) σ) (actZ_rb Z (n + 1) σ)
      (basedLoopMap (Spectrum.realMap (forgetSeq.map f) (n + 1)).f
        (Spectrum.realMap (forgetSeq.map f) (n + 1)).map_pt ((EK K).suspLoop n r p)) =
      basedLoopMap (Spectrum.realMap (forgetSeq.map f) (n + 1)).f
        (Spectrum.realMap (forgetSeq.map f) (n + 1)).map_pt
        (basedLoopMap (actR K (n + 1) σ) (actR_rb K (n + 1) σ) ((EK K).suspLoop n r p)) := by
    apply GenLoop.ext; intro t
    exact (actZ_natural f (n + 1) σ _).symm
  exact (congrArg CubeSwap.cls h).trans ((cls_basedLoopMap _ _ _).trans
    ((congrArg _ (suspLoop_actR_sign K n r σ p)).trans (map_zpow _ _ _)))

/-- **The sign law on all retained suspensions of a level-weak target.** If `|f_n|` is surjective on
`π_r`, then every `σ ∈ Σ_{n+1}` acts on every retained suspension class `[suspLoop q]` of `U Z` by
`sign σ`. -/
theorem suspLoop_sign_of_surjective {Z : SymmetricSpectrum} (f : (SymSp.freeSpectrum 0).obj K ⟶ Z)
    (n r : ℕ) (hs : Function.Surjective (basedHomotopyGroupMap (N := Fin r)
      (Spectrum.realMap (forgetSeq.map f) n).f (Spectrum.realMap (forgetSeq.map f) n).map_pt))
    (σ : FiniteBijection.mk (n + 1) ⟶ FiniteBijection.mk (n + 1))
    (q : Ω^ (Fin r) (|PtSSet.toSSet.obj ((forgetSeq.obj Z).E n)|) ((forgetSeq.obj Z).rb n)) :
    CubeSwap.cls (basedLoopMap (actZ Z (n + 1) σ) (actZ_rb Z (n + 1) σ)
        ((forgetSeq.obj Z).suspLoop n r q)) =
      CubeSwap.cls ((forgetSeq.obj Z).suspLoop n r q) ^ ((Equiv.Perm.sign σ.toEquiv : ℤˣ) : ℤ) := by
  obtain ⟨a, ha⟩ := hs (CubeSwap.cls q)
  induction a using Quotient.inductionOn with | h p => ?_
  have hq : CubeSwap.cls ((forgetSeq.obj Z).suspLoop n r q) =
      CubeSwap.cls ((forgetSeq.obj Z).suspLoop n r (basedLoopMap (Spectrum.realMap (forgetSeq.map f) n).f
        (Spectrum.realMap (forgetSeq.map f) n).map_pt p)) :=
    Quotient.sound ((forgetSeq.obj Z).suspLoop_homotopic n r (Quotient.exact ha).symm)
  rw [cls_basedLoopMap, hq, ← cls_basedLoopMap]
  exact suspLoop_image_sign K f n r σ p

end StableAdams.ConnectiveComplexKTheory.SymStab.SignTransport
