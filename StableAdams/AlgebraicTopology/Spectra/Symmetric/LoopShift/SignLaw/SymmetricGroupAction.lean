module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.SmashCoordinates
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SmashCoordinatesEquivariant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized symmetric-group action on the retained suspension classes of `U F₀K`

`actR n σ` is the realization of the symmetric-spectrum action of `σ ∈ Σ_n` on the level
`(U F₀K)_n = (F₀K)_n`.

* **`tau_actR`**: in the smash coordinates `tau`, `actR n σ` is `leftMap (powReindex σ)`
  (`homeo_equivariant` / `nativePerm`);
* **`suspLoop_actR_sign`**: on every retained suspension class `[suspLoop p] ∈ π_{r+1}(|(U F₀K)_{n+1}|)`,
  `σ_* [suspLoop p] = [suspLoop p] ^ sign σ` (`suspLoop_perm_sign`, transported along the inverse
  smash-coordinate homeomorphism).
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.PermTau

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp StableAdams.SectionedFibrationClassification.PointedSingularMapping
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroAction
open StableAdams.ConnectiveComplexKTheory.SymStab.RealFreeStruct StableAdams.ConnectiveComplexKTheory.SymStab.TauCoord
open StableAdams.ConnectiveComplexKTheory.SymStab.SmashRot StableAdams.ConnectiveComplexKTheory.SymStab.ReflPerm
open scoped Topology.Homotopy

variable (K : PointedSSet.{0})

/-- `tau` as a homeomorphism. -/
def tauH (n : ℕ) : |PtSSet.toSSet.obj ((EK K).E n)| ≃ₜ TopSmash (TopSp.Sph.{0} n).pt (base K) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (RealizedSphereConcatenation.spIso (level n K)))).trans (homeo n K)

lemma tauH_apply (n : ℕ) (z : |PtSSet.toSSet.obj ((EK K).E n)|) : tauH K n z = tau K n z := rfl

/-- The realized symmetric-group action on `|(U F₀K)_n|`. -/
def actR (n : ℕ) (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk n) :
    C(|PtSSet.toSSet.obj ((EK K).E n)|, |PtSSet.toSSet.obj ((EK K).E n)|) :=
  (SSet.toTop.map (PtSSet.toSSet.map
    (PointedSSet.toSimplicialPointed.map (((SymSp.freeSpectrum 0).obj K).X.functor.map σ)))).hom

lemma spIso_natural {X Y : PointedSSet.{0}} (f : X ⟶ Y) :
    PtSSet.toSSet.map (PointedSSet.toSimplicialPointed.map f) ≫ (RealizedSphereConcatenation.spIso Y).hom =
      (RealizedSphereConcatenation.spIso X).hom ≫ f.right := rfl

/-- **The realized action is `nativePerm` in smash coordinates.** -/
theorem tau_actR (n : ℕ) (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk n)
    (z : |PtSSet.toSSet.obj ((EK K).E n)|) :
    tau K n (actR K n σ z) =
      leftMap (base K) (PtCGWH.Hom.toFun (TopSp.powReindex PtCGWH.circle σ.toEquiv))
        (PtCGWH.map_pt' _) (tau K n z) := by
  have h : SSet.toTop.map (RealizedSphereConcatenation.spIso (level n K)).hom (actR K n σ z) =
      SSet.toTop.map (((SymSp.freeSpectrum 0).obj K).X.functor.map σ).right
        (SSet.toTop.map (RealizedSphereConcatenation.spIso (level n K)).hom z) := by
    change (SSet.toTop.map (PtSSet.toSSet.map (PointedSSet.toSimplicialPointed.map
        (((SymSp.freeSpectrum 0).obj K).X.functor.map σ))) ≫
      SSet.toTop.map (RealizedSphereConcatenation.spIso (level n K)).hom) z = _
    rw [← Functor.map_comp, spIso_natural, Functor.map_comp]
    rfl
  unfold tau
  rw [h, homeo_equivariant]
  rfl

lemma tau_injective (n : ℕ) : Function.Injective (tau K n) := (tauH K n).injective

lemma actR_rb (n : ℕ) (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk n) :
    actR K n σ ((EK K).rb n) = (EK K).rb n := by
  apply tau_injective
  rw [tau_actR, tau_rb]
  exact leftMap_base (base K) _ _

/-- The inverse smash coordinates, as a continuous map. -/
def tauInv (n : ℕ) : C(TopSmash (TopSp.Sph.{0} n).pt (base K), |PtSSet.toSSet.obj ((EK K).E n)|) :=
  ⟨(tauH K n).symm, (tauH K n).symm.continuous⟩

lemma tauInv_tau (n : ℕ) (z : |PtSSet.toSSet.obj ((EK K).E n)|) : tauInv K n (tau K n z) = z :=
  (tauH K n).symm_apply_apply z

lemma tauInv_base (n : ℕ) : tauInv K n (smashBase (TopSp.Sph.{0} n).pt (base K)) = (EK K).rb n := by
  rw [← tau_rb, tauInv_tau]

/-- **The realized symmetric-group action on the retained suspension classes of `U F₀K` is the sign.**
For `σ ∈ Σ_{n+1}` acting on `|(U F₀K)_{n+1}|` (the realization of the symmetric-spectrum action) and
every retained suspension class `[suspLoop p] ∈ π_{r+1}(|(U F₀K)_{n+1}|)`,
`σ_* [suspLoop p] = [suspLoop p] ^ sign σ`. -/
theorem suspLoop_actR_sign (n r : ℕ) (σ : FiniteBijection.mk (n + 1) ⟶ FiniteBijection.mk (n + 1))
    (p : Ω^ (Fin r) (|PtSSet.toSSet.obj ((EK K).E n)|) ((EK K).rb n)) :
    CubeSwap.cls (basedLoopMap (actR K (n + 1) σ) (actR_rb K (n + 1) σ) ((EK K).suspLoop n r p)) =
      CubeSwap.cls ((EK K).suspLoop n r p) ^ ((Equiv.Perm.sign σ.toEquiv : ℤˣ) : ℤ) := by
  set q := (EK K).suspLoop n r p
  have h1 : basedLoopMap (actR K (n + 1) σ) (actR_rb K (n + 1) σ) q =
      basedLoopMap (tauInv K (n + 1)) (tauInv_base K (n + 1))
        (basedLoopMap (leftMap (base K) (reindexC σ.toEquiv) (reindexC_pt σ.toEquiv))
          (leftMap_base (base K) _ _) (tauLoop K (n + 1) q)) := by
    apply GenLoop.ext; intro t
    change actR K (n + 1) σ (q t) = tauInv K (n + 1) (leftMap (base K) (reindexC σ.toEquiv) (reindexC_pt σ.toEquiv)
      (tau K (n + 1) (q t)))
    exact ((tauInv_tau K (n + 1) _).symm.trans (congrArg (tauInv K (n + 1)) (tau_actR K (n + 1) σ (q t))))
  have h2 : q = basedLoopMap (tauInv K (n + 1)) (tauInv_base K (n + 1)) (tauLoop K (n + 1) q) := by
    apply GenLoop.ext; intro t
    change q t = tauInv K (n + 1) (tau K (n + 1) (q t))
    rw [tauInv_tau]
  have hc : ∀ x : Ω^ (Fin (r + 1)) (TopSmash (TopSp.Sph.{0} (n + 1)).pt (base K)) (smashBase _ (base K)),
      CubeSwap.cls (basedLoopMap (tauInv K (n + 1)) (tauInv_base K (n + 1)) x) =
        basedHomotopyGroupHom (tauInv K (n + 1)) (tauInv_base K (n + 1)) (CubeSwap.cls x) :=
    fun _ => rfl
  rw [h1]
  refine (hc _).trans ((congrArg _ (suspLoop_perm_sign K n r σ.toEquiv p)).trans
    ((map_zpow _ _ _).trans ?_))
  rw [← hc, ← h2]

end StableAdams.ConnectiveComplexKTheory.SymStab.PermTau
