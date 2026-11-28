module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.StageExactSegment
import StableAdams.Topology.Homotopy.Excision.SubspacePair
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compatibility of the stage segments with the triangular transitions

For the stage boundary `stDelta`:

* **increasing `m` at fixed `n`** (`S_abs = sStep` on all four corners): the raw boundary
  anticommutes, `stDelta_{k+1} ∘ S_abs = -S_abs ∘ stDelta_k` (`stDelta_sStep`;
  `mvDelta_suspension` together with the identification `Σ(α(A)) = (Σα)(ΣA)`, `ιS`, and the
  naturality `mvDelta_natural`);
* **increasing `n` at fixed `m`** (the map of squares `Σ^{k}σₙ = sigmaStep` on all four corners,
  the original innermost-coordinate convention): the raw boundary commutes
  (`stDelta_sigmaStep`).
-/

open CategoryTheory Limits Set Topology
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV

/-! ### The suspension identification in the `PtSp` model -/

section SuspId

variable {P Q : PtSp.{u}}

theorem range_susp_eqS (g : P.Hom Q) :
    range g.susp.1 = suspSub (range g.1) ((ptR g : range g.1) : Q.X) := by
  ext z
  constructor
  · rintro ⟨z', rfl⟩
    obtain ⟨p, rfl⟩ := Susp.mk_surjective P.base z'
    exact ⟨(show I × P.X from p).1, g.1 (show I × P.X from p).2, mem_range_self _, rfl⟩
  · rintro ⟨u, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨sm P.base u a, rfl⟩

/-- The identification `(Σ Q, Σ g(P)) → (Σ Q, (Σg)(Σ P))`, the identity. -/
def ιS (g : P.Hom Q) : BasedPairMap (suspSub (range g.1) ((ptR g : range g.1) : Q.X))
    (range g.susp.1) (suspPt (ptR g)) (ptR g.susp) where
  toContinuousMap := ContinuousMap.id _
  mapsTo' := fun _ hz => (range_susp_eqS g).symm ▸ hz
  map_basepoint' := rfl

/-- Its inverse. -/
def ιSinv (g : P.Hom Q) : BasedPairMap (range g.susp.1)
    (suspSub (range g.1) ((ptR g : range g.1) : Q.X)) (ptR g.susp) (suspPt (ptR g)) where
  toContinuousMap := ContinuousMap.id _
  mapsTo' := fun _ hz => range_susp_eqS g ▸ hz
  map_basepoint' := rfl

theorem ιS_bijective (g : P.Hom Q) (n : ℕ) :
    Function.Bijective (RelHomotopyGroup.mapHom n (ιS g)) :=
  HighCellRelativeExcision.mapHom_bijective_of_inverse _ (ιSinv g) (BasedPairMap.ext rfl) (BasedPairMap.ext rfl) n

end SuspId

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D)
  (fg' : B ⟶ D) [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
  (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n)) (hw : fi ≫ fg' = fg ≫ fi')

/-! ### Increasing `m`: suspension -/

section MStep

/-- The identification for the `B`-corner (and, applied to `i'`, the `D`-corner). -/
def ιA {E E' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (f : E ⟶ E') (n k : ℕ) :
    BasedPairMap (suspSub (range ((gHom f n).iter k).1)
        ((ptR ((gHom f n).iter k) : range ((gHom f n).iter k).1) : ((realPtSp E' n).iter k).X))
      (range ((gHom f n).iter (k + 1)).1) (suspPt (ptR ((gHom f n).iter k)))
      (ptR ((gHom f n).iter (k + 1))) :=
  ιS ((gHom f n).iter k)

theorem ιA_bijective {E E' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (f : E ⟶ E') (n k r : ℕ) :
    Function.Bijective (RelHomotopyGroup.mapHom r (ιA f n k)) :=
  ιS_bijective ((gHom f n).iter k) r

omit hm in
theorem eS_susp_sq (n k : ℕ) :
    (eS fi fg fi' fg' hw n (k + 1)).comp (ιA fi n k) =
      (ιA fi' n k).comp (suspPairMap (eS fi fg fi' fg' hw n k)) :=
  BasedPairMap.ext rfl

omit hm in
theorem suspPair_bijective (n k r : ℕ)
    (he : Function.Bijective (RelHomotopyGroup.mapHom r (eS fi fg fi' fg' hw n (k + 1)))) :
    Function.Bijective (RelHomotopyGroup.mapHom r (suspPairMap (eS fi fg fi' fg' hw n k))) := by
  have hc : ⇑(RelHomotopyGroup.mapHom r (ιA fi' n k)) ∘
      ⇑(RelHomotopyGroup.mapHom r (suspPairMap (eS fi fg fi' fg' hw n k))) =
      ⇑(RelHomotopyGroup.mapHom r (eS fi fg fi' fg' hw n (k + 1))) ∘
        ⇑(RelHomotopyGroup.mapHom r (ιA fi n k)) := by
    rw [← MonoidHom.coe_comp, ← MonoidHom.coe_comp, RelHomotopyGroup.mapHom_comp,
      RelHomotopyGroup.mapHom_comp, eS_susp_sq]
  rw [← Function.Bijective.of_comp_iff' (ιA_bijective fi' n k r), hc]
  exact he.comp (ιA_bijective fi n k r)

/-- The `A`-corner transport commutes with suspension. -/
theorem φA_sAbs (n k t : ℕ) (w : π_ (t + 2) ((realPtSp A n).iter k).X ((realPtSp A n).iter k).base) :
    fA (t + 2) (ιA fi n k)
        (sAbsSub t _ (range (αS fi n k).1) (ptAS fi n k)
          (φIso (αS fi n k) (isEmbedding_αS fi n k) (t + 1) w)) =
      φIso (αS fi n (k + 1)) (isEmbedding_αS fi n (k + 1)) (t + 2)
        (sAbsHom (x₀ := ((realPtSp A n).iter k).base) (t + 1) w) := by
  induction w using Quotient.inductionOn with | h p => rfl

/-- **The raw boundary anticommutes with `S_abs`**: `δ_{k+1} ∘ S_abs = -S_abs ∘ δ_k`. -/
theorem stDelta_sStep (n t k : ℕ)
    (he : Function.Bijective (eRel t (eS fi fg fi' fg' hw n k)))
    (he₁ : Function.Bijective (eRel (t + 1) (eS fi fg fi' fg' hw n (k + 1))))
    (z : triObj D n (t + 1) k) :
    stDelta fi fg fi' fg' hw n (t + 1) (k + 1) he₁ (sStep D n (t + 1) k z) =
      -sStep A n t k (stDelta fi fg fi' fg' hw n t k he z) := by
  have heS := suspPair_bijective fi fg fi' fg' hw n k (t + 2) he₁
  have hnat := DFunLike.congr_fun (mvDelta_natural (suspPairMap (eS fi fg fi' fg' hw n k))
    (eS fi fg fi' fg' hw n (k + 1)) (ιA fi n k) (ιA fi' n k) (t + 1)
    (eS_susp_sq fi fg fi' fg' hw n k) heS he₁) (sStep D n (t + 1) k z)
  have hsus := mvDelta_suspension_additive t (eS fi fg fi' fg' hw n k) he heS z.toMul
  have hid : (MonoidHom.toAdditive (gX (t + 1 + 2) (ιA fi' n k))) (sStep D n (t + 1) k z) =
      sStep D n (t + 1) k z := by
    induction z using Additive.rec with | _ z => ?_
    induction z using Quotient.inductionOn with | h p => rfl
  set w := stDelta fi fg fi' fg' hw n t k he z with hwdef
  have hw' : mvDelta t (eS fi fg fi' fg' hw n k) he z = φA fi n k (t + 1) w := by
    rw [hwdef, stDelta_apply, AddEquiv.apply_symm_apply]
  have h1 : mvDelta (t + 1) (eS fi fg fi' fg' hw n (k + 1)) he₁ (sStep D n (t + 1) k z) =
      MonoidHom.toAdditive (fA (t + 1 + 1) (ιA fi n k))
        (mvDelta (t + 1) (suspPairMap (eS fi fg fi' fg' hw n k)) heS (sStep D n (t + 1) k z)) :=
    (congrArg (mvDelta (t + 1) (eS fi fg fi' fg' hw n (k + 1)) he₁) hid).symm.trans hnat.symm
  have h2 : mvDelta (t + 1) (suspPairMap (eS fi fg fi' fg' hw n k)) heS (sStep D n (t + 1) k z) =
      -Additive.ofMul (sAbsSub t _ (range (αS fi n k).1) (ptAS fi n k)
        (φIso (αS fi n k) (isEmbedding_αS fi n k) (t + 1) w.toMul)) := by
    have h2' : mvDelta (t + 1) (suspPairMap (eS fi fg fi' fg' hw n k)) heS
        (sStep D n (t + 1) k z) = -Additive.ofMul (sAbsSub t _ (range (αS fi n k).1) (ptAS fi n k)
          (mvDelta t (eS fi fg fi' fg' hw n k) he z).toMul) := hsus
    rw [h2', hw']
    rfl
  have h3 : MonoidHom.toAdditive (fA (t + 1 + 1) (ιA fi n k))
      (-Additive.ofMul (sAbsSub t _ (range (αS fi n k).1) (ptAS fi n k)
        (φIso (αS fi n k) (isEmbedding_αS fi n k) (t + 1) w.toMul))) =
      -(φA fi n (k + 1) (t + 2)) (sStep A n t k w) := by
    rw [map_neg]
    exact congrArg (fun x => -Additive.ofMul x) (φA_sAbs fi n k t w.toMul)
  refine (φA fi n (k + 1) (t + 2)).symm_apply_eq.2 ?_
  refine h1.trans ((congrArg _ h2).trans (h3.trans ?_))
  exact (map_neg (φA fi n (k + 1) (t + 2)) _).symm

end MStep

/-! ### Increasing `n`: the structure maps -/

section NStep

/-- The pair map `Σᵏσₙ : (Σᵏ⁺¹|Bₙ|, Σᵏ⁺¹|iₙ|) → (Σᵏ|Bₙ₊₁|, Σᵏ|iₙ₊₁|)` of the map of squares. -/
def σPair {E E' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (f : E ⟶ E') (n k : ℕ) :
    BasedPairMap (range ((gHom f n).iter (k + 1)).1) (range ((gHom f (n + 1)).iter k).1)
      (ptR ((gHom f n).iter (k + 1))) (ptR ((gHom f (n + 1)).iter k)) where
  toContinuousMap := (sigmaIter E' n k).1
  mapsTo' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨(sigmaIter E n k).1 a, sigmaIter_natural f n k a⟩
  map_basepoint' := (sigmaIter E' n k).2

omit hm in
theorem eS_sigma_sq (n k : ℕ) :
    (eS fi fg fi' fg' hw (n + 1) k).comp (σPair fi n k) =
      (σPair fi' n k).comp (eS fi fg fi' fg' hw n (k + 1)) := by
  apply BasedPairMap.ext; ext x
  exact sigmaIter_natural fg' n k x

/-- The `A`-corner transport commutes with the structure maps. -/
theorem φA_sigma (n k t : ℕ)
    (w : π_ (t + 1) ((realPtSp A n).iter (k + 1)).X ((realPtSp A n).iter (k + 1)).base) :
    fA t (σPair fi n k) (φIso (αS fi n (k + 1)) (isEmbedding_αS fi n (k + 1)) t w) =
      φIso (αS fi (n + 1) k) (isEmbedding_αS fi (n + 1) k) t
        (HomotopyGroup.mapHom (N := Fin (t + 1)) (sigmaIter A n k).1 (sigmaIter A n k).2 w) := by
  induction w using Quotient.inductionOn with | h p =>
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  ext y
  exact (sigmaIter_natural fi n k (p y)).symm

/-- **The raw boundary commutes with the structure maps** (an ordinary map of pointed squares). -/
theorem stDelta_sigmaStep (n t k : ℕ)
    (he : Function.Bijective (eRel t (eS fi fg fi' fg' hw n (k + 1))))
    (he₁ : Function.Bijective (eRel t (eS fi fg fi' fg' hw (n + 1) k)))
    (z : triObj D n (t + 1) (k + 1)) :
    stDelta fi fg fi' fg' hw (n + 1) t k he₁ (sigmaStep D n (t + 1) k z) =
      sigmaStep A n t k (stDelta fi fg fi' fg' hw n t (k + 1) he z) := by
  have hnat := DFunLike.congr_fun (mvDelta_natural (eS fi fg fi' fg' hw n (k + 1))
    (eS fi fg fi' fg' hw (n + 1) k) (σPair fi n k) (σPair fi' n k) t
    (eS_sigma_sq fi fg fi' fg' hw n k) he he₁) z
  change (φA fi (n + 1) k (t + 1)).symm
      (mvDelta t (eS fi fg fi' fg' hw (n + 1) k) he₁ (sigmaStep D n (t + 1) k z)) = _
  have hg : sigmaStep D n (t + 1) k z = MonoidHom.toAdditive (gX (t + 2) (σPair fi' n k)) z := rfl
  set w := stDelta fi fg fi' fg' hw n t (k + 1) he z with hwdef
  have hw' : mvDelta t (eS fi fg fi' fg' hw n (k + 1)) he z = φA fi n (k + 1) (t + 1) w := by
    rw [hwdef, stDelta_apply, AddEquiv.apply_symm_apply]
  refine (φA fi (n + 1) k (t + 1)).symm_apply_eq.2 ?_
  refine (congrArg (mvDelta t (eS fi fg fi' fg' hw (n + 1) k) he₁) hg).trans (hnat.symm.trans ?_)
  change Additive.ofMul (fA (t + 1) (σPair fi n k)
    (mvDelta t (eS fi fg fi' fg' hw n (k + 1)) he z).toMul) = _
  rw [hw']
  exact congrArg Additive.ofMul (φA_sigma fi n k (t + 1) w.toMul)

end NStep

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision
