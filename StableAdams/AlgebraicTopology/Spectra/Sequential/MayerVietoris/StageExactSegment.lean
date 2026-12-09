module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.TriangularModel
public import StableAdams.Topology.Homotopy.Excision.MayerVietoris
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The exact Mayer–Vietoris segment at one stage

For a level-monomorphic levelwise
pushout square of spectra `A → B, A → C, B → D, C → D`, at level `n` and suspension depth `k`,
with the triangular groups `triObj E n d k = π_{d+2}(Σᵏ|Eₙ|)`:

* `stPhi = (Σᵏ|iₙ|_*, -Σᵏ|gₙ|_*)`, `stPsi = Σᵏ|g'ₙ|_* + Σᵏ|i'ₙ|_*` (the original inclusion-induced
  maps, `triObjMap`);
* `stDelta = φ_A⁻¹ ∘ ∂ ∘ e⁻¹ ∘ j_D` (`mvDelta` for the actual pair map `eS`, read on
  `Σᵏ|Aₙ|` through the embedding `Σᵏ|iₙ|`), defined when `e_{t+3}` is bijective;
* `stage_exact`: if `t + 4 < 2k - 2` (so `e_{t+3}`, `e_{t+4}` are bijective by
  `suspendedOneMonoRelativeExcision`), the segment
  `π_{t+3}(Σᵏ|Aₙ|) → π_{t+3}(Σᵏ|Bₙ|) ⊕ π_{t+3}(Σᵏ|Cₙ|) → π_{t+3}(Σᵏ|Dₙ|) → π_{t+2}(Σᵏ|Aₙ|) →
  π_{t+2}(Σᵏ|Bₙ|) ⊕ π_{t+2}(Σᵏ|Cₙ|)` is exact at its three middle terms; so is the segment with
  `-stDelta` (`stage_exact_neg`).
-/

open CategoryTheory Limits Set Topology
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV

variable {A B C D : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}} (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D)
  (fg' : B ⟶ D)

/-! ### Transport identities -/

section Transport

theorem iA_φIso {P Q : PtSp.{u}} (g : P.Hom Q) (hg : IsEmbedding g.1) (r : ℕ)
    (x : π_ (r + 1) P.X P.base) :
    iA r Q.X (range g.1) (ptR g) (φIso g hg r x) =
      HomotopyGroup.mapHom (N := Fin (r + 1)) g.1 g.2 x := by
  induction x using Quotient.inductionOn with | h p => rfl

theorem fA_φIso (hw : fi ≫ fg' = fg ≫ fi') [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
    (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n)) (n k r : ℕ)
    (x : π_ (r + 1) ((realPtSp A n).iter k).X ((realPtSp A n).iter k).base) :
    fA r (eS fi fg fi' fg' hw n k) (φIso (αS fi n k) (isEmbedding_αS fi n k) r x) =
      φIso (δS fi' n k) (isEmbedding_δS fi fg fi' fg' h n k) r
        (HomotopyGroup.mapHom (N := Fin (r + 1)) (γS fg n k).1 (γS fg n k).2 x) := by
  induction x using Quotient.inductionOn with | h p =>
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  ext y
  exact iter_comm fi fg fi' fg' hw n k (p y)

theorem gX_eS (hw : fi ≫ fg' = fg ≫ fi') (n k r : ℕ)
    (x : π_ (r + 1) ((realPtSp B n).iter k).X ((realPtSp B n).iter k).base) :
    gX r (eS fi fg fi' fg' hw n k) x = HomotopyGroup.mapHom (N := Fin (r + 1)) (βS fg' n k).1
      (βS fg' n k).2 x := rfl

end Transport

/-! ### The stage maps -/

section Stage

variable [hm : ∀ n, Mono (PtSSet.toSSet.map (fi.f n))]
  (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n)) (hw : fi ≫ fg' = fg ≫ fi')

/-- `(Σᵏ|iₙ|_*, -Σᵏ|gₙ|_*)`. -/
def stPhi (n d k : ℕ) : triObj A n d k →+ triObj B n d k × triObj C n d k :=
  (triObjMap fi n d k).hom.prod (-(triObjMap fg n d k).hom)

/-- `Σᵏ|g'ₙ|_* + Σᵏ|i'ₙ|_*`. -/
def stPsi (n d k : ℕ) : triObj B n d k × triObj C n d k →+ triObj D n d k :=
  (triObjMap fg' n d k).hom.coprod (triObjMap fi' n d k).hom

/-- The additive transport `π_{r+1}(Σᵏ|Aₙ|) ≃ π_{r+1}(Σᵏ|iₙ|(Σᵏ|Aₙ|))`. -/
def φA (n k r : ℕ) := MulEquiv.toAdditive (φIso (αS fi n k) (isEmbedding_αS fi n k) r)

/-- The additive transport for `C`. -/
def φC (n k r : ℕ) := MulEquiv.toAdditive (φIso (δS fi' n k) (isEmbedding_δS fi fg fi' fg' h n k) r)

/-- **The raw boundary of the stage**, `φ_A⁻¹ ∘ ∂ ∘ e_{t+3}⁻¹ ∘ j_D`. -/
def stDelta (n t k : ℕ) (he : Function.Bijective (eRel t (eS fi fg fi' fg' hw n k))) :
    triObj D n (t + 1) k →+ triObj A n t k :=
  (φA fi n k (t + 1)).symm.toAddMonoidHom.comp (mvDelta t (eS fi fg fi' fg' hw n k) he)

theorem stDelta_apply (n t k : ℕ) (he : Function.Bijective (eRel t (eS fi fg fi' fg' hw n k)))
    (z : triObj D n (t + 1) k) :
    stDelta fi fg fi' fg' hw n t k he z =
      (φA fi n k (t + 1)).symm (mvDelta t (eS fi fg fi' fg' hw n k) he z) := rfl

theorem stPhi_transport (n k r : ℕ) (x : triObj A n r k) :
    mvPhi r (eS fi fg fi' fg' hw n k) (φA fi n k (r + 1) x) =
      ((stPhi fi fg n r k x).1, φC fi fg fi' fg' h n k (r + 1) (stPhi fi fg n r k x).2) := by
  refine Prod.ext ?_ ?_
  · exact congrArg Additive.ofMul (iA_φIso (αS fi n k) (isEmbedding_αS fi n k) (r + 1) x.toMul)
  · change -Additive.ofMul (fA (r + 1) (eS fi fg fi' fg' hw n k)
        (φIso (αS fi n k) (isEmbedding_αS fi n k) (r + 1) x.toMul)) =
      φC fi fg fi' fg' h n k (r + 1) (-(triObjMap fg n r k).hom x)
    exact (congrArg (fun z => -Additive.ofMul z)
      (fA_φIso fi fg fi' fg' hw h n k (r + 1) x.toMul)).trans
      (map_neg (φC fi fg fi' fg' h n k (r + 1)) ((triObjMap fg n r k).hom x)).symm

theorem stPsi_transport (n k r : ℕ) (y : triObj B n r k × triObj C n r k) :
    stPsi fi' fg' n r k y =
      mvPsi r (eS fi fg fi' fg' hw n k) (y.1, φC fi fg fi' fg' h n k (r + 1) y.2) := by
  rw [mvPsi_apply]
  change (triObjMap fg' n r k).hom y.1 + (triObjMap fi' n r k).hom y.2 = _
  congr 1
  exact (congrArg Additive.ofMul (iA_φIso (δS fi' n k) (isEmbedding_δS fi fg fi' fg' h n k)
    (r + 1) y.2.toMul)).symm

/-! ### Exactness -/

include h in
/-- **The exact segment at one stage.** With `e_{t+3}` bijective and `e_{t+4}` surjective, the
segment `A_{t+3} → B_{t+3} ⊕ C_{t+3} → D_{t+3} → A_{t+2} → B_{t+2} ⊕ C_{t+2}` is exact. -/
theorem stage_exact (n t k : ℕ) (he : Function.Bijective (eRel t (eS fi fg fi' fg' hw n k)))
    (he' : Function.Surjective (RelHomotopyGroup.mapHom (t + 2) (eS fi fg fi' fg' hw n k))) :
    Function.Exact (stPhi fi fg n (t + 1) k) (stPsi fi' fg' n (t + 1) k) ∧
    Function.Exact (stPsi fi' fg' n (t + 1) k) (stDelta fi fg fi' fg' hw n t k he) ∧
    Function.Exact (stDelta fi fg fi' fg' hw n t k he) (stPhi fi fg n t k) := by
  have E1 := mv_exact_BC t (eS fi fg fi' fg' hw n k) he he'
  have E2 := mv_exact_D t (eS fi fg fi' fg' hw n k) he
  have E3 := mv_exact_A t (eS fi fg fi' fg' hw n k) he
  refine ⟨fun y => ?_, fun z => ?_, fun x => ?_⟩
  · rw [stPsi_transport fi fg fi' fg' h hw]
    refine (E1 _).trans ?_
    constructor
    · rintro ⟨x', hx'⟩
      obtain ⟨x, rfl⟩ := (φA fi n k (t + 2)).surjective x'
      have H := (stPhi_transport fi fg fi' fg' h hw n k (t + 1) x).symm.trans hx'
      obtain ⟨H1, H2⟩ := Prod.ext_iff.1 H
      exact ⟨x, Prod.ext_iff.2 ⟨H1, (φC fi fg fi' fg' h n k (t + 2)).injective H2⟩⟩
    · rintro ⟨x, rfl⟩
      exact ⟨φA fi n k (t + 2) x, stPhi_transport fi fg fi' fg' h hw n k (t + 1) x⟩
  · have key : stDelta fi fg fi' fg' hw n t k he z = 0 ↔
        mvDelta t (eS fi fg fi' fg' hw n k) he z = 0 :=
      (φA fi n k (t + 1)).symm.map_eq_zero_iff
    refine key.trans ((E2 _).trans ?_)
    constructor
    · rintro ⟨⟨b, c'⟩, rfl⟩
      obtain ⟨c, rfl⟩ := (φC fi fg fi' fg' h n k (t + 2)).surjective c'
      exact ⟨(b, c), stPsi_transport fi fg fi' fg' h hw n k (t + 1) (b, c)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, (stPsi_transport fi fg fi' fg' h hw n k (t + 1) y).symm⟩
  · have hx : stPhi fi fg n t k x = 0 ↔ mvPhi t (eS fi fg fi' fg' hw n k) (φA fi n k (t + 1) x) = 0 := by
      have T := stPhi_transport fi fg fi' fg' h hw n k t x
      constructor
      · intro h0
        obtain ⟨h01, h02⟩ := Prod.ext_iff.1 h0
        refine T.trans (Prod.ext_iff.2 ⟨h01, ?_⟩)
        change φC fi fg fi' fg' h n k (t + 1) (stPhi fi fg n t k x).2 = 0
        rw [h02]
        exact map_zero _
      · intro h0
        obtain ⟨h11, h12⟩ := Prod.ext_iff.1 (T.symm.trans h0)
        exact Prod.ext_iff.2 ⟨h11, (φC fi fg fi' fg' h n k (t + 1)).map_eq_zero_iff.1 h12⟩
    refine hx.trans ((E3 _).trans ?_)
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      exact (congrArg (φA fi n k (t + 1)).symm hz).trans
        ((φA fi n k (t + 1)).symm_apply_apply x)
    · rintro ⟨z, rfl⟩
      exact ⟨z, ((φA fi n k (t + 1)).apply_symm_apply _).symm⟩

include h in
/-- The stage segment stays exact with the boundary multiplied by `-1` (hence by `(-1)^m`). -/
theorem stage_exact_neg (n t k : ℕ) (he : Function.Bijective (eRel t (eS fi fg fi' fg' hw n k)))
    (he' : Function.Surjective (RelHomotopyGroup.mapHom (t + 2) (eS fi fg fi' fg' hw n k))) :
    Function.Exact (stPsi fi' fg' n (t + 1) k) (-stDelta fi fg fi' fg' hw n t k he) ∧
    Function.Exact (-stDelta fi fg fi' fg' hw n t k he) (stPhi fi fg n t k) := by
  obtain ⟨-, E2, E3⟩ := stage_exact fi fg fi' fg' h hw n t k he he'
  refine ⟨fun z => ?_, fun x => ?_⟩
  · rw [AddMonoidHom.neg_apply, neg_eq_zero]; exact E2 z
  · rw [E3 x]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨-z, by simp⟩
    · rintro ⟨z, rfl⟩; exact ⟨-z, by simp⟩

include h in
/-- The bijectivity hypotheses hold in the excision range. -/
theorem stage_hyps (n t k : ℕ) (hk : 3 ≤ k) (ht : t + 4 < 2 * k - 2) :
    Function.Bijective (eRel t (eS fi fg fi' fg' hw n k)) ∧
      Function.Surjective (RelHomotopyGroup.mapHom (t + 2) (eS fi fg fi' fg' hw n k)) :=
  ⟨(eS_range fi fg fi' fg' h hw n k hk).1 t (by omega),
    ((eS_range fi fg fi' fg' h hw n k hk).1 (t + 1) (by omega)).2⟩

end Stage

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision
