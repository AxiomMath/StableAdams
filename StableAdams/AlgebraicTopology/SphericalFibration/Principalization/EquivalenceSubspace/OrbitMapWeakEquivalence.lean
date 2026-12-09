module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.FiberAsProduct
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidUnitCofibration
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.SingletonMaps
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.SingletonOrbitMap
import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The orbit theorem by the retained per-coordinate argument (`proof-rigid-fiber-orbit-weak-equivalences`)

Fix `b ∈ B` and `p ∈ P_b`. For each coordinate `i`, with `pᵢ = sP p i : Yᵢ → E_{i,b}` (a pointed homotopy
equivalence), a chosen pointed homotopy inverse `vᵢ` and the specified pointed homotopies `J : vᵢpᵢ ≃ 1`,
`K : pᵢvᵢ ≃ 1`:

* `φK i : hAut_*(Yᵢ) → Eq_*(Yᵢ, E_{i,b})`, `g ↦ pᵢ ∘ g` (both `k`-subspaces), and `ψK i`, `f ↦ vᵢ ∘ f`;
* `homJ i : ψφ ≃ 1` and `homK i : φψ ≃ 1`, `(t, g) ↦ J_t ∘ g` and `(t, f) ↦ K_t ∘ f`: the specified homotopies
  postcomposed with the variable maps, jointly continuous (`continuous_homPost₂`, compact-open on each compact test),
  every time slice in the equivalence subspace (`isPtdHE_slice`);
* `orbitFactorHE i : hAut_*(Yᵢ) ≃ₕ Eq_*(Yᵢ, E_{i,b})`, an actual homotopy equivalence;
* `kifyPiHomeo`: `k(∏ kXᵢ) ≃ₜ k(∏ Xᵢ)`;
* **`rho_alpha_eq_prod`**: through `gkHomeo` and `qbHomeo`, `ρ_b ∘ α_p` is the finite product of the `φK i`;
* **`rigid_fiber_orbit_weak_equivalences`**: the finite product is weak, `ρ_b` is weak, so `α_p` is weak by
  two-out-of-three; with nonempty `P_b` (degree-zero lifting of `ρ_b`) and the left-action equivariance.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

/-! ### Two-variable postcomposition -/

/-- Postcomposition with a continuous map is continuous on the compact-test hom spaces. -/
theorem continuous_homPost {A Z T : Type u} [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace T]
    (q : C(Z, T)) :
    Continuous fun g : Hom.{u} A Z =>
      homComp g (⟨q, q.continuous.continuousGeneratedBy⟩ : Hom.{u} Z T) := by
  rw [Topology.ContinuousMapGeneratedBy.continuous_iff]
  intro i f
  have : (Topology.ContinuousMapGeneratedBy.precomp f ∘ fun g : Hom.{u} A Z =>
      homComp g (⟨q, q.continuous.continuousGeneratedBy⟩ : Hom.{u} Z T)) =
      (fun h : C(_, Z) => q.comp h) ∘ Topology.ContinuousMapGeneratedBy.precomp f := by
    funext g; rfl
  rw [this]
  exact (ContinuousMap.continuous_postcomp q).comp (Topology.ContinuousMapGeneratedBy.continuous_precomp f)

/-- Postcomposition with a homotopy, jointly continuous in time and the map. -/
def homPost₂ {A Z T : Type u} [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace T]
    (Hm : C(I × Z, T)) (q : I × Hom.{u} A Z) : Hom.{u} A T :=
  ⟨fun a => Hm (q.1, q.2 a), fun _ c => Hm.continuous.comp (continuous_const.prodMk (q.2.prop c))⟩

theorem continuous_homPost₂ {A Z T : Type u} [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace T]
    (Hm : C(I × Z, T)) : Continuous (homPost₂ (A := A) Hm) := by
  rw [Topology.ContinuousMapGeneratedBy.continuous_iff]
  intro K c
  let G : C((I × C(tests.{u} K, Z)) × tests.{u} K, T) :=
    Hm.comp ⟨fun q => (q.1.1, q.1.2 q.2), (continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  exact (ContinuousMap.curry G).continuous.comp
    (continuous_fst.prodMk ((Topology.ContinuousMapGeneratedBy.continuous_precomp c).comp continuous_snd))

/-! ### `k(∏ kXᵢ) ≃ₜ k(∏ Xᵢ)` -/

section KPi

variable {ι : Type*} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]

/-- Points of `∏ kXᵢ` and `∏ Xᵢ`. -/
def piKEquiv : (∀ i, kify.{u} (X i)) ≃ (∀ i, X i) where
  toFun x i := WithGeneratedByTopology.equiv (x i)
  invFun x i := WithGeneratedByTopology.equiv.symm (x i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem testIff_piKEquiv : StableAdams.ArithmeticFractureSquare.PathModels.TestIff.{u} (piKEquiv (X := X)) := by
  intro K φ
  constructor
  · intro hφ
    exact continuous_pi fun i => WithGeneratedByTopology.continuous_equiv.comp ((continuous_apply i).comp hφ)
  · intro hφ
    refine continuous_pi fun i => ?_
    exact (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) (fun k => (piKEquiv (φ k)) i)).2
      ((continuous_apply i).comp hφ)

/-- **`k(∏ kXᵢ) ≃ₜ k(∏ Xᵢ)`.** -/
def kifyPiHomeo : kify.{u} (∀ i, kify.{u} (X i)) ≃ₜ kify.{u} (∀ i, X i) :=
  StableAdams.ArithmeticFractureSquare.PathModels.kifyHomeomorphOfTestIff piKEquiv testIff_piKEquiv

end KPi

/-! ### The coordinate homotopy equivalences -/

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
  {H : RigidHyp Yf E} {b : Bse E} (p : PFib H b) (i : Fin n)

/-- `Eq_*(Yᵢ, E_{i,b})`, the `k`-subspace of pointed homotopy equivalences. -/
abbrev EqK (b : Bse E) (i : Fin n) : Type u := kify.{u} (QMap Yf E b i)

/-- A compact-test map from a continuous map. -/
def toHom {A Z : Type u} [TopologicalSpace A] [TopologicalSpace Z] (f : C(A, Z)) : Hom.{u} A Z :=
  ⟨f, f.continuous.continuousGeneratedBy⟩

/-- `g ↦ pᵢ ∘ g` on the ordinary subspaces. -/
def φSet (g : hAutSet Yf i) : QMap Yf E b i :=
  ⟨⟨homComp g.1 (toHom (sP H p i)), by
      show sP H p i (g.1 (Yf.y₀ i)) = _
      exact (congrArg (sP H p i) g.2.1).trans (sP_ptd H p i).1⟩,
    g.2.comp (sP_ptd H p i)⟩

theorem continuous_φSet : Continuous (φSet (Yf := Yf) (E := E) p i) :=
  Continuous.subtype_mk (Continuous.subtype_mk ((continuous_homPost (sP H p i)).comp continuous_subtype_val) _) _

/-- **The coordinate map** `hAut_*(Yᵢ) → Eq_*(Yᵢ, E_{i,b})`, `g ↦ pᵢ ∘ g`. -/
def φK : C(hAutK Yf i, EqK (Yf := Yf) (E := E) b i) := kifyMap.{u} ⟨φSet p i, continuous_φSet p i⟩

variable {p i} (w : C(Fib E (sing i) b, Yf.Y i)) (hw : IsPtdHE w (secF E (sing i) b) (Yf.y₀ i))

/-- `f ↦ vᵢ ∘ f`. -/
def ψSet (f : QMap Yf E b i) : hAutSet Yf i := ⟨homComp f.1.1 (toHom w), f.2.comp hw⟩

theorem continuous_ψSet : Continuous (ψSet (Yf := Yf) (E := E) (b := b) (i := i) w hw) :=
  Continuous.subtype_mk ((continuous_homPost w).comp (continuous_subtype_val.comp continuous_subtype_val)) _

/-- **The inverse** `f ↦ vᵢ ∘ f`. -/
def ψK : C(EqK (Yf := Yf) (E := E) b i, hAutK Yf i) := kifyMap.{u} ⟨ψSet w hw, continuous_ψSet w hw⟩

instance isGeneratedBy_I_kify (X : Type u) [TopologicalSpace X] : IsGeneratedBy tests.{u} (kify.{u} X × I) :=
  StableAdams.ArithmeticFractureSquare.NDR.isGeneratedBy_kify_prod_I X

theorem isGeneratedBy_I_kify' (X : Type u) [TopologicalSpace X] : IsGeneratedBy tests.{u} (I × kify.{u} X) :=
  (Homeomorph.prodComm (kify.{u} X) I).isQuotientMap.isGeneratedBy

/-- `(t, g) ↦ J_t ∘ g`. -/
def homJfun (J : (w.comp (sP H p i)).HomotopyRel (ContinuousMap.id _) {Yf.y₀ i}) :
    C(I × hAutK Yf i, hAutK Yf i) :=
  haveI := isGeneratedBy_I_kify' (hAutSet Yf i)
  ⟨fun q => WithGeneratedByTopology.equiv.symm ⟨homPost₂ J.toContinuousMap (q.1, (WithGeneratedByTopology.equiv q.2).1),
      (WithGeneratedByTopology.equiv q.2).2.comp (isPtdHE_slice J q.1)⟩,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (Continuous.subtype_mk ((continuous_homPost₂ _).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp
        (WithGeneratedByTopology.continuous_equiv.comp continuous_snd)))) _)⟩

/-- **The homotopy `ψφ ≃ 1`**, postcomposing the specified pointed homotopy. -/
def homJ (J : (w.comp (sP H p i)).HomotopyRel (ContinuousMap.id _) {Yf.y₀ i}) :
    ((ψK w hw).comp (φK p i)).Homotopy (ContinuousMap.id (hAutK Yf i)) where
  toFun := homJfun w J
  continuous_toFun := (homJfun w J).continuous
  map_zero_left g := by
    apply WithGeneratedByTopology.equiv.injective
    apply Subtype.ext
    apply ContinuousMapGeneratedBy.ext
    funext y
    exact J.apply_zero _
  map_one_left g := by
    apply WithGeneratedByTopology.equiv.injective
    apply Subtype.ext
    apply ContinuousMapGeneratedBy.ext
    funext y
    exact J.apply_one _

theorem K_sec (K : ((sP H p i).comp w).HomotopyRel (ContinuousMap.id _) {secF E (sing i) b}) (t : I) :
    K (t, secF E (sing i) b) = secF E (sing i) b := K.eq_snd t rfl

/-- `(t, f) ↦ K_t ∘ f`. -/
def homKfun (K : ((sP H p i).comp w).HomotopyRel (ContinuousMap.id _) {secF E (sing i) b}) :
    C(I × EqK (Yf := Yf) (E := E) b i, EqK (Yf := Yf) (E := E) b i) :=
  haveI := isGeneratedBy_I_kify' (QMap Yf E b i)
  ⟨fun q => WithGeneratedByTopology.equiv.symm ⟨⟨homPost₂ K.toContinuousMap (q.1, (WithGeneratedByTopology.equiv q.2).1.1),
      (congrArg (fun e => K (q.1, e)) (WithGeneratedByTopology.equiv q.2).1.2).trans (K_sec w K q.1)⟩,
      (WithGeneratedByTopology.equiv q.2).2.comp (isPtdHE_slice K q.1)⟩,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_homPost₂ _).comp (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp
        (WithGeneratedByTopology.continuous_equiv.comp continuous_snd))))) _) _)⟩

/-- **The homotopy `φψ ≃ 1`**, postcomposing the specified pointed homotopy. -/
def homK (K : ((sP H p i).comp w).HomotopyRel (ContinuousMap.id _) {secF E (sing i) b}) :
    ((φK p i).comp (ψK w hw)).Homotopy (ContinuousMap.id (EqK (Yf := Yf) (E := E) b i)) where
  toFun := homKfun w K
  continuous_toFun := (homKfun w K).continuous
  map_zero_left f := by
    apply WithGeneratedByTopology.equiv.injective
    apply Subtype.ext; apply Subtype.ext
    apply ContinuousMapGeneratedBy.ext
    funext y
    exact K.apply_zero _
  map_one_left f := by
    apply WithGeneratedByTopology.equiv.injective
    apply Subtype.ext; apply Subtype.ext
    apply ContinuousMapGeneratedBy.ext
    funext y
    exact K.apply_one _

/-- **Each coordinate map is an actual homotopy equivalence.** -/
def orbitFactorHE (J : (w.comp (sP H p i)).HomotopyRel (ContinuousMap.id _) {Yf.y₀ i})
    (K : ((sP H p i).comp w).HomotopyRel (ContinuousMap.id _) {secF E (sing i) b}) : ContinuousMap.HomotopyEquiv (hAutK Yf i) (EqK (Yf := Yf) (E := E) b i) where
  toFun := φK p i
  invFun := ψK w hw
  left_inv := ⟨homJ w hw J⟩
  right_inv := ⟨homK w hw K⟩

/-! ### The finite product is `ρ_b ∘ α_p` -/

/-- The product of the coordinate maps on `k(∏ hAut) → k(∏ Eq)`. -/
def prodφ (p : PFib H b) : C(kify.{u} (∀ i, hAutK Yf i), kify.{u} (∀ i, QMap Yf E b i)) :=
  (⟨(kifyPiHomeo : kify.{u} (∀ i, EqK (Yf := Yf) (E := E) b i) ≃ₜ _), kifyPiHomeo.continuous⟩ :
    C(kify.{u} (∀ i, EqK (Yf := Yf) (E := E) b i), kify.{u} (∀ i, QMap Yf E b i))).comp
    (kifyMap.{u} (ContinuousMap.piMap fun i => φK p i))

theorem cg_QFib' (H : RigidHyp Yf E) (b : Bse E) : IsGeneratedBy tests.{u} (QFib Yf b) :=
  haveI := cg_QFib (Yf := Yf) (H.wh (zero n)) b
  isGeneratedBy_of_uCompactlyGeneratedSpace.{u} _

variable (p) in
/-- **`ρ_b ∘ α_p` is the finite product of the coordinate maps**, through `gkHomeo` and `qbHomeo`. -/
theorem rho_alpha_eq_prod (g : GK Yf) :
    qbHomeo b (WithGeneratedByTopology.equiv.symm (rhoB H b (alphaP H p g))) = prodφ p (gkHomeo g) := by
  apply WithGeneratedByTopology.equiv.injective
  funext i
  apply Subtype.ext; apply Subtype.ext
  apply ContinuousMapGeneratedBy.ext
  funext y
  apply Subtype.ext
  exact fSing_alpha H p g i y

variable (H b) in
/-- **`rigid-fiber-orbit-weak-equivalences`**, by the retained route: `P_b` is nonempty
(degree-zero lifting of `ρ_b`), every orbit map `α_p` is weak — `ρ_b ∘ α_p` is the finite product of the coordinate
homotopy equivalences `g ↦ pᵢ ∘ g` (`rho_alpha_eq_prod`, `orbitFactorHE`), finite products of weak maps are weak,
`ρ_b` is weak, and two-out-of-three — and `α_p (h g) = h · α_p g`. -/
theorem rigid_fiber_orbit_weak_equivalences :
    Nonempty (PFib H b) ∧ ∀ p : PFib H b, IsCubicalWeakEquivalence (alphaP H p) ∧
      ∀ h g : GK Yf, (alphaP H p (h * g)).1 = actP h (alphaP H p g).1 := by
  refine ⟨nonempty_PFib H b, fun p => ⟨?_, alphaP_mul H p⟩⟩
  have hs := fun i => sP_ptd H p i
  choose hs0 w hw0 h1 h2 using hs
  have hw : ∀ i, IsPtdHE (w i) (secF E (sing i) b) (Yf.y₀ i) := fun i => ⟨hw0 i, sP H p i, hs0 i, h2 i, h1 i⟩
  have hφ : ∀ i, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (φK p i) := fun i =>
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv
      (orbitFactorHE (p := p) (i := i) (w i) (hw i) (h1 i).some (h2 i).some)
  have hprod : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (prodφ p) :=
    (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph _).comp
      (StableAdams.SimplicialSpaceRealization.isWeak_kifyMap_piMap.{u} (fun i => φK p i) hφ)
  have := cg_QFib' H b
  let hQ : QFib Yf b ≃ₜ kify.{u} (QFib Yf b) := (IsGeneratedBy.homeomorph (X := tests.{u}) (Y := QFib Yf b)).symm
  let qC : C(kify.{u} (QFib Yf b), kify.{u} (∀ i, QMap Yf E b i)) := ⟨qbHomeo b, (qbHomeo b).continuous⟩
  let hC : C(QFib Yf b, kify.{u} (QFib Yf b)) := ⟨hQ, hQ.continuous⟩
  have hsq : (qC.comp (hC.comp (phiP p))) = (prodφ p).comp ((gkHomeo (Yf := Yf)) : C(GK Yf, kify.{u} (∀ i, hAutK Yf i))) := by
    ext g; exact rho_alpha_eq_prod p g
  have hcomp : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (qC.comp (hC.comp (phiP p))) := by
    rw [hsq]; exact hprod.comp (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph _)
  have hΦ : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (phiP (H := H) p) :=
    (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph hQ).of_comp_left
      ((StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph (qbHomeo b)).of_comp_left hcomp)
  have hρ : IsCubicalWeakEquivalence (rhoB H b) :=
    ((hasRLPSet_cubeBoundary_iff _).1 (rhoFib_hasRLPSet H b)).2
  exact cweak_of_comp_left hρ ((StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical _).1 hΦ)

end StableAdams.ConnectiveComplexKTheory.Principalization
