module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.SingletonTuplesFibration
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.Preimage
public import StableAdams.Topology.Category.CGWH.MappingSpace.CompactParameter
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidContinuity
public import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The equivalence subspaces are Serre over `B`

* `weak_to_ptd_sing`: pointed Whitehead for singleton maps `Yᵢ → E_{i, b}`.
* **`QSet_path_saturated`**: a path in `Nat_k(F, K)` starting in `Q` stays in `Q`, by the retained route:
  `fibreFamily_weak` (pullback along the base path, weak endpoint-fibre inclusions over `I`, the homotopy
  `y ↦ (τt, f_{τt}(y))`, homotopy invariance and two-out-of-three) and pointed Whitehead; `Q` is a union of path
  components. `isSerreFibration_bQ` uses it.
* `bQ`, **`isSerreFibration_bQ`**: `Q → B` is Serre (lift in `Nat_k(F, K)`, the lift stays in `Q`).
* `rhoP : P → Q`, **`rhoP_hasRLPSet`**: trivial Serre (pullback of `ρ` along `Q ⊆ Nat_k(F, K)`, since
  `P = ρ⁻¹ Q`); `bP_eq`: `P → B` factors as `P → Q → B`; **`isSerreFibration_bP`**.
* `fiber_restrict_hasRLPSet`: hence every `ρ_b : P_b → Q_b` is trivial Serre.
* **`nonempty_QFib`**, **`nonempty_PFib`**: `Q_b` and `P_b` are nonempty for every `b` (from the given
  pointed fibre types; no continuous choice in `b` is made).
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

theorem IsPtdHE.symm' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {x₀ : X}
    {y₀ : Y} (hf : IsPtdHE f x₀ y₀) : ∃ g : C(Y, X), IsPtdHE g y₀ x₀ := by
  obtain ⟨hf0, g, hg0, h1, h2⟩ := hf
  exact ⟨g, hg0, f, hf0, h2, h1⟩

/-- **Pointed Whitehead for singleton maps.** -/
theorem weak_to_ptd_sing (H : RigidHyp Yf E) (i : Fin n) {b : Bse E} (f : C(Yf.Y i, Fib E (sing i) b))
    (hf0 : f (Yf.y₀ i) = secF E (sing i) b) (hf : IsCubicalWeakEquivalence f) :
    IsPtdHE f (Yf.y₀ i) (secF E (sing i) b) := by
  obtain ⟨v, hv⟩ := H.fibType (sing i) b
  obtain ⟨w, hw⟩ := (isPtdHE_ins (Yf := Yf) i).symm'
  exact pointed_cw_type_weak_maps_are_equivalences (Yf.y₀ i) (Yf.pt i) (Yf.hpt i) (Yf.y₀ i) (Yf.pt i)
    (Yf.hpt i) (secF E (sing i) b) (w.comp v) (hv.comp hw) f hf0 hf

/-! ### Path saturation -/

/-- **A path in `Nat_k(F, K)` starting in `Q` stays in `Q`.** -/
theorem QSet_path_saturated (H : RigidHyp Yf E) (L : C(I, NE Yf (Kfun E))) (h0 : nat (L 0) ∈ QSet Yf E)
    (t : I) : nat (L t) ∈ QSet Yf E := by
  intro i
  let β : C(I, Bse E) := (bNK Yf E).comp L
  let F : C(Yf.Y i × I, E.obj (sing i)) := jointOf ((fSingK i).comp L)
  have hF : ∀ q : Yf.Y i × I, pr E (sing i) (F q) = β q.2 := fun q =>
    (toTup (nat (L q.2))).2.1 i q.1
  have hfam : ∀ s : I, famAt β F hF s = fSingF (nat (L s)) i := fun s => rfl
  have hw0 : IsCubicalWeakEquivalence (famAt β F hF 0) := by
    rw [hfam]; exact (h0 i).isCubicalWeakEquivalence
  have hwt := fibreFamily_weak (H.ser (sing i)) β F hF hw0 t
  rw [hfam] at hwt
  exact weak_to_ptd_sing H i _ (fSingF_y₀ _ i) hwt

/-! ### `Q → B` -/

variable (Yf E) in
/-- The inclusion `Q → Nat_k(F, K)`. -/
def QtoNK : C(QK Yf E, NE Yf (Kfun E)) :=
  ⟨fun q => WithGeneratedByTopology.equiv.symm (WithGeneratedByTopology.equiv q).1,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
      (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)⟩

variable (Yf E) in
/-- The projection `Q → B`. -/
def bQ : C(QK Yf E, Bse E) := (bNK Yf E).comp (QtoNK Yf E)

/-- Corestriction of a compact family into a `k`-subspace. -/
def coKify {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {X : Type u} [TopologicalSpace X]
    {A : Set X} (L : C(K, kify.{u} X)) (hL : ∀ k, WithGeneratedByTopology.equiv (L k) ∈ A) :
    C(K, kify.{u} A) :=
  ⟨fun k => WithGeneratedByTopology.equiv.symm ⟨WithGeneratedByTopology.equiv (L k), hL k⟩,
    (StableAdams.ArithmeticFractureSquare.Serre.continuous_kify_iff _).2 ((WithGeneratedByTopology.continuous_equiv.comp
      L.continuous).subtype_mk _)⟩

/-- **`Q → B` is an ordinary Serre fibration.** -/
theorem isSerreFibration_bQ (H : RigidHyp Yf E) : IsSerreFibration (bQ Yf E) := by
  intro m g H' hH
  obtain ⟨L, hL0, hpL⟩ := isSerreFibration_bNK H.ser m ((QtoNK Yf E).comp g) H' hH
  have hmem : ∀ k : Cube m × I, WithGeneratedByTopology.equiv (L k) ∈ QSet Yf E := by
    intro k
    have := QSet_path_saturated H ⟨fun t => L (k.1, t), by fun_prop⟩
      (by show nat (L (k.1, 0)) ∈ _; rw [hL0]; exact (WithGeneratedByTopology.equiv (g k.1)).2) k.2
    exact this
  refine ⟨coKify L hmem, fun x => ?_, ?_⟩
  · apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := QSet Yf E)).injective
    apply Subtype.ext
    show WithGeneratedByTopology.equiv (L (x, 0)) = _
    rw [hL0 x]; rfl
  · ext k; exact DFunLike.congr_fun hpL k

/-! ### `ρ : P → Q` -/

/-- **`ρ` restricted to `P → Q`.** -/
def rhoP (H : RigidHyp Yf E) : C(PE Yf E, QK Yf E) :=
  ⟨fun p => WithGeneratedByTopology.equiv.symm ⟨rhoSet (WithGeneratedByTopology.equiv p).1,
      (mem_PSet_iff H _).1 (WithGeneratedByTopology.equiv p).2⟩,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (Continuous.subtype_mk
      ((WithGeneratedByTopology.continuous_equiv.comp ((rhoK Yf E).continuous.comp
        (PtoNE Yf E).continuous)).congr fun p => rfl) _)⟩

/-- **`ρ : P → Q` is a trivial Serre fibration.** -/
theorem rhoP_hasRLPSet (H : RigidHyp Yf E) (m : ℕ) : HasRLPSet (cubeBoundary m) (rhoP H) := by
  intro g h hgh
  obtain ⟨l, hl, hpl⟩ := rho_trivial H m ((PtoNE Yf E).comp g) ((QtoNK Yf E).comp h) fun s => by
    show WithGeneratedByTopology.equiv.symm (WithGeneratedByTopology.equiv (h s)).1 = _
    rw [hgh s]; rfl
  have hmem : ∀ t, WithGeneratedByTopology.equiv (l t) ∈ PSet Yf E := fun t => by
    rw [mem_PSet_iff H]
    have : rhoSet (nat (l t)) = (WithGeneratedByTopology.equiv (h t)).1 :=
      congrArg nat (DFunLike.congr_fun hpl t)
    show rhoSet (nat (l t)) ∈ _
    rw [this]; exact (WithGeneratedByTopology.equiv (h t)).2
  refine ⟨coKify l hmem, fun s => ?_, ?_⟩
  · apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := PSet Yf E)).injective
    apply Subtype.ext
    show WithGeneratedByTopology.equiv (l s) = _
    rw [hl s]; rfl
  · ext t
    apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := QSet Yf E)).injective
    apply Subtype.ext
    exact congrArg nat (DFunLike.congr_fun hpl t)

theorem bP_eq (H : RigidHyp Yf E) : (bQ Yf E).comp (rhoP H) = bP Yf E := by
  ext p; exact bK_rhoSet _

/-- Composites of Serre fibrations are Serre fibrations. -/
theorem isSerreFibration_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : C(X, Y)} {q : C(Y, Z)} (hp : IsSerreFibration p) (hq : IsSerreFibration q) :
    IsSerreFibration (q.comp p) := by
  intro m g H hH
  obtain ⟨L₁, hL₁0, hqL₁⟩ := hq m (p.comp g) H hH
  obtain ⟨L₂, hL₂0, hpL₂⟩ := hp m g L₁ fun x => hL₁0 x
  exact ⟨L₂, hL₂0, by rw [ContinuousMap.comp_assoc, hpL₂, hqL₁]⟩

/-- **`P → B` is an ordinary Serre fibration.** -/
theorem isSerreFibration_bP (H : RigidHyp Yf E) : IsSerreFibration (bP Yf E) := by
  rw [← bP_eq H]
  exact isSerreFibration_comp ((hasRLPSet_cubeBoundary_iff _).1 (rhoP_hasRLPSet H)).1
    (isSerreFibration_bQ H)

/-! ### Fibres -/

/-- The restriction of a map over `Z` to strict fibres. -/
def fibRestr {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : C(X, Y)) (q : C(Y, Z)) (z : Z) : C(fiber (q.comp p) z, fiber q z) :=
  ⟨fun x => ⟨p x.1, x.2⟩, by fun_prop⟩

/-- **Fibre restrictions inherit disk-boundary lifting.** -/
theorem fiber_restrict_hasRLPSet {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : C(X, Y)} (q : C(Y, Z)) {K : Type*} [TopologicalSpace K] {S : Set K}
    (hp : HasRLPSet S p) (z : Z) : HasRLPSet S (fibRestr p q z) := by
  intro g h hgh
  obtain ⟨l, hl, hpl⟩ := hp ⟨fun s => (g s).1, by fun_prop⟩ ⟨fun k => (h k).1, by fun_prop⟩
    fun s => congrArg Subtype.val (hgh s)
  have hmem : ∀ k, (q.comp p) (l k) = z := fun k => by
    show q (p (l k)) = z
    rw [show p (l k) = (h k).1 from DFunLike.congr_fun hpl k]; exact (h k).2
  refine ⟨⟨fun k => ⟨l k, hmem k⟩, l.continuous.subtype_mk _⟩, fun s => Subtype.ext (hl s), ?_⟩
  ext k; exact DFunLike.congr_fun hpl k

/-- **Every `ρ_b : P_b → Q_b` is trivial Serre.** -/
theorem rhoFib_hasRLPSet (H : RigidHyp Yf E) (b : Bse E) (m : ℕ) :
    HasRLPSet (cubeBoundary m) (fibRestr (rhoP H) (bQ Yf E) b) :=
  fiber_restrict_hasRLPSet _ (rhoP_hasRLPSet H m) b

/-! ### Nonempty fibres -/

/-- **Every `Q_b` is nonempty.** -/
theorem nonempty_QFib (H : RigidHyp Yf E) (b : Bse E) : Nonempty (fiber (bQ Yf E) b) := by
  have hc : ∀ i : Fin n, ∃ f : C(Yf.Y i, Fib E (sing i) b), IsPtdHE f (Yf.y₀ i) (secF E (sing i) b) := by
    intro i
    obtain ⟨v, hv⟩ := H.fibType (sing i) b
    obtain ⟨w, hw⟩ := hv.symm'
    exact ⟨w.comp (insHomeo Yf i : C(Yf.Y i, Fobj Yf (sing i))), (isPtdHE_ins i).comp hw⟩
  choose f hf using hc
  let z : TupSet Yf E := ⟨(b, fun i => ⟨fun y => (f i y).1,
      (continuous_subtype_val.comp (f i).continuous).continuousGeneratedBy⟩),
    fun i y => (f i y).2, fun i => congrArg Subtype.val (hf i).1⟩
  have hq : ofTup z ∈ QSet Yf E := by
    intro i
    refine isPtdHE_fib_congr _ (sing i) rfl (f i) _ (fun y => ?_) (hf i)
    show (f i y).1 = (f i (coord Yf (ins Yf i y) (ci i))).1
    rw [coord_ins_ci]
  exact ⟨⟨WithGeneratedByTopology.equiv.symm ⟨ofTup z, hq⟩, rfl⟩⟩

/-- **Every `P_b` is nonempty** (degree-zero lifting along `ρ_b`). -/
theorem nonempty_PFib (H : RigidHyp Yf E) (b : Bse E) : Nonempty (fiber ((bQ Yf E).comp (rhoP H)) b) := by
  obtain ⟨q⟩ := nonempty_QFib H b
  have hl := rhoFib_hasRLPSet H b 0
  have h0 : IsEmpty (cubeBoundary 0) := inferInstance
  obtain ⟨l, -, -⟩ := hl ⟨fun s => isEmptyElim s, continuous_of_const fun s => isEmptyElim s⟩
    (ContinuousMap.const _ q) fun s => isEmptyElim s
  exact ⟨l (fun i => i.elim0)⟩

end StableAdams.ConnectiveComplexKTheory.Principalization
