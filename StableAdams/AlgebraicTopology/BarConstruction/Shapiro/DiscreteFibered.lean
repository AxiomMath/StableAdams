module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Discrete
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Discrete Shapiro over a transitive set

Let a group `Γ` act on the right of sets `M` and `O`, let `ψ : M → O` be equivariant, and suppose
`Γ` acts transitively on `O`, with a section `s : O → Γ` of the orbit map of `o₀` (`o₀ · s o = o`,
`s o₀ = 1`) and stabilizer `Λ` of `o₀`.  The fibre `M₀ = ψ⁻¹(o₀)` is a `Λ`-set, and the inclusion
`barSet (Λ on M₀) ⟶ barSet ρ` has a simplicial retraction, through which the identity factors up to
simplicial homotopy (`fibShapiro_isIso_homologyMap`).  The case `M = O` is `shapiro_isIso_homologyMap`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory

open Bar

variable {M O Γ : Type} [Group Γ] (ρ : RightAction M Γ) (ρO : RightAction O Γ) (ψ : M → O)
  (hψ : ∀ m g, ψ (ρ.act m g) = ρO.act (ψ m) g) (o₀ : O) (Λ : Subgroup Γ)
  (hstab : ∀ γ, ρO.act o₀ γ = o₀ ↔ γ ∈ Λ)
  (s : O → Γ) (hs : ∀ o, ρO.act o₀ (s o) = o) (hs0 : s o₀ = 1)

/-- The fibre `M₀ = ψ⁻¹(o₀)`. -/
abbrev FibreSet : Type := {m : M // ψ m = o₀}

include hψ hstab in
theorem act_mem_fibre (m : FibreSet ψ o₀) (l : Λ) : ψ (ρ.act m.1 l) = o₀ := by
  rw [hψ, m.2, (hstab _).2 l.2]

/-- The action of the stabilizer on the fibre. -/
def fibAction : RightAction (FibreSet ψ o₀) Λ where
  act m l := ⟨ρ.act m.1 l, act_mem_fibre ρ ρO ψ hψ o₀ Λ hstab m l⟩
  act_one m := Subtype.ext (ρ.act_one _)
  act_mul m l l' := Subtype.ext (ρ.act_mul _ _ _)

/-- The inclusion `(m, k) ↦ (m, k)`. -/
def fibInclMap {n : ℕ} (p : FibreSet ψ o₀ × (Fin n → Λ)) : M × (Fin n → Γ) :=
  (p.1.1, fun i => (p.2 i : Γ))

theorem barMap_fibInclMap {n n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (p : FibreSet ψ o₀ × (Fin n → Λ)) :
    barMap ρ θ (fibInclMap ψ o₀ Λ p) =
      fibInclMap ψ o₀ Λ (barMap (fibAction ρ ρO ψ hψ o₀ Λ hstab) θ p) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change ρ.act p.1.1 (H (fun i => (p.2 i : Γ)) _) = ρ.act p.1.1 ((H p.2 _ : Λ) : Γ)
    rw [H_coe]
  · change (H (fun i => (p.2 i : Γ)) _)⁻¹ * H (fun i => (p.2 i : Γ)) _ =
      (((H p.2 _ : Λ))⁻¹ * (H p.2 _ : Λ) : Λ)
    rw [H_coe, H_coe]
    rfl

/-- The inclusion `barSet (Λ on M₀) ⟶ barSet ρ`. -/
def fsIncl : barSet (fibAction ρ ρO ψ hψ o₀ Λ hstab) ⟶ barSet ρ where
  app p := ↾fibInclMap ψ o₀ Λ
  naturality p p' θ := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact (barMap_fibInclMap ρ ρO ψ hψ o₀ Λ hstab θ.unop q).symm

include hs in
theorem act_inv_section' (o : O) : ρO.act o (s o)⁻¹ = o₀ := by
  have h := congrArg (fun z => ρO.act z (s o)⁻¹) (hs o)
  rw [← ρO.act_mul, mul_inv_cancel, ρO.act_one] at h
  exact h.symm

include hψ hstab hs in
theorem fkp_mem (m : M) (h : Γ) : s (ψ m) * h * (s (ψ (ρ.act m h)))⁻¹ ∈ Λ := by
  rw [← hstab, ρO.act_mul, ρO.act_mul, hs, hψ]
  exact act_inv_section' ρO o₀ s hs _

include hψ hs in
theorem fib_mem (m : M) : ψ (ρ.act m (s (ψ m))⁻¹) = o₀ := by
  rw [hψ]
  exact act_inv_section' ρO o₀ s hs _

/-- The partial products of the retraction. -/
def fkp {n : ℕ} (p : M × (Fin n → Γ)) (j : Fin (n + 1)) : Λ :=
  ⟨s (ψ p.1) * H p.2 j * (s (ψ (ρ.act p.1 (H p.2 j))))⁻¹, fkp_mem ρ ρO ψ hψ o₀ Λ hstab s hs _ _⟩

/-- The retraction `(m, g) ↦ (m · s(ψ m)⁻¹, (s(ψ mᵢ₋₁) gᵢ s(ψ mᵢ)⁻¹))`. -/
def fibRetrMap {n : ℕ} (p : M × (Fin n → Γ)) : FibreSet ψ o₀ × (Fin n → Λ) :=
  (⟨ρ.act p.1 (s (ψ p.1))⁻¹, fib_mem ρ ρO ψ hψ o₀ s hs p.1⟩,
    fun i => (fkp ρ ρO ψ hψ o₀ Λ hstab s hs p i.castSucc)⁻¹ * fkp ρ ρO ψ hψ o₀ Λ hstab s hs p i.succ)

theorem fkp_zero {n : ℕ} (p : M × (Fin n → Γ)) : fkp ρ ρO ψ hψ o₀ Λ hstab s hs p 0 = 1 := by
  apply Subtype.ext
  change s (ψ p.1) * H p.2 0 * (s (ψ (ρ.act p.1 (H p.2 0))))⁻¹ = 1
  rw [pprod_one', ρ.act_one, mul_one, mul_inv_cancel]

theorem H_fibRetrMap {n : ℕ} (p : M × (Fin n → Γ)) (j : Fin (n + 1)) :
    H (fibRetrMap ρ ρO ψ hψ o₀ Λ hstab s hs p).2 j = fkp ρ ρO ψ hψ o₀ Λ hstab s hs p j := by
  rw [fibRetrMap, pprod_telescope, fkp_zero, inv_one, one_mul]

theorem barMap_fibRetrMap {n n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (p : M × (Fin n → Γ)) :
    barMap (fibAction ρ ρO ψ hψ o₀ Λ hstab) θ (fibRetrMap ρ ρO ψ hψ o₀ Λ hstab s hs p) =
      fibRetrMap ρ ρO ψ hψ o₀ Λ hstab s hs (barMap ρ θ p) := by
  refine Prod.ext (Subtype.ext ?_) (labels_eq_of_H fun j => Subtype.ext ?_)
  · change ρ.act (ρ.act p.1 (s (ψ p.1))⁻¹)
        ((H (fibRetrMap ρ ρO ψ hψ o₀ Λ hstab s hs p).2 (θ.toOrderHom 0) : Λ) : Γ) =
      ρ.act (ρ.act p.1 (H p.2 (θ.toOrderHom 0))) (s (ψ (ρ.act p.1 (H p.2 (θ.toOrderHom 0)))))⁻¹
    rw [H_fibRetrMap]
    change ρ.act (ρ.act p.1 (s (ψ p.1))⁻¹) (s (ψ p.1) * H p.2 (θ.toOrderHom 0) *
      (s (ψ (ρ.act p.1 (H p.2 (θ.toOrderHom 0)))))⁻¹) = _
    rw [← ρ.act_mul, ← ρ.act_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  · rw [H_barMap, H_fibRetrMap, H_fibRetrMap, H_fibRetrMap]
    change ((s (ψ p.1) * H p.2 (θ.toOrderHom 0) * (s (ψ (ρ.act p.1 (H p.2 (θ.toOrderHom 0)))))⁻¹)⁻¹ *
        (s (ψ p.1) * H p.2 (θ.toOrderHom j) * (s (ψ (ρ.act p.1 (H p.2 (θ.toOrderHom j)))))⁻¹)) =
      s (ψ (ρ.act p.1 (H p.2 (θ.toOrderHom 0)))) * H (barMap ρ θ p).2 j *
        (s (ψ (ρ.act (ρ.act p.1 (H p.2 (θ.toOrderHom 0))) (H (barMap ρ θ p).2 j))))⁻¹
    rw [H_barMap, ← ρ.act_mul, mul_inv_cancel_left]
    group

/-- The retraction `barSet ρ ⟶ barSet (Λ on M₀)`. -/
def fibRetr : barSet ρ ⟶ barSet (fibAction ρ ρO ψ hψ o₀ Λ hstab) where
  app p := ↾fibRetrMap ρ ρO ψ hψ o₀ Λ hstab s hs
  naturality p p' θ := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact (barMap_fibRetrMap ρ ρO ψ hψ o₀ Λ hstab s hs θ.unop q).symm

include hs0 in
theorem fibIncl_fibRetr :
    fsIncl ρ ρO ψ hψ o₀ Λ hstab ≫ fibRetr ρ ρO ψ hψ o₀ Λ hstab s hs = 𝟙 _ := by
  refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun q => ?_)
  induction p using Opposite.rec with | op p =>
  obtain ⟨n⟩ := p
  have hm : ∀ j, ψ (ρ.act q.1.1 (H (fun i => (q.2 i : Γ)) j)) = o₀ := fun j => by
    rw [H_coe]
    exact act_mem_fibre ρ ρO ψ hψ o₀ Λ hstab q.1 _
  refine Prod.ext (Subtype.ext ?_) (labels_eq_of_H (n := n) fun j => ?_)
  · change ρ.act q.1.1 (s (ψ q.1.1))⁻¹ = q.1.1
    rw [q.1.2, hs0, inv_one, ρ.act_one]
  · change H (fibRetrMap ρ ρO ψ hψ o₀ Λ hstab s hs (fibInclMap ψ o₀ Λ q)).2 j = H q.2 j
    rw [H_fibRetrMap]
    apply Subtype.ext
    change s (ψ q.1.1) * H (fun i => (q.2 i : Γ)) j *
      (s (ψ (ρ.act q.1.1 (H (fun i => (q.2 i : Γ)) j))))⁻¹ = _
    rw [hm j, q.1.2, hs0, one_mul, inv_one, mul_one, H_coe]

include hs in
theorem frame_shFrame_one_fib {n : ℕ} (q : M × (Fin n → Γ)) (ε : (Δ[1] : SSet.{0}) _⦋n⦌)
    (h1 : ∀ j, ε j = 1) :
    frame ρ q.1 (shFrame ρ (s ∘ ψ) q ε) =
      fibInclMap ψ o₀ Λ (fibRetrMap ρ ρO ψ hψ o₀ Λ hstab s hs q) := by
  have hf : ∀ j, shFrame ρ (s ∘ ψ) q ε j = H q.2 j * (s (ψ (ρ.act q.1 (H q.2 j))))⁻¹ := fun j => by
    unfold shFrame
    rw [ite_eq_left (h1 j)]
    rfl
  refine Prod.ext ?_ (labels_eq_of_H fun j => ?_)
  · change ρ.act q.1 (shFrame ρ (s ∘ ψ) q ε 0) = ρ.act q.1 (s (ψ q.1))⁻¹
    rw [hf, pprod_one', ρ.act_one, one_mul]
  · rw [H_frame]
    change _ = H (fun i => ((fibRetrMap ρ ρO ψ hψ o₀ Λ hstab s hs q).2 i : Γ)) j
    rw [H_coe, H_fibRetrMap]
    change _ = s (ψ q.1) * H q.2 j * (s (ψ (ρ.act q.1 (H q.2 j))))⁻¹
    rw [hf, hf, pprod_one', ρ.act_one, one_mul, inv_inv, mul_assoc]

include hs in
theorem shHomotopyMap_ι₁_fib :
    SSet.ι₁ ≫ shHomotopyMap ρ (s ∘ ψ) =
      fibRetr ρ ρO ψ hψ o₀ Λ hstab s hs ≫ fsIncl ρ ρO ψ hψ o₀ Λ hstab := by
  refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun q => ?_)
  induction p using Opposite.rec with | op p =>
  obtain ⟨n⟩ := p
  exact frame_shFrame_one_fib ρ ρO ψ hψ o₀ Λ hstab s hs (n := n) q _
    (fun j => SSet.ι₁_app_snd_apply q j)

/-- The simplicial homotopy `𝟙 ≃ retr ≫ incl`. -/
def fibShHomotopy : SSet.Homotopy (𝟙 (barSet ρ))
    (fibRetr ρ ρO ψ hψ o₀ Λ hstab s hs ≫ fsIncl ρ ρO ψ hψ o₀ Λ hstab) where
  h := shHomotopyMap ρ (s ∘ ψ)
  h₀ := shHomotopyMap_ι₀ ρ (s ∘ ψ)
  h₁ := shHomotopyMap_ι₁_fib ρ ρO ψ hψ o₀ Λ hstab s hs
  rel := by
    ext _ ⟨⟨_, ⟨⟩⟩, _⟩

include hs hs0 in
/-- **Discrete Shapiro over a transitive set.** -/
theorem fibShapiro_isIso_homologyMap {C : Type*} [Category* C] [Preadditive C] [HasCoproducts C]
    [CategoryWithHomology C] (R : C) (n : ℕ) :
    IsIso (SSet.homologyMap (fsIncl ρ ρO ψ hψ o₀ Λ hstab) R n) := by
  refine ⟨SSet.homologyMap (fibRetr ρ ρO ψ hψ o₀ Λ hstab s hs) R n, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp, fibIncl_fibRetr ρ ρO ψ hψ o₀ Λ hstab s hs hs0,
      SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp,
      ← SSet.Homotopy.congr_homologyMap (fibShHomotopy ρ ρO ψ hψ o₀ Λ hstab s hs) R n,
      SSet.homologyMap_id]

end StableAdams.ConnectiveComplexKTheory
