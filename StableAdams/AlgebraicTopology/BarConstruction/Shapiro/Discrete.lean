module

public import Aesop.BuiltinRules
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ActionNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bar construction of a discrete group acting on a set, and discrete Shapiro

For a group `Γ` acting on the right on a set `M`, `barSet ρ` is the simplicial set with
`p`-simplices `M × Γᵖ`, the simplicial operators acting by `θ^*(x, g) = (x · H_{θ 0},
H_{θ i}⁻¹ H_{θ (i+1)})` in terms of the partial products `H` of `g` (the nerve of the action
groupoid).  If `Γ` acts transitively with stabilizer `Λ` of a point `x₀`, the inclusion
`barSet (Λ on a point) ⟶ barSet ρ`, `(k) ↦ (x₀, k)`, has a simplicial retraction and is
simplicially homotopic to the identity after composing with it (`shapiro_isIso_homologyMap`):
it induces isomorphisms on homology.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory

variable {M Γ : Type} [Group Γ] (ρ : RightAction M Γ)

namespace Bar

/-- Partial products `g₁ ⋯ gᵢ` in a group without topology. -/
def H {n : ℕ} (g : Fin n → Γ) (i : Fin (n + 1)) : Γ :=
  (List.ofFn fun j : Fin i => g ⟨j, by omega⟩).prod

theorem pprod_one' {n : ℕ} (g : Fin n → Γ) : H g 0 = 1 := by
  simp [H]

theorem H_succ {n : ℕ} (g : Fin n → Γ) (i : Fin n) : H g i.succ = H g i.castSucc * g i := by
  simp only [H, Fin.val_succ, Fin.val_castSucc]
  rw [List.ofFn_succ', List.prod_concat]
  rfl

theorem pprod_telescope {m : ℕ} (K : Fin (m + 1) → Γ) :
    ∀ k : Fin (m + 1), H (fun i : Fin m => (K i.castSucc)⁻¹ * K i.succ) k = (K 0)⁻¹ * K k := by
  refine Fin.induction ?_ (fun k ih => ?_)
  · rw [pprod_one', inv_mul_cancel]
  · rw [H_succ, ih, mul_assoc, mul_inv_cancel_left]

end Bar

open Bar

/-- The simplicial operator on `M × Γᵖ`. -/
def barMap {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (p : M × (Fin m → Γ)) : M × (Fin m' → Γ) :=
  (ρ.act p.1 (H p.2 (θ.toOrderHom 0)),
    fun i => (H p.2 (θ.toOrderHom i.castSucc))⁻¹ * H p.2 (θ.toOrderHom i.succ))

theorem H_barMap {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (p : M × (Fin m → Γ)) (j : Fin (m' + 1)) :
    H (barMap ρ θ p).2 j = (H p.2 (θ.toOrderHom 0))⁻¹ * H p.2 (θ.toOrderHom j) :=
  pprod_telescope (fun i => H p.2 (θ.toOrderHom i)) j

theorem labels_eq_of_H {n : ℕ} {g g' : Fin n → Γ} (h : ∀ j, H g j = H g' j) : g = g' := by
  funext i
  have h1 := h i.succ
  have h0 := h i.castSucc
  rw [H_succ, H_succ, h0] at h1
  exact mul_left_cancel h1

theorem barMap_id {m : ℕ} (p : M × (Fin m → Γ)) : barMap ρ (𝟙 ⦋m⦌) p = p := by
  refine Prod.ext ?_ (labels_eq_of_H fun j => ?_)
  · change ρ.act p.1 (H p.2 0) = p.1
    rw [pprod_one', ρ.act_one]
  · rw [H_barMap]
    change (H p.2 0)⁻¹ * H p.2 j = _
    rw [pprod_one', inv_one, one_mul]

theorem barMap_comp {m m' m'' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (θ' : ⦋m''⦌ ⟶ ⦋m'⦌)
    (p : M × (Fin m → Γ)) : barMap ρ (θ' ≫ θ) p = barMap ρ θ' (barMap ρ θ p) := by
  refine Prod.ext ?_ (labels_eq_of_H fun j => ?_)
  · change ρ.act p.1 (H p.2 (θ.toOrderHom (θ'.toOrderHom 0))) =
      ρ.act (ρ.act p.1 (H p.2 (θ.toOrderHom 0))) (H (barMap ρ θ p).2 (θ'.toOrderHom 0))
    rw [← ρ.act_mul, H_barMap, mul_inv_cancel_left]
  · rw [H_barMap, H_barMap, H_barMap, H_barMap]
    change (H p.2 (θ.toOrderHom (θ'.toOrderHom 0)))⁻¹ * H p.2 (θ.toOrderHom (θ'.toOrderHom j)) =
      ((H p.2 (θ.toOrderHom 0))⁻¹ * H p.2 (θ.toOrderHom (θ'.toOrderHom 0)))⁻¹ *
      ((H p.2 (θ.toOrderHom 0))⁻¹ * H p.2 (θ.toOrderHom (θ'.toOrderHom j)))
    group

/-- **The bar construction** of a right action of a discrete group. -/
def barSet : SSet.{0} where
  obj p := M × (Fin p.unop.len → Γ)
  map θ := ↾barMap ρ θ.unop
  map_id p := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact barMap_id ρ q
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact barMap_comp ρ θ.unop θ'.unop q

theorem barSet_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (p : (barSet ρ) _⦋m⦌) :
    (barSet ρ).map θ.op p = barMap ρ θ p := rfl

/-- The simplex with first vertex `x · e₀` and partial products `e₀⁻¹ e_j`. -/
def frame {m : ℕ} (x : M) (e : Fin (m + 1) → Γ) : M × (Fin m → Γ) :=
  (ρ.act x (e 0), fun i => (e i.castSucc)⁻¹ * e i.succ)

theorem H_frame {m : ℕ} (x : M) (e : Fin (m + 1) → Γ) (j : Fin (m + 1)) :
    H (frame ρ x e).2 j = (e 0)⁻¹ * e j :=
  pprod_telescope e j

theorem barMap_frame {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (x : M) (e : Fin (m + 1) → Γ) :
    barMap ρ θ (frame ρ x e) = frame ρ x (e ∘ θ.toOrderHom) := by
  refine Prod.ext ?_ (labels_eq_of_H fun j => ?_)
  · change ρ.act (ρ.act x (e 0)) (H (frame ρ x e).2 (θ.toOrderHom 0)) = ρ.act x (e (θ.toOrderHom 0))
    rw [H_frame, ← ρ.act_mul, mul_inv_cancel_left]
  · rw [H_barMap, H_frame, H_frame, H_frame]
    change _ = (e (θ.toOrderHom 0))⁻¹ * e (θ.toOrderHom j)
    group

theorem frame_H {m : ℕ} (p : M × (Fin m → Γ)) : frame ρ p.1 (H p.2) = p := by
  refine Prod.ext ?_ (labels_eq_of_H fun j => ?_)
  · change ρ.act p.1 (H p.2 0) = p.1
    rw [pprod_one', ρ.act_one]
  · rw [H_frame, pprod_one', inv_one, one_mul]

theorem frame_act {m : ℕ} (x : M) (c : Γ) (e : Fin (m + 1) → Γ) :
    frame ρ (ρ.act x c) e = frame ρ x fun j => c * e j := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change ρ.act (ρ.act x c) (e 0) = ρ.act x (c * e 0)
    rw [ρ.act_mul]
  · change (e i.castSucc)⁻¹ * e i.succ = (c * e i.castSucc)⁻¹ * (c * e i.succ)
    group

section Shapiro

variable (x₀ : M) (Λ : Subgroup Γ) (hstab : ∀ γ, ρ.act x₀ γ = x₀ ↔ γ ∈ Λ)
  (s : M → Γ) (hs : ∀ m, ρ.act x₀ (s m) = m) (hs0 : s x₀ = 1)

/-- The trivial action of `Λ` on a point. -/
def ptAction (Λ : Type) [Group Λ] : RightAction PUnit.{1} Λ where
  act _ _ := PUnit.unit
  act_one _ := rfl
  act_mul _ _ _ := rfl

theorem H_coe {n : ℕ} (k : Fin n → Λ) (j : Fin (n + 1)) :
    H (fun i => (k i : Γ)) j = ((H k j : Λ) : Γ) := by
  induction j using Fin.induction with
  | zero => rw [pprod_one', pprod_one']; rfl
  | succ i ih => rw [H_succ, H_succ, Subgroup.coe_mul, ih]

include hstab in
theorem act_H_mem {n : ℕ} (k : Fin n → Λ) (j : Fin (n + 1)) :
    ρ.act x₀ (H (fun i => (k i : Γ)) j) = x₀ := by
  rw [hstab, H_coe]
  exact (H k j).2

/-- The inclusion `(k) ↦ (x₀, k)`. -/
def shInclMap {m : ℕ} (p : PUnit.{1} × (Fin m → Λ)) : M × (Fin m → Γ) :=
  (x₀, fun i => (p.2 i : Γ))

include hstab in
theorem barMap_shInclMap {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (p : PUnit.{1} × (Fin m → Λ)) :
    barMap ρ θ (shInclMap x₀ Λ p) = shInclMap x₀ Λ (barMap (ptAction Λ) θ p) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · exact act_H_mem ρ x₀ Λ hstab p.2 _
  · change (H (fun i => (p.2 i : Γ)) _)⁻¹ * H (fun i => (p.2 i : Γ)) _ =
      (((H p.2 _ : Λ))⁻¹ * (H p.2 _ : Λ) : Λ)
    rw [H_coe, H_coe]
    rfl

/-- The inclusion `barSet (Λ on a point) ⟶ barSet ρ`. -/
def shIncl : barSet (ptAction Λ) ⟶ barSet ρ where
  app p := ↾shInclMap x₀ Λ
  naturality p p' θ := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact (barMap_shInclMap ρ x₀ Λ hstab θ.unop q).symm

include hs in
theorem act_inv_section (y : M) : ρ.act y (s y)⁻¹ = x₀ := by
  have h := congrArg (fun z => ρ.act z (s y)⁻¹) (hs y)
  rw [← ρ.act_mul, mul_inv_cancel, ρ.act_one] at h
  exact h.symm

include hstab hs in
theorem kp_mem (m : M) (h : Γ) : s m * h * (s (ρ.act m h))⁻¹ ∈ Λ := by
  rw [← hstab, ρ.act_mul, ρ.act_mul, hs]
  exact act_inv_section ρ x₀ s hs _

/-- The partial products of the retraction. -/
def kp {m : ℕ} (p : M × (Fin m → Γ)) (j : Fin (m + 1)) : Λ :=
  ⟨s p.1 * H p.2 j * (s (ρ.act p.1 (H p.2 j)))⁻¹, kp_mem ρ x₀ Λ hstab s hs _ _⟩

/-- The retraction `(m, g) ↦ (s(m_{i-1}) gᵢ s(mᵢ)⁻¹)`. -/
def shRetrMap {m : ℕ} (p : M × (Fin m → Γ)) : PUnit.{1} × (Fin m → Λ) :=
  (PUnit.unit, fun i => (kp ρ x₀ Λ hstab s hs p i.castSucc)⁻¹ * kp ρ x₀ Λ hstab s hs p i.succ)

theorem kp_zero {m : ℕ} (p : M × (Fin m → Γ)) : kp ρ x₀ Λ hstab s hs p 0 = 1 := by
  apply Subtype.ext
  change s p.1 * H p.2 0 * (s (ρ.act p.1 (H p.2 0)))⁻¹ = 1
  rw [pprod_one', ρ.act_one, mul_one, mul_inv_cancel]

theorem H_shRetrMap {m : ℕ} (p : M × (Fin m → Γ)) (j : Fin (m + 1)) :
    H (shRetrMap ρ x₀ Λ hstab s hs p).2 j = kp ρ x₀ Λ hstab s hs p j := by
  rw [shRetrMap, pprod_telescope, kp_zero, inv_one, one_mul]

theorem barMap_shRetrMap {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (p : M × (Fin m → Γ)) :
    barMap (ptAction Λ) θ (shRetrMap ρ x₀ Λ hstab s hs p) =
      shRetrMap ρ x₀ Λ hstab s hs (barMap ρ θ p) := by
  refine Prod.ext rfl (labels_eq_of_H fun j => Subtype.ext ?_)
  rw [H_barMap, H_shRetrMap, H_shRetrMap, H_shRetrMap]
  change ((s p.1 * H p.2 (θ.toOrderHom 0) * (s (ρ.act p.1 (H p.2 (θ.toOrderHom 0))))⁻¹)⁻¹ *
      (s p.1 * H p.2 (θ.toOrderHom j) * (s (ρ.act p.1 (H p.2 (θ.toOrderHom j))))⁻¹)) =
    s (ρ.act p.1 (H p.2 (θ.toOrderHom 0))) * H (barMap ρ θ p).2 j *
      (s (ρ.act (ρ.act p.1 (H p.2 (θ.toOrderHom 0))) (H (barMap ρ θ p).2 j)))⁻¹
  rw [H_barMap, ← ρ.act_mul, mul_inv_cancel_left]
  group

/-- The retraction `barSet ρ ⟶ barSet (Λ on a point)`. -/
def shRetr : barSet ρ ⟶ barSet (ptAction Λ) where
  app p := ↾shRetrMap ρ x₀ Λ hstab s hs
  naturality p p' θ := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact (barMap_shRetrMap ρ x₀ Λ hstab s hs θ.unop q).symm

include hs0 in
theorem shIncl_shRetr : shIncl ρ x₀ Λ hstab ≫ shRetr ρ x₀ Λ hstab s hs = 𝟙 _ := by
  refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun q => ?_)
  induction p using Opposite.rec with | op p =>
  obtain ⟨n⟩ := p
  refine Prod.ext rfl (labels_eq_of_H (n := n) fun j => ?_)
  change H (shRetrMap ρ x₀ Λ hstab s hs (shInclMap x₀ Λ q)).2 j = H q.2 j
  rw [H_shRetrMap]
  apply Subtype.ext
  change s x₀ * H (fun i => (q.2 i : Γ)) j * (s (ρ.act x₀ (H (fun i => (q.2 i : Γ)) j)))⁻¹ = _
  rw [act_H_mem ρ x₀ Λ hstab q.2 j, hs0, one_mul, inv_one, mul_one, H_coe]

/-- The frame of the homotopy: `e_j = H_j` on the `0`-side, `H_j s(mH_j)⁻¹` on the `1`-side. -/
def shFrame {m : ℕ} (p : M × (Fin m → Γ)) (ε : (Δ[1] : SSet.{0}) _⦋m⦌) (j : Fin (m + 1)) : Γ :=
  H p.2 j * (if ε j = 1 then (s (ρ.act p.1 (H p.2 j)))⁻¹ else 1)

theorem shFrame_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (p : M × (Fin m → Γ))
    (ε : (Δ[1] : SSet.{0}) _⦋m⦌) (j : Fin (m' + 1)) :
    shFrame ρ s (barMap ρ θ p) ((Δ[1] : SSet.{0}).map θ.op ε) j =
      (H p.2 (θ.toOrderHom 0))⁻¹ * shFrame ρ s p ε (θ.toOrderHom j) := by
  rw [shFrame, shFrame, H_barMap]
  change _ * (if ε (θ.toOrderHom j) = 1 then
      (s (ρ.act (ρ.act p.1 (H p.2 (θ.toOrderHom 0)))
        ((H p.2 (θ.toOrderHom 0))⁻¹ * H p.2 (θ.toOrderHom j))))⁻¹ else 1) = _
  rw [← ρ.act_mul, mul_inv_cancel_left, mul_assoc]

/-- The homotopy `barSet ρ ⊗ Δ[1] ⟶ barSet ρ`. -/
theorem shHomotopy_natural {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (q : M × (Fin m → Γ))
    (ε : (Δ[1] : SSet.{0}) _⦋m⦌) :
    frame ρ (barMap ρ θ q).1 (shFrame ρ s (barMap ρ θ q) ((Δ[1] : SSet.{0}).map θ.op ε)) =
      barMap ρ θ (frame ρ q.1 (shFrame ρ s q ε)) := by
  rw [barMap_frame]
  change frame ρ (ρ.act q.1 (H q.2 (θ.toOrderHom 0))) _ = _
  rw [frame_act]
  congr 1
  funext j
  rw [Function.comp_apply, shFrame_map, mul_inv_cancel_left]

/-- The homotopy `barSet ρ ⊗ Δ[1] ⟶ barSet ρ`. -/
def shHomotopyMap : barSet ρ ⊗ (Δ[1] : SSet.{0}) ⟶ barSet ρ where
  app p := ↾fun q => frame ρ q.1.1 (shFrame ρ s q.1 q.2)
  naturality p p' θ := by
    induction p using Opposite.rec with | op p =>
    induction p' using Opposite.rec with | op p' =>
    obtain ⟨θ⟩ := θ
    obtain ⟨n⟩ := p
    obtain ⟨n'⟩ := p'
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    exact shHomotopy_natural ρ s (m := n) (m' := n') θ q.1 q.2

theorem shFrame_zero {n : ℕ} (q : M × (Fin n → Γ)) (ε : (Δ[1] : SSet.{0}) _⦋n⦌)
    (h0 : ∀ j, ε j = 0) : shFrame ρ s q ε = H q.2 := by
  funext j
  unfold shFrame
  rw [h0 j, ite_eq_right (by decide), mul_one]

theorem frame_shFrame_zero {n : ℕ} (q : M × (Fin n → Γ)) (ε : (Δ[1] : SSet.{0}) _⦋n⦌)
    (h0 : ∀ j, ε j = 0) : frame ρ q.1 (shFrame ρ s q ε) = q := by
  rw [shFrame_zero ρ s q ε h0]
  exact frame_H ρ q

theorem shHomotopyMap_ι₀ : SSet.ι₀ ≫ shHomotopyMap ρ s = 𝟙 _ := by
  refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun q => ?_)
  induction p using Opposite.rec with | op p =>
  obtain ⟨n⟩ := p
  exact frame_shFrame_zero ρ s (n := n) q _ (fun j => SSet.ι₀_app_snd_apply q j)

include hs in
theorem frame_shFrame_one {n : ℕ} (q : M × (Fin n → Γ)) (ε : (Δ[1] : SSet.{0}) _⦋n⦌)
    (h1 : ∀ j, ε j = 1) :
    frame ρ q.1 (shFrame ρ s q ε) = shInclMap x₀ Λ (shRetrMap ρ x₀ Λ hstab s hs q) := by
  have hf : ∀ j, shFrame ρ s q ε j = H q.2 j * (s (ρ.act q.1 (H q.2 j)))⁻¹ := fun j => by
    unfold shFrame
    rw [ite_eq_left (h1 j)]
  refine Prod.ext ?_ (labels_eq_of_H fun j => ?_)
  · change ρ.act q.1 (shFrame ρ s q ε 0) = x₀
    rw [hf, pprod_one', ρ.act_one, one_mul]
    exact act_inv_section ρ x₀ s hs q.1
  · rw [H_frame]
    change _ = H (fun i => ((shRetrMap ρ x₀ Λ hstab s hs q).2 i : Γ)) j
    rw [H_coe, H_shRetrMap]
    change _ = s q.1 * H q.2 j * (s (ρ.act q.1 (H q.2 j)))⁻¹
    rw [hf, hf, pprod_one', ρ.act_one, one_mul, inv_inv, mul_assoc]

include hs in
theorem shHomotopyMap_ι₁ :
    SSet.ι₁ ≫ shHomotopyMap ρ s = shRetr ρ x₀ Λ hstab s hs ≫ shIncl ρ x₀ Λ hstab := by
  refine NatTrans.ext (funext fun p => ConcreteCategory.hom_ext _ _ fun q => ?_)
  induction p using Opposite.rec with | op p =>
  obtain ⟨n⟩ := p
  exact frame_shFrame_one ρ x₀ Λ hstab s hs (n := n) q _ (fun j => SSet.ι₁_app_snd_apply q j)

/-- The simplicial homotopy `𝟙 ≃ retr ≫ incl`. -/
def shHomotopy : SSet.Homotopy (𝟙 (barSet ρ)) (shRetr ρ x₀ Λ hstab s hs ≫ shIncl ρ x₀ Λ hstab) where
  h := shHomotopyMap ρ s
  h₀ := shHomotopyMap_ι₀ ρ s
  h₁ := shHomotopyMap_ι₁ ρ x₀ Λ hstab s hs
  rel := by
    ext _ ⟨⟨_, ⟨⟩⟩, _⟩

include hs hs0 in
/-- **Discrete Shapiro**: the inclusion `barSet (Λ on a point) ⟶ barSet ρ` induces isomorphisms on
homology with any coefficients. -/
theorem shapiro_isIso_homologyMap {C : Type*} [Category* C] [Preadditive C] [HasCoproducts C]
    [CategoryWithHomology C] (R : C) (n : ℕ) :
    IsIso (SSet.homologyMap (shIncl ρ x₀ Λ hstab) R n) := by
  refine ⟨SSet.homologyMap (shRetr ρ x₀ Λ hstab s hs) R n, ?_, ?_⟩
  · rw [← SSet.homologyMap_comp, shIncl_shRetr ρ x₀ Λ hstab s hs hs0, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, ← SSet.Homotopy.congr_homologyMap (shHomotopy ρ x₀ Λ hstab s hs) R n,
      SSet.homologyMap_id]

end Shapiro

end StableAdams.ConnectiveComplexKTheory
