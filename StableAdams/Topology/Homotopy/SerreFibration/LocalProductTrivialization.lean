module

public import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps with local product trivializations (varying fibres) are Serre fibrations

`StableAdams.ArithmeticFractureSquare.Serre.isSerreFibration_of_locallyTrivial` takes Mathlib trivializations with one fixed
fibre `F`. The trivializations considered here are homeomorphisms `Ψ : U × F_U ≃ₜ p⁻¹ U` over open `U` whose fibre
type depends on `U`. That proof uses its hypothesis only through the open base sets (Lebesgue number) and
the one-box lifting lemma; both are reproduced here for product trivializations, reusing
`BoxSolvable`, `cornerRet`, `boxSolvable_subdivide` and `isSerreFibration_iff_hasRLPSet_bottom` unchanged:

* **`boxSolvable_of_prodTriv`**: a box mapped into `U` is solvable (extend the fibre coordinate along the corner
  retraction);
* **`serre_of_PT`**: if every point of `B` lies in an open `U` with a product trivialization
  `U × F_U ≃ₜ p⁻¹ U` over `U`, then `p` is a Serre fibration.
-/

noncomputable section

open Set unitInterval StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe u v w

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

lemma mem_of_triv_lower {U : Set B} {n : ℕ} {H : C(StableAdams.ArithmeticFractureSquare.Serre.Cube n, B)} {a b : Fin n → ℝ}
    {S : Finset (Fin n)} (hS : S.Nonempty) (ha : ∀ i, 0 ≤ a i) (hH : ∀ x ∈ cubeBox a b, H x ∈ U)
    {ℓ : StableAdams.ArithmeticFractureSquare.Serre.Cube n → E} (hpℓ : ∀ x ∈ boxLower a b S, p (ℓ x) = H x)
    {x : StableAdams.ArithmeticFractureSquare.Serre.Cube n} (hx : x ∈ cubeBox a b) : ℓ (cornerRet a hS x) ∈ p ⁻¹' U := by
  have hr := cornerRet_mem hS ha hx
  show p (ℓ (cornerRet a hS x)) ∈ U
  rw [hpℓ _ hr]; exact hH _ hr.1

/-- **One box mapped into a product-trivialized open set is solvable.** -/
theorem boxSolvable_of_prodTriv {U : Set B} {F : Type w} [TopologicalSpace F] (Ψ : U × F ≃ₜ p ⁻¹' U)
    (hΨ : ∀ y, p (Ψ y) = y.1) {n : ℕ} (H : C(StableAdams.ArithmeticFractureSquare.Serre.Cube n, B)) {a b : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hH : ∀ x ∈ cubeBox a b, H x ∈ U) : BoxSolvable p H a b := by
  classical
  intro S hS ℓ hℓ hpℓ
  have hsymm : ∀ z : p ⁻¹' U, ((Ψ.symm z).1 : B) = p z := fun z => by
    have := hΨ (Ψ.symm z); rw [Homeomorph.apply_symm_apply] at this; exact this.symm
  let L : StableAdams.ArithmeticFractureSquare.Serre.Cube n → E := fun x =>
    if hx : x ∈ cubeBox a b then
      (Ψ (⟨H x, hH x hx⟩, (Ψ.symm ⟨ℓ (cornerRet a hS x), mem_of_triv_lower hS ha hH hpℓ hx⟩).2)).1
    else ℓ x
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hres : (cubeBox a b).domRestrict L = fun x : cubeBox a b =>
        (Ψ (⟨H x, hH x x.2⟩, (Ψ.symm ⟨ℓ (cornerRet a hS x), mem_of_triv_lower hS ha hH hpℓ x.2⟩).2)).1 := by
      funext x; simp only [domRestrict_apply, L, x.2, ↓reduceDIte]
    rw [hres]
    have hc1 : Continuous fun x : cubeBox a b => ℓ (cornerRet a hS x) := by
      have := (hℓ.comp (cornerRet a hS).continuous.continuousOn
        (fun x hx => cornerRet_mem hS ha hx) : ContinuousOn (ℓ ∘ cornerRet a hS) (cubeBox a b))
      rw [continuousOn_iff_continuous_domRestrict] at this
      exact this
    have hc2 : Continuous fun x : cubeBox a b =>
        (⟨ℓ (cornerRet a hS x), mem_of_triv_lower hS ha hH hpℓ x.2⟩ : p ⁻¹' U) := hc1.subtype_mk _
    have hc3 : Continuous fun x : cubeBox a b => (⟨H x, hH x x.2⟩ : U) :=
      (H.continuous.comp continuous_subtype_val).subtype_mk _
    exact continuous_subtype_val.comp (Ψ.continuous.comp
      (hc3.prodMk (continuous_snd.comp (Ψ.symm.continuous.comp hc2))))
  · intro x hx
    have hxb : x ∈ cubeBox a b := hx.1
    have hr : cornerRet a hS x = x := cornerRet_eq_self hS ha hx
    simp only [L, hxb, ↓reduceDIte]
    have hz : ℓ (cornerRet a hS x) ∈ p ⁻¹' U := mem_of_triv_lower hS ha hH hpℓ hxb
    have harg : ((⟨H x, hH x hxb⟩ : U), (Ψ.symm ⟨ℓ (cornerRet a hS x), hz⟩).2) =
        Ψ.symm ⟨ℓ (cornerRet a hS x), hz⟩ := by
      refine Prod.ext_iff.2 ⟨Subtype.ext ?_, rfl⟩
      rw [hsymm]
      show H x = p (ℓ (cornerRet a hS x))
      rw [hr, hpℓ x hx]
    rw [harg, Homeomorph.apply_symm_apply]
    show ℓ (cornerRet a hS x) = ℓ x
    rw [hr]
  · intro x hx
    simp only [L, hx, ↓reduceDIte]
    exact hΨ _

/-- The trivializing open sets of `p` with a product trivialization. -/
def ProdTrivSet (p : C(E, B)) : Type v :=
  {U : Set B // IsOpen U ∧ ∃ (F : Type w) (_ : TopologicalSpace F) (Ψ : U × F ≃ₜ p ⁻¹' U), ∀ y, p (Ψ y) = y.1}

/-- **Every lifting problem on the whole cube is solvable over a product-trivialized base.** -/
theorem boxSolvUniv_PT
    (hloc : ∀ b : B, ∃ U : ProdTrivSet.{u, v, w} p, b ∈ U.1) {n : ℕ} (H : C(StableAdams.ArithmeticFractureSquare.Serre.Cube n, B)) :
    BoxSolvable p H 0 1 := by
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (StableAdams.ArithmeticFractureSquare.Serre.Cube n)))
    (c := fun U : ProdTrivSet.{u, v, w} p => H ⁻¹' U.1) isCompact_univ
    (fun U => U.2.1.preimage H.continuous)
    (fun x _ => by obtain ⟨U, hU⟩ := hloc (H x); exact mem_iUnion.2 ⟨U, hU⟩)
  have h0 : ∀ a b : Fin n → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) →
      (∀ i ∉ (∅ : Finset (Fin n)), b i - a i < δ) → BoxSolvable p H a b := by
    intro a b ha _ hsmall
    by_cases hne : (cubeBox a b).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨U, hU⟩ := hleb x₀ (mem_univ _)
      obtain ⟨-, F, _, Ψ, hΨ⟩ := U.2
      refine boxSolvable_of_prodTriv Ψ hΨ H ha fun x hx => hU ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have := hsmall i (Finset.notMem_empty i)
      constructor <;> linarith [(hx i).1, (hx i).2, (hx₀ i).1, (hx₀ i).2]
    · intro S _ ℓ _ _
      have hE : cubeBox a b = ∅ := not_nonempty_iff_eq_empty.1 hne
      refine ⟨ℓ, by rw [hE]; exact continuousOn_empty _, fun _ _ => rfl, fun x hx => ?_⟩
      rw [hE] at hx; exact hx.elim
  have hall : ∀ J : Finset (Fin n), ∀ a b : Fin n → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) →
      (∀ i ∉ J, b i - a i < δ) → BoxSolvable p H a b := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact h0
    | insert j J _ ih => exact boxSolvable_subdivide hδ j J ih
  exact hall Finset.univ 0 1 (fun _ => le_rfl) (fun _ => zero_le_one)
    (fun i hi => (hi (Finset.mem_univ i)).elim)

/-- Right lifting against a nonempty union of lower faces, over a product-trivialized base. -/
theorem rlpLower_PT
    (hloc : ∀ b : B, ∃ U : ProdTrivSet.{u, v, w} p, b ∈ U.1) {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) : StableAdams.ArithmeticFractureSquare.Serre.HasRLPSet (boxLower (0 : Fin n → ℝ) 1 S) p := by
  classical
  intro g h hgh
  obtain ⟨i₀, hi₀⟩ := hS
  have hx₀ : (fun _ => (0 : I)) ∈ (boxLower (0 : Fin n → ℝ) 1 S) :=
    ⟨fun i => ⟨le_rfl, zero_le_one⟩, i₀, hi₀, rfl⟩
  let ℓ : StableAdams.ArithmeticFractureSquare.Serre.Cube n → E :=
    fun x => if hx : x ∈ (boxLower (0 : Fin n → ℝ) 1 S) then g ⟨x, hx⟩ else g ⟨_, hx₀⟩
  have hℓ : ContinuousOn ℓ (boxLower (0 : Fin n → ℝ) 1 S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (boxLower (0 : Fin n → ℝ) 1 S).domRestrict ℓ = g := by
      funext x; simp only [domRestrict_apply, ℓ, x.2, ↓reduceDIte]
    rw [this]; exact g.continuous
  have hbox : ∀ x : StableAdams.ArithmeticFractureSquare.Serre.Cube n, x ∈ cubeBox (0 : Fin n → ℝ) 1 :=
    fun x i => ⟨(x i).2.1, (x i).2.2⟩
  obtain ⟨L, hLc, hLe, hLp⟩ := boxSolvUniv_PT hloc h S ⟨i₀, hi₀⟩ ℓ hℓ
    fun x hx => by simp only [ℓ, hx, ↓reduceDIte]; exact (hgh ⟨x, hx⟩).symm
  have hLc' : Continuous L := by
    rw [← continuousOn_univ]; exact hLc.mono fun x _ => hbox x
  refine ⟨⟨L, hLc'⟩, fun s => ?_, ?_⟩
  · show L s = g s
    rw [hLe s s.2]; simp only [ℓ, s.2, ↓reduceDIte]
  · ext x; exact hLp x (hbox x)

/-- **Maps with local product trivializations are Serre fibrations** (fibres may vary with the open set). -/
theorem serre_of_PT (hloc : ∀ b : B, ∃ U : ProdTrivSet.{u, v, w} p, b ∈ U.1) :
    StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration p := by
  refine StableAdams.ArithmeticFractureSquare.Serre.isSerreFibration_iff_hasRLPSet_bottom.2 fun m => ?_
  refine (rlpLower_PT hloc (n := m + 1)
    (S := {Fin.last m}) (Finset.singleton_nonempty _)).of_homeomorph StableAdams.ArithmeticFractureSquare.Serre.ins fun ⟨x, t⟩ => ?_
  simp only [boxLower, mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, StableAdams.ArithmeticFractureSquare.Serre.ins_apply_last,
    StableAdams.ArithmeticFractureSquare.Serre.bottom, Pi.zero_apply]
  constructor
  · rintro ⟨_, h⟩; exact Subtype.ext h
  · intro h
    exact ⟨fun i => ⟨(StableAdams.ArithmeticFractureSquare.Serre.ins (x, t) i).2.1, (StableAdams.ArithmeticFractureSquare.Serre.ins (x, t) i).2.2⟩,
      by rw [h]; rfl⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling


