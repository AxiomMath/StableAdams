/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.RingTheory.Henselian.StrictHenselization.StrictlyHenselian
public import StableAdams.RingTheory.Henselian.FiniteStrictlyHenselian
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of the strict henselization, stage by stage

Let `Sh A Ω` be the strict henselization of `A` at a geometric point `A → Ω`, the filtered
colimit of the pointed standard étale neighbourhoods `N.P.Ring`. For an `A`-module `M`:

* `exists_stage_tensor`: every element of `Sh A Ω ⊗[A] M` comes from some `N.P.Ring ⊗[A] M`;
* **`exists_zero_tensor`**: an element of `N.P.Ring ⊗[A] M` vanishing in `Sh A Ω ⊗[A] M`
  vanishes at a later stage. The proof uses the free presentation `(M →₀ A) → M`. The free case
  reduces to coordinates (`exists_zero_free`), and the general case follows by right exactness of
  `⊗` (`lTensor_exact`).

So `Sh A Ω ⊗[A] M` is the filtered colimit of the `N.P.Ring ⊗[A] M`, at the level of elements.
For an `A`-algebra `B`:

* **`exists_stage_completeOrthogonalIdempotents`**: a finite complete family of orthogonal
  idempotents of `Sh A Ω ⊗[A] B` comes from such a family at one stage;
* **`exists_stage_splitIdem`**: for `B` finite over `A`, the splitting idempotents of the finite
  `Sh A Ω`-algebra `Sh A Ω ⊗[A] B` are defined at one étale neighbourhood. These are the
  idempotents `splitIdem`, indexed by its maximal ideals. This is the étale-local splitting behind
  the stalk formula for finite direct images (SGA 4 VIII 5.5).
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω]

/-- The stage maps, as `A`-algebra maps. -/
def toShₐ (N : PtNbhd A Ω) : N.P.Ring →ₐ[A] Sh A Ω :=
  { toSh N with commutes' := fun a => (algebraMap_eq N a).symm }

lemma toShₐ_apply (N : PtNbhd A Ω) (x : N.P.Ring) : toShₐ N x = toSh N x := rfl

lemma toShₐ_comp {N L : PtNbhd A Ω} (f : N ⟶ L) : (toShₐ L).comp f.u = toShₐ N :=
  AlgHom.ext fun x => toSh_map f x

/-- **Finitely many ring elements vanishing in `Sh A Ω` vanish at one later stage.** -/
theorem exists_kill {N : PtNbhd A Ω} (s : Finset N.P.Ring) (hs : ∀ x ∈ s, toSh N x = 0) :
    ∃ (L : PtNbhd A Ω) (f : N ⟶ L), ∀ x ∈ s, f.u x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨N, 𝟙 N, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨L, f, hf⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have h0 : toSh L (f.u a) = toSh L 0 := by
      rw [toSh_map, map_zero]; exact hs a (Finset.mem_insert_self a s)
    obtain ⟨L', g, g', hg⟩ := exists_eq_of_toSh_eq h0
    refine ⟨L', f ≫ g, fun x hx => ?_⟩
    rw [PtNbhd.comp_u, AlgHom.comp_apply]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [hg, map_zero]
    · rw [hf x hx, map_zero]

variable (M : Type u) [AddCommGroup M] [Module A M]

/-- `N.P.Ring ⊗[A] M ⟶ Sh A Ω ⊗[A] M`. -/
abbrev rT (N : PtNbhd A Ω) : N.P.Ring ⊗[A] M →ₗ[A] (Sh A Ω) ⊗[A] M :=
  (toShₐ N).toLinearMap.rTensor M

/-- The transition maps `N.P.Ring ⊗[A] M ⟶ L.P.Ring ⊗[A] M`. -/
abbrev sT {N L : PtNbhd A Ω} (f : N ⟶ L) : N.P.Ring ⊗[A] M →ₗ[A] L.P.Ring ⊗[A] M :=
  f.u.toLinearMap.rTensor M

lemma rT_sT {N L : PtNbhd A Ω} (f : N ⟶ L) (x : N.P.Ring ⊗[A] M) :
    rT M L (sT M f x) = rT M N x := by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap, toShₐ_comp]

lemma sT_comp {N L L' : PtNbhd A Ω} (f : N ⟶ L) (g : L ⟶ L') (x : N.P.Ring ⊗[A] M) :
    sT M (f ≫ g) x = sT M g (sT M f x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap]
  rfl

/-- **Elements of `Sh A Ω ⊗[A] M` come from a stage.** -/
theorem exists_stage_tensor (x : (Sh A Ω) ⊗[A] M) :
    ∃ (N : PtNbhd A Ω) (y : N.P.Ring ⊗[A] M), rT M N y = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨N₀, 0, map_zero _⟩
  | tmul s m =>
    obtain ⟨N, y, hy⟩ := exists_stage s
    exact ⟨N, y ⊗ₜ m, by rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, toShₐ_apply, hy]⟩
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨N₁, y₁, rfl⟩ := h₁
    obtain ⟨N₂, y₂, rfl⟩ := h₂
    obtain ⟨L, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs N₁ N₂
    exact ⟨L, sT M f y₁ + sT M g y₂, by rw [map_add, rT_sT, rT_sT]⟩

/-- Coordinates of `P ⊗[A] (ι →₀ A)` are natural in `P`. -/
lemma finsuppScalarRight_rTensor {ι P Q : Type u} [DecidableEq ι] [AddCommGroup P] [Module A P] [AddCommGroup Q]
    [Module A Q] (φ : P →ₗ[A] Q) (w : P ⊗[A] (ι →₀ A)) (i : ι) :
    finsuppScalarRight A A Q ι (φ.rTensor _ w) i = φ (finsuppScalarRight A A P ι w i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul m p => simp [finsuppScalarRight_apply_tmul_apply]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- **The free case**: an element of `N.P.Ring ⊗[A] (ι →₀ A)` vanishing in `Sh A Ω ⊗[A] (ι →₀ A)`
vanishes at a later stage. -/
theorem exists_zero_free {ι : Type u} {N : PtNbhd A Ω} (w : N.P.Ring ⊗[A] (ι →₀ A))
    (hw : rT (ι →₀ A) N w = 0) : ∃ (L : PtNbhd A Ω) (f : N ⟶ L), sT (ι →₀ A) f w = 0 := by
  classical
  let c := finsuppScalarRight A A N.P.Ring ι w
  have hc : ∀ i, toSh N (c i) = 0 := fun i => by
    have h := congrArg (fun z => finsuppScalarRight A A (Sh A Ω) ι z i) hw
    change finsuppScalarRight A A (Sh A Ω) ι ((toShₐ N).toLinearMap.rTensor _ w) i =
      finsuppScalarRight A A (Sh A Ω) ι 0 i at h
    rw [finsuppScalarRight_rTensor, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    exact h
  obtain ⟨L, f, hf⟩ := exists_kill (c.support.image c) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hc i)
  refine ⟨L, f, (finsuppScalarRight A A L.P.Ring ι).injective ?_⟩
  ext i
  change finsuppScalarRight A A L.P.Ring ι (f.u.toLinearMap.rTensor _ w) i = _
  rw [finsuppScalarRight_rTensor, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hi : c i = 0
  · change f.u (c i) = 0
    rw [hi, map_zero]
  · exact hf _ (Finset.mem_image_of_mem c (Finsupp.mem_support_iff.2 hi))

/-- `rTensor` and `lTensor` commute. -/
lemma rTensor_lTensor_comm {P P' Q Q' : Type u} [AddCommGroup P] [Module A P] [AddCommGroup P']
    [Module A P'] [AddCommGroup Q] [Module A Q] [AddCommGroup Q'] [Module A Q']
    (φ : P →ₗ[A] P') (g : Q →ₗ[A] Q') (z : P ⊗[A] Q) :
    φ.rTensor Q' (g.lTensor P z) = g.lTensor P' (φ.rTensor Q z) := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply]

/-- **Vanishing descends to a stage**: an element of `N.P.Ring ⊗[A] M` vanishing in
`Sh A Ω ⊗[A] M` vanishes at a later stage. -/
theorem exists_zero_tensor {N : PtNbhd A Ω} (x : N.P.Ring ⊗[A] M) (hx : rT M N x = 0) :
    ∃ (L : PtNbhd A Ω) (f : N ⟶ L), sT M f x = 0 := by
  obtain ⟨F, _, _, π, hπ, hfree⟩ : ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module A F)
      (π : F →ₗ[A] M), Function.Surjective π ∧ ∀ (N : PtNbhd A Ω) (w : N.P.Ring ⊗[A] F),
        rT F N w = 0 → ∃ (L : PtNbhd A Ω) (f : N ⟶ L), sT F f w = 0 :=
    ⟨M →₀ A, inferInstance, inferInstance, Finsupp.linearCombination A id,
      Finsupp.linearCombination_id_surjective A M, fun _ w hw => exists_zero_free w hw⟩
  let K := LinearMap.ker π
  have hex : ∀ (R : Type u) [AddCommGroup R] [Module A R],
      Function.Exact (K.subtype.lTensor R) (π.lTensor R) :=
    fun R _ _ => lTensor_exact R (LinearMap.exact_subtype_ker_map π) hπ
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective N.P.Ring hπ x
  have h1 : π.lTensor (Sh A Ω) (rT F N y) = 0 := by
    rw [← rTensor_lTensor_comm]; exact hx
  obtain ⟨z, hz⟩ := (hex (Sh A Ω) (rT F N y)).1 h1
  obtain ⟨N₁, z₁, rfl⟩ := exists_stage_tensor K z
  obtain ⟨L, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs N N₁
  let w := sT F f y - K.subtype.lTensor L.P.Ring (sT K g z₁)
  have hw : rT F L w = 0 := by
    change rT F L (sT F f y - K.subtype.lTensor L.P.Ring (sT K g z₁)) = 0
    rw [map_sub, rT_sT, rTensor_lTensor_comm, rT_sT, hz, sub_self]
  obtain ⟨L', g', hg'⟩ := hfree L w hw
  refine ⟨L', f ≫ g', ?_⟩
  have e1 : sT F g' (sT F f y) = K.subtype.lTensor L'.P.Ring (sT K g' (sT K g z₁)) := by
    have h2 : sT F g' (sT F f y - K.subtype.lTensor L.P.Ring (sT K g z₁)) = 0 := hg'
    rw [map_sub, sub_eq_zero] at h2
    rw [h2, rTensor_lTensor_comm]
  change sT M (f ≫ g') (π.lTensor N.P.Ring y) = 0
  rw [sT_comp, rTensor_lTensor_comm, rTensor_lTensor_comm, e1]
  exact (hex L'.P.Ring _).2 ⟨_, rfl⟩

/-- **Finitely many elements vanishing in `Sh A Ω ⊗[A] M` vanish at one later stage.** -/
theorem exists_kill_tensor {N : PtNbhd A Ω} {I : Type*} [Finite I] (x : I → N.P.Ring ⊗[A] M)
    (hx : ∀ i, rT M N (x i) = 0) : ∃ (L : PtNbhd A Ω) (f : N ⟶ L), ∀ i, sT M f (x i) = 0 := by
  classical
  have := Fintype.ofFinite I
  suffices h : ∀ s : Finset I, ∃ (L : PtNbhd A Ω) (f : N ⟶ L), ∀ i ∈ s, sT M f (x i) = 0 by
    obtain ⟨L, f, hf⟩ := h Finset.univ
    exact ⟨L, f, fun i => hf i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨N, 𝟙 N, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨L, f, hf⟩ := ih
    obtain ⟨L', g, hg⟩ := exists_zero_tensor M (sT M f (x a)) (by rw [rT_sT]; exact hx a)
    refine ⟨L', f ≫ g, fun i hi => ?_⟩
    rw [sT_comp]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hg
    · rw [hf i hi, map_zero]

omit [AddCommGroup M] [Module A M] in
/-- **Finite families of elements of `Sh A Ω ⊗[A] M` come from one stage.** -/
theorem exists_stage_fun_tensor [AddCommGroup M] [Module A M] {I : Type*} [Finite I]
    (c : I → (Sh A Ω) ⊗[A] M) :
    ∃ (N : PtNbhd A Ω) (y : I → N.P.Ring ⊗[A] M), ∀ i, rT M N (y i) = c i := by
  classical
  have := Fintype.ofFinite I
  choose N y hy using fun i => exists_stage_tensor M (c i)
  obtain ⟨L, hL⟩ := IsFiltered.sup_objs_exists (Finset.univ.image N)
  have h : ∀ i, Nonempty (N i ⟶ L) := fun i => hL (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨L, fun i => sT M (h i).some (y i), fun i => by rw [rT_sT, hy]⟩

variable (B : Type u) [CommRing B] [Algebra A B]

/-- `N.P.Ring ⊗[A] B ⟶ Sh A Ω ⊗[A] B`, as an algebra map. -/
def toShT (N : PtNbhd A Ω) : N.P.Ring ⊗[A] B →ₐ[A] (Sh A Ω) ⊗[A] B :=
  Algebra.TensorProduct.map (toShₐ N) (AlgHom.id A B)

/-- The transition algebra maps. -/
def stT {N L : PtNbhd A Ω} (f : N ⟶ L) : N.P.Ring ⊗[A] B →ₐ[A] L.P.Ring ⊗[A] B :=
  Algebra.TensorProduct.map f.u (AlgHom.id A B)

lemma toShT_apply (N : PtNbhd A Ω) (x : N.P.Ring ⊗[A] B) : toShT B N x = rT B N x := rfl

lemma stT_apply {N L : PtNbhd A Ω} (f : N ⟶ L) (x : N.P.Ring ⊗[A] B) : stT B f x = sT B f x :=
  rfl

/-- **Complete orthogonal idempotents of `Sh A Ω ⊗[A] B` come from one stage.** -/
theorem exists_stage_completeOrthogonalIdempotents {I : Type*} [Fintype I]
    {e : I → (Sh A Ω) ⊗[A] B} (he : CompleteOrthogonalIdempotents e) :
    ∃ (N : PtNbhd A Ω) (e' : I → N.P.Ring ⊗[A] B),
      CompleteOrthogonalIdempotents e' ∧ ∀ i, toShT B N (e' i) = e i := by
  classical
  obtain ⟨N, y, hy⟩ := exists_stage_fun_tensor B e
  have hy' : ∀ i, toShT B N (y i) = e i := hy
  let r : I ⊕ (I × I) ⊕ Unit → N.P.Ring ⊗[A] B :=
    Sum.elim (fun i => y i * y i - y i)
      (Sum.elim (fun p => if p.1 = p.2 then 0 else y p.1 * y p.2) (fun _ => ∑ i, y i - 1))
  have hr : ∀ j, rT B N (r j) = 0 := by
    intro j
    rw [← toShT_apply]
    rcases j with i | p | -
    · simp only [r, Sum.elim_inl, map_sub, map_mul, hy', (he.idem i).eq, sub_self]
    · simp only [r, Sum.elim_inr, Sum.elim_inl]
      split_ifs with hp
      · exact map_zero _
      · rw [map_mul, hy', hy']; exact he.ortho hp
    · simp only [r, Sum.elim_inr, map_sub, map_sum, hy', map_one, he.complete, sub_self]
  obtain ⟨L, f, hf⟩ := exists_kill_tensor B r hr
  have hf' : ∀ j, stT B f (r j) = 0 := hf
  refine ⟨L, fun i => stT B f (y i), ⟨⟨fun i => ?_, fun i i' hii' => ?_⟩, ?_⟩, fun i => ?_⟩
  · have := hf' (Sum.inl i)
    simp only [r, Sum.elim_inl, map_sub, map_mul, sub_eq_zero] at this
    exact this
  · have := hf' (Sum.inr (Sum.inl (i, i')))
    simp only [r, Sum.elim_inr, Sum.elim_inl, hii', ite_false, map_mul] at this
    exact this
  · have := hf' (Sum.inr (Sum.inr ()))
    simp only [r, Sum.elim_inr, map_sub, map_sum, map_one, sub_eq_zero] at this
    exact this
  · change rT B L (sT B f (y i)) = e i
    rw [rT_sT]
    exact hy i

/-- **The finite splitting is defined at an étale neighbourhood**: for `B` finite over `A`, the
splitting idempotents of `Sh A Ω ⊗[A] B`, one for each maximal ideal, come from a complete
orthogonal family at one stage. -/
theorem exists_stage_splitIdem [Module.Finite A B]
    [Fintype (MaximalSpectrum ((Sh A Ω) ⊗[A] B))] :
    ∃ (N : PtNbhd A Ω) (e' : MaximalSpectrum ((Sh A Ω) ⊗[A] B) → N.P.Ring ⊗[A] B),
      CompleteOrthogonalIdempotents e' ∧
        ∀ M, toShT B N (e' M) = Constructible.splitIdem (Sh A Ω) M :=
  exists_stage_completeOrthogonalIdempotents B
    (Constructible.completeOrthogonalIdempotents_splitIdem (R := Sh A Ω))

/-- The maximal spectrum of `Sh A Ω ⊗[A] B` is finite for `B` finite over `A`. -/
theorem finite_maximalSpectrum_tensor [Module.Finite A B] :
    Finite (MaximalSpectrum ((Sh A Ω) ⊗[A] B)) :=
  Constructible.finite_maximalSpectrum (Sh A Ω)

end StrictHenselization

end StableAdams.EtaleHomotopyType
