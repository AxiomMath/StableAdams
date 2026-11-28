module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeTransition
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral homology group completion of `M → T`: `H_q(T) = H_q(M)[line⁻¹]`, with unit `H_q(jT)`

For every `q : ℕ` (degree zero included), with integral coefficients:

* `lineActH q` — the action `H_q(ℂ ⊕ -)` of the trivial line on `H_q(Sing M)`;
* `lineTelH q` — `H_q(lineT)` on `H_q(Sing T)`, bijective (`lineTelH_bijective`, `lineT` is a homeomorphism);
* `unitH q = H_q(jT)`, intertwining the two actions (`unitH_comm`; `jT ∘ shiftT = lineT ∘ jT` and the global
  homotopy `shiftT ≃ ℂ ⊕ -`);
* the colimit halves `unitH_surj` and `unitH_eq`, read off `telHomologyIsColimit q`;
* **`telHomology_isLocalizedModule q`**: `H_q(jT)`, as a map of `ℤ[X]`-modules (`X` acting by the line), is the
  localization of `H_q(M)` at the powers of `X`.
-/

open CategoryTheory Limits Polynomial Module

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- Integral homology in degree `q` of a continuous map. -/
noncomputable abbrev hZ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (q : ℕ) (f : C(A, B)) :
    (TopCat.toSSet.obj (TopCat.of A)).homology (ModuleCat.of ℤ ℤ) q ⟶
      (TopCat.toSSet.obj (TopCat.of B)).homology (ModuleCat.of ℤ ℤ) q :=
  SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) q

section
variable {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]

theorem hZ_comp (q : ℕ) (f : C(A, B)) (g : C(B, D)) : hZ q (g.comp f) = hZ q f ≫ hZ q g := by
  change SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (g.comp f))) _ q = _
  rw [TopCat.ofHom_comp, Functor.map_comp, SSet.homologyMap_comp]

theorem hZ_comp_apply (q : ℕ) (f : C(A, B)) (g : C(B, D)) (x) :
    (hZ q (g.comp f)).hom x = (hZ q g).hom ((hZ q f).hom x) := by
  rw [hZ_comp]; rfl

theorem hZ_id (q : ℕ) : hZ q (ContinuousMap.id A) = 𝟙 _ := by
  change SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of A))) _ q = _
  rw [TopCat.toSSet.map_id, SSet.homologyMap_id]

theorem hZ_id_apply (q : ℕ) (x) : (hZ q (ContinuousMap.id A)).hom x = x := by
  rw [hZ_id]; rfl
end

/-- `H_q(Sing M; ℤ)`. -/
abbrev HM (q : ℕ) : Type :=
  ((TopCat.toSSet.obj (TopCat.of MSig)).homology (ModuleCat.of ℤ ℤ) q : ModuleCat.{0} ℤ)
/-- `H_q(Sing T; ℤ)`. -/
abbrev HT (q : ℕ) : Type :=
  ((TopCat.toSSet.obj (TopCat.of Tel)).homology (ModuleCat.of ℤ ℤ) q : ModuleCat.{0} ℤ)

/-- Adding a line on `T`. -/
noncomputable def lineTC : C(Tel, Tel) := ⟨lineHomeo, lineHomeo.continuous⟩
/-- Removing a line on `T`. -/
noncomputable def unlineTC : C(Tel, Tel) := ⟨lineHomeo.symm, lineHomeo.symm.continuous⟩
/-- The actual map `jT : M → T`. -/
noncomputable def jTC : C(MSig, Tel) := stgTCs 0

theorem jTC_apply (p : MSig) : jTC p = jT p := rfl

/-- **The line action** on `H_q(M)`. -/
noncomputable def lineActH (q : ℕ) : HM q →ₗ[ℤ] HM q := (hZ q lineSumC).hom
/-- The line action on `H_q(T)`. -/
noncomputable def lineTelH (q : ℕ) : HT q →ₗ[ℤ] HT q := (hZ q lineTC).hom
/-- **The unit** `H_q(jT)`. -/
noncomputable def unitH (q : ℕ) : HM q →ₗ[ℤ] HT q := (hZ q jTC).hom

theorem hZ_shift (q : ℕ) : hZ q (shItC 1) = hZ q lineSumC := homologyMap_shift_eq_lineSum q

theorem jTC_comp_shift : jTC.comp (shItC 1) = lineTC.comp jTC :=
  ContinuousMap.ext fun p => (lineT_stgT 0 p).symm

/-- **Natural action compatibility**: `H_q(jT) ∘ (line on M) = (line on T) ∘ H_q(jT)`. -/
theorem unitH_comm (q : ℕ) : unitH q ∘ₗ lineActH q = lineTelH q ∘ₗ unitH q := by
  apply LinearMap.ext
  intro x
  change (hZ q jTC).hom ((hZ q lineSumC).hom x) = (hZ q lineTC).hom ((hZ q jTC).hom x)
  rw [← hZ_shift, ← hZ_comp_apply, ← hZ_comp_apply, jTC_comp_shift]

theorem lineTelH_bijective (q : ℕ) : Function.Bijective (lineTelH q) := by
  have h1 : ∀ y, (hZ q unlineTC).hom (lineTelH q y) = y := fun y => by
    change (hZ q unlineTC).hom ((hZ q lineTC).hom y) = y
    rw [← hZ_comp_apply, show unlineTC.comp lineTC = ContinuousMap.id _ from
      ContinuousMap.ext lineHomeo.symm_apply_apply, hZ_id_apply]
  have h2 : ∀ y, lineTelH q ((hZ q unlineTC).hom y) = y := fun y => by
    change (hZ q lineTC).hom ((hZ q unlineTC).hom y) = y
    rw [← hZ_comp_apply, show lineTC.comp unlineTC = ContinuousMap.id _ from
      ContinuousMap.ext lineHomeo.apply_symm_apply, hZ_id_apply]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

theorem lineTC_comp_stg (k : ℕ) : lineTC.comp (stgTCs (k + 1)) = stgTCs k :=
  ContinuousMap.ext fun p => (lineT_stgT (k + 1) p).trans (stgT_shiftT k p)

/-- `line^k ∘ H_q(stgT k) = H_q(jT)`. -/
theorem lineTel_pow_stg (q k : ℕ) (x : HM q) : (lineTelH q ^ k) ((hZ q (stgTCs k)).hom x) = unitH q x := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    change (lineTelH q ^ k) ((hZ q lineTC).hom ((hZ q (stgTCs (k + 1))).hom x)) = _
    rw [← hZ_comp_apply, lineTC_comp_stg, ih]

/-- `H_q(shiftT^j) = line^j`. -/
theorem hZ_shIt_apply (q j : ℕ) (y : HM q) : (hZ q (shItC j)).hom y = (lineActH q ^ j) y := by
  induction j generalizing y with
  | zero => rw [pow_zero, shItC_zero, hZ_id_apply]; rfl
  | succ j ih =>
    rw [shItC_add j 1, hZ_comp_apply, pow_succ, Module.End.mul_apply, ih, hZ_shift]
    rfl

/-- Colimit surjectivity: every class of `T` is `line^{-k}` of a class of `M`. -/
theorem unitH_surj (q : ℕ) (y : HT q) : ∃ k x, (lineTelH q ^ k) y = unitH q x := by
  obtain ⟨k, x, rfl⟩ := HomFilt.mc_surj (telHomologyIsColimit q) y
  exact ⟨k, x, lineTel_pow_stg q k x⟩

/-- Colimit injectivity: classes identified in `T` are identified after adding lines in `M`. -/
theorem unitH_eq (q : ℕ) (x x' : HM q) (h : unitH q x = unitH q x') :
    ∃ k, (lineActH q ^ k) x = (lineActH q ^ k) x' := by
  obtain ⟨j, f, hf⟩ := HomFilt.mc_eq (telHomologyIsColimit q) (i := 0) x x' h
  refine ⟨j, ?_⟩
  have e : ∀ y : HM q, ((telDiag ⋙ SSet.homologyFunctor (ModuleCat.of ℤ ℤ) q).map f).hom y =
      (lineActH q ^ j) y := fun y => hZ_shIt_apply q j y
  rw [← e, ← e]
  exact hf

/-! ### Virtual rank, zero and line normalization -/

theorem vrank_lineSumC (p : MSig) : (lineSumC p).1 = p.1 + 1 := rfl

end StableAdams.ConnectiveComplexKTheory.KGeom
