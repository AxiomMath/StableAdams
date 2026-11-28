module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

@[expose] public section

/-!
# Zeroth homology of a chain complex

For a chain complex `K` indexed by `ℕ`, `π₀ K : K.X 0 ⟶ H₀(K)` is a cokernel of `d : K.X 1 ⟶ K.X 0`
(`homologyπ₀`, `d_homologyπ₀`, `exists_homologyπ₀_desc`). **`isIso_homologyMap_zero`**: a chain map induces an
isomorphism on `H₀` as soon as every degree-`0` cocycle `k : K.X 0 ⟶ T` (`d ≫ k = 0`) extends uniquely along `φ₀`.
-/

open CategoryTheory Limits HomologicalComplex

universe v u

namespace StableAdams.ConnectiveComplexKTheory.HZ

variable {C : Type u} [Category.{v} C] [Abelian C]

section

variable (K : ChainComplex C ℕ)

theorem d_zero_zero_eq_zero : K.d 0 0 = 0 := K.shape _ _ (by simp)

/-- `K.X 0 ⟶ H₀(K)`. -/
noncomputable def homologyπ₀ : K.X 0 ⟶ K.homology 0 :=
  (K.iCyclesIso 0 0 (by simp) (d_zero_zero_eq_zero K)).inv ≫ K.homologyπ 0

theorem iCycles_homologyπ₀ : K.iCycles 0 ≫ homologyπ₀ K = K.homologyπ 0 := by
  rw [homologyπ₀, ← Category.assoc]
  have : K.iCycles 0 ≫ (K.iCyclesIso 0 0 (by simp) (d_zero_zero_eq_zero K)).inv = 𝟙 _ :=
    (K.iCyclesIso 0 0 (by simp) (d_zero_zero_eq_zero K)).hom_inv_id
  rw [this, Category.id_comp]

theorem d_homologyπ₀ : K.d 1 0 ≫ homologyπ₀ K = 0 := by
  rw [← K.toCycles_i 1 0, Category.assoc, iCycles_homologyπ₀, toCycles_comp_homologyπ]

instance epi_homologyπ₀ : Epi (homologyπ₀ K) := by
  rw [homologyπ₀]
  infer_instance

theorem exists_homologyπ₀_desc {T : C} (k : K.X 0 ⟶ T) (hk : K.d 1 0 ≫ k = 0) :
    ∃ x : K.homology 0 ⟶ T, homologyπ₀ K ≫ x = k := by
  have hc := K.homologyIsCokernel 1 0 (by simp)
  have h0 : K.toCycles 1 0 ≫ K.iCycles 0 ≫ k = 0 := by rw [← Category.assoc, toCycles_i, hk]
  obtain ⟨x, hx⟩ := CokernelCofork.IsColimit.desc' hc (K.iCycles 0 ≫ k) h0
  refine ⟨x, ?_⟩
  have hx' : K.homologyπ 0 ≫ x = K.iCycles 0 ≫ k := hx
  rw [homologyπ₀, Category.assoc, hx', ← Category.assoc]
  change ((K.iCyclesIso 0 0 (by simp) (d_zero_zero_eq_zero K)).inv ≫
    (K.iCyclesIso 0 0 (by simp) (d_zero_zero_eq_zero K)).hom) ≫ k = k
  rw [Iso.inv_hom_id, Category.id_comp]

end

theorem homologyπ₀_naturality {K L : ChainComplex C ℕ} (φ : K ⟶ L) :
    φ.f 0 ≫ homologyπ₀ L = homologyπ₀ K ≫ homologyMap φ 0 := by
  have : IsIso (K.iCycles 0) := K.isIso_iCycles 0 0 (by simp) (d_zero_zero_eq_zero K)
  rw [← cancel_epi (K.iCycles 0), ← Category.assoc, ← cyclesMap_i, Category.assoc,
    iCycles_homologyπ₀, ← Category.assoc, iCycles_homologyπ₀, homologyπ_naturality]

/-- **`H₀(φ)` is an isomorphism when degree-`0` cocycles extend uniquely along `φ₀`.** -/
theorem isIso_homologyMap_zero {K L : ChainComplex C ℕ} (φ : K ⟶ L)
    (h : ∀ (T : C) (k : K.X 0 ⟶ T), K.d 1 0 ≫ k = 0 →
      ∃! l : L.X 0 ⟶ T, L.d 1 0 ≫ l = 0 ∧ φ.f 0 ≫ l = k) :
    IsIso (homologyMap φ 0) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro T
  have hnat := homologyπ₀_naturality φ
  have hcoc : ∀ y : L.homology 0 ⟶ T, K.d 1 0 ≫ φ.f 0 ≫ homologyπ₀ L ≫ y = 0 := fun y => by
    rw [← Category.assoc, ← φ.comm 1 0, Category.assoc, ← Category.assoc (L.d 1 0), d_homologyπ₀,
      zero_comp, comp_zero]
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · simp only at hxy
    obtain ⟨l, -, hl⟩ := h T _ (hcoc x)
    have ex : homologyπ₀ L ≫ x = l := hl _ ⟨by rw [← Category.assoc, d_homologyπ₀, zero_comp], rfl⟩
    have ey : homologyπ₀ L ≫ y = l := hl _ ⟨by rw [← Category.assoc, d_homologyπ₀, zero_comp], by
      rw [← Category.assoc, hnat, Category.assoc, ← hxy, ← Category.assoc, ← hnat, Category.assoc]⟩
    exact (cancel_epi (homologyπ₀ L)).1 (ex.trans ey.symm)
  · have hk : K.d 1 0 ≫ homologyπ₀ K ≫ z = 0 := by
      rw [← Category.assoc, d_homologyπ₀, zero_comp]
    obtain ⟨l, ⟨hl0, hl1⟩, -⟩ := h T _ hk
    obtain ⟨x, hx⟩ := exists_homologyπ₀_desc L l hl0
    refine ⟨x, (cancel_epi (homologyπ₀ K)).1 ?_⟩
    simp only
    rw [← Category.assoc, ← hnat, Category.assoc, hx, hl1]

end StableAdams.ConnectiveComplexKTheory.HZ
