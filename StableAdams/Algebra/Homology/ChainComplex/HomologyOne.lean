module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

@[expose] public section

/-!
# First homology of a chain complex with vanishing degree `0`

For a chain complex `K` (indexed by `ℕ`) with `K.X 0 = 0`, the map `π₁ K : K.X 1 ⟶ H₁(K)` is a cokernel of
`d : K.X 2 ⟶ K.X 1` (`homologyπ₁`, `d_homologyπ₁`, `exists_homologyπ₁_desc`, epi). Consequently
(**`isIso_homologyMap_one`**): a chain map `φ : K ⟶ L` of such complexes induces an isomorphism on `H₁` as soon as
every degree-`1` "cocycle" `k : K.X 1 ⟶ T` (`d ≫ k = 0`) extends uniquely along `φ₁` to a cocycle of `L`.
-/

open CategoryTheory Limits HomologicalComplex

universe v u

namespace StableAdams.ConnectiveComplexKTheory.HZ

variable {C : Type u} [Category.{v} C] [Abelian C]

section

variable (K : ChainComplex C ℕ) (hK : IsZero (K.X 0))
include hK

theorem d_one_zero_eq_zero : K.d 1 0 = 0 := hK.eq_of_tgt _ _

/-- `K.X 1 ⟶ H₁(K)`. -/
noncomputable def homologyπ₁ : K.X 1 ⟶ K.homology 1 :=
  (K.iCyclesIso 1 0 (by simp) (d_one_zero_eq_zero K hK)).inv ≫ K.homologyπ 1

theorem iCycles_homologyπ₁ : K.iCycles 1 ≫ homologyπ₁ K hK = K.homologyπ 1 := by
  rw [homologyπ₁, ← Category.assoc]
  have : K.iCycles 1 ≫ (K.iCyclesIso 1 0 (by simp) (d_one_zero_eq_zero K hK)).inv = 𝟙 _ :=
    (K.iCyclesIso 1 0 (by simp) (d_one_zero_eq_zero K hK)).hom_inv_id
  rw [this, Category.id_comp]

theorem d_homologyπ₁ : K.d 2 1 ≫ homologyπ₁ K hK = 0 := by
  rw [← K.toCycles_i 2 1, Category.assoc, iCycles_homologyπ₁, toCycles_comp_homologyπ]

instance epi_homologyπ₁ : Epi (homologyπ₁ K hK) := by
  rw [homologyπ₁]
  infer_instance

theorem exists_homologyπ₁_desc {T : C} (k : K.X 1 ⟶ T) (hk : K.d 2 1 ≫ k = 0) :
    ∃ x : K.homology 1 ⟶ T, homologyπ₁ K hK ≫ x = k := by
  have hc := K.homologyIsCokernel 2 1 (by simp)
  have h0 : K.toCycles 2 1 ≫ K.iCycles 1 ≫ k = 0 := by rw [← Category.assoc, toCycles_i, hk]
  obtain ⟨x, hx⟩ := CokernelCofork.IsColimit.desc' hc (K.iCycles 1 ≫ k) h0
  refine ⟨x, ?_⟩
  have hx' : K.homologyπ 1 ≫ x = K.iCycles 1 ≫ k := hx
  rw [homologyπ₁, Category.assoc, hx', ← Category.assoc]
  change ((K.iCyclesIso 1 0 (by simp) (d_one_zero_eq_zero K hK)).inv ≫
    (K.iCyclesIso 1 0 (by simp) (d_one_zero_eq_zero K hK)).hom) ≫ k = k
  rw [Iso.inv_hom_id, Category.id_comp]

end

theorem homologyπ₁_naturality {K L : ChainComplex C ℕ} (φ : K ⟶ L) (hK : IsZero (K.X 0)) (hL : IsZero (L.X 0)) :
    φ.f 1 ≫ homologyπ₁ L hL = homologyπ₁ K hK ≫ homologyMap φ 1 := by
  have : IsIso (K.iCycles 1) := K.isIso_iCycles 1 0 (by simp) (d_one_zero_eq_zero K hK)
  rw [← cancel_epi (K.iCycles 1), ← Category.assoc, ← cyclesMap_i, Category.assoc,
    iCycles_homologyπ₁, ← Category.assoc, iCycles_homologyπ₁, homologyπ_naturality]

/-- **`H₁(φ)` is an isomorphism when degree-`1` cocycles extend uniquely along `φ₁`.** -/
theorem isIso_homologyMap_one {K L : ChainComplex C ℕ} (φ : K ⟶ L) (hK : IsZero (K.X 0))
    (hL : IsZero (L.X 0))
    (h : ∀ (T : C) (k : K.X 1 ⟶ T), K.d 2 1 ≫ k = 0 →
      ∃! l : L.X 1 ⟶ T, L.d 2 1 ≫ l = 0 ∧ φ.f 1 ≫ l = k) :
    IsIso (homologyMap φ 1) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro T
  have hnat := homologyπ₁_naturality φ hK hL
  have hcoc : ∀ y : L.homology 1 ⟶ T, K.d 2 1 ≫ φ.f 1 ≫ homologyπ₁ L hL ≫ y = 0 := fun y => by
    rw [← Category.assoc, ← φ.comm 2 1, Category.assoc, ← Category.assoc (L.d 2 1), d_homologyπ₁,
      zero_comp, comp_zero]
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · simp only at hxy
    obtain ⟨l, -, hl⟩ := h T _ (hcoc x)
    have ex : homologyπ₁ L hL ≫ x = l := hl _ ⟨by rw [← Category.assoc, d_homologyπ₁, zero_comp], rfl⟩
    have ey : homologyπ₁ L hL ≫ y = l := hl _ ⟨by rw [← Category.assoc, d_homologyπ₁, zero_comp], by
      rw [← Category.assoc, hnat, Category.assoc, ← hxy, ← Category.assoc, ← hnat, Category.assoc]⟩
    exact (cancel_epi (homologyπ₁ L hL)).1 (ex.trans ey.symm)
  · have hk : K.d 2 1 ≫ homologyπ₁ K hK ≫ z = 0 := by
      rw [← Category.assoc, d_homologyπ₁, zero_comp]
    obtain ⟨l, ⟨hl0, hl1⟩, -⟩ := h T _ hk
    obtain ⟨x, hx⟩ := exists_homologyπ₁_desc L hL l hl0
    refine ⟨x, (cancel_epi (homologyπ₁ K hK)).1 ?_⟩
    simp only
    rw [← Category.assoc, ← hnat, Category.assoc, hx, hl1]

end StableAdams.ConnectiveComplexKTheory.HZ
