module

public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Relative homology of a filtered chain complex and its connecting map

* `HRel Fl p q n`: the concrete homology `Hₙ(F_p C / F_q C) = ker / im` of the relative quotients,
  with the class `hcl` of a relative cycle in `Cyc Fl p q n`;
* `delta : Hₙ(F_a/F_b) → H_{n-1}(F_b/F_c)`, the connecting map `δ[x] = [dx]` (`delta_hcl`);
* `firstPageEquiv_mkE`: the identification `firstPageEquiv` of the first page with
  `Hₙ(F_a/F_{a-1})` sends the class of `x` to its relative class; it is natural in filtered chain
  maps (`FilteredHom.firstPageEquiv_natural`);
* `homologyEquiv`: `HRel Fl p q n` is the Mathlib homology of the quotient chain complex
  `relComplex Fl p q`.
-/

open CategoryTheory

universe u

namespace StableAdams.ArithmeticFractureSquare.FilteredSpectral

open FieldDuality

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C)

/-- The relative quotient `F_p C_n / F_q C_n`. -/
abbrev RelQ (p q : ℤ) (n : ℕ) := SubQuot (Fl.F p n) (Fl.F q n)

/-- The differential of `F_p C / F_q C`, outgoing from degree `n`. -/
def dRel (p q : ℤ) (n : ℕ) : RelQ Fl p q n →ₗ[R] RelQ Fl p q (n - 1) :=
  Submodule.mapQ _ _ (dF Fl p n) fun x hx => Fl.d_mem q n x.1 hx

/-- The differential of `F_p C / F_q C`, incoming into degree `n`. -/
def dRelIn (p q : ℤ) (n : ℕ) : RelQ Fl p q (n + 1) →ₗ[R] RelQ Fl p q n :=
  Submodule.mapQ _ _ ((dI C n).restrict fun x hx => Fl.dI_mem p n x hx)
    fun x hx => Fl.dI_mem q n x.1 hx

/-- `Hₙ(F_p C / F_q C)`. -/
abbrev HRel (p q : ℤ) (n : ℕ) :=
  SubQuot (LinearMap.ker (dRel Fl p q n)) (LinearMap.range (dRelIn Fl p q n))

/-- `Hₙ(F_a/F_{a-1})` is literally the graded homology `HGr`. -/
theorem HRel_eq_HGr (a : ℤ) (n : ℕ) : HRel Fl a (a - 1) n = HGr Fl a n := rfl

theorem dO_dO (n : ℕ) (x : C.X n) : dO C (n - 1) (dO C n x) = 0 := by
  rcases n with _ | n
  · rw [dO_zero]
  · exact dO_dI C n x

/-- `{x ∈ F_p C_n | dx ∈ F_q C_{n-1}}`: representatives of cycles of `F_p C / F_q C`. -/
def Cyc (p q : ℤ) (n : ℕ) : Submodule R (C.X n) :=
  Fl.F p n ⊓ (Fl.F q (n - 1)).comap (dO C n)

theorem mem_ker_dRel {p q : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Cyc Fl p q n) :
    (Submodule.Quotient.mk ⟨x, hx.1⟩ : RelQ Fl p q n) ∈ LinearMap.ker (dRel Fl p q n) := by
  rw [LinearMap.mem_ker]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hx.2

/-- Representatives give homology classes of `F_p C / F_q C`. -/
def toHRel (p q : ℤ) (n : ℕ) : Cyc Fl p q n →ₗ[R] HRel Fl p q n :=
  ((LinearMap.range (dRelIn Fl p q n)).comap (LinearMap.ker (dRel Fl p q n)).subtype).mkQ ∘ₗ
    LinearMap.codRestrict (LinearMap.ker (dRel Fl p q n))
      (((Fl.F q n).comap (Fl.F p n).subtype).mkQ ∘ₗ Submodule.inclusion (fun _ hx => hx.1))
      (fun x => mem_ker_dRel Fl x.1 x.2)

/-- The class `[x] ∈ Hₙ(F_p C / F_q C)` of `x ∈ F_p C_n` with `dx ∈ F_q C_{n-1}`. -/
def hcl {p q : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Cyc Fl p q n) : HRel Fl p q n :=
  toHRel Fl p q n ⟨x, hx⟩

theorem hcl_def {p q : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Cyc Fl p q n) :
    hcl Fl x hx = Submodule.Quotient.mk ⟨Submodule.Quotient.mk ⟨x, hx.1⟩, mem_ker_dRel Fl x hx⟩ :=
  rfl

theorem toHRel_surjective (p q : ℤ) (n : ℕ) : Function.Surjective (toHRel Fl p q n) := by
  intro h
  obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  rw [LinearMap.mem_ker] at hg
  have hd : dO C n x ∈ Fl.F q (n - 1) :=
    (Submodule.Quotient.mk_eq_zero ((Fl.F q (n - 1)).comap (Fl.F p (n - 1)).subtype)
      (x := (⟨dO C n x, Fl.d_mem p n x hx⟩ : Fl.F p (n - 1)))).mp hg
  exact ⟨⟨x, hx, hd⟩, rfl⟩

theorem hcl_surjective {p q : ℤ} {n : ℕ} (h : HRel Fl p q n) :
    ∃ x hx, hcl Fl (p := p) (q := q) (n := n) x hx = h := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := toHRel_surjective Fl p q n h
  exact ⟨x, hx, rfl⟩

theorem hcl_sub {p q : ℤ} {n : ℕ} (x y : C.X n) (hx : x ∈ Cyc Fl p q n) (hy : y ∈ Cyc Fl p q n) :
    hcl Fl x hx - hcl Fl y hy = hcl Fl (x - y) (sub_mem hx hy) := rfl

/-- `[x] = 0` iff `x ≡ dw` modulo `F_q` for some `w ∈ F_p C_{n+1}`. -/
theorem hcl_eq_zero_iff {p q : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Cyc Fl p q n) :
    hcl Fl x hx = 0 ↔ ∃ w : C.X (n + 1), w ∈ Fl.F p (n + 1) ∧ dI C n w - x ∈ Fl.F q n := by
  rw [hcl_def, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨⟨w, hwF⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    change Submodule.Quotient.mk (⟨dI C n w, Fl.dI_mem p n w hwF⟩ : Fl.F p n) =
      Submodule.Quotient.mk ⟨x, hx.1⟩ at hw
    rw [Submodule.Quotient.eq] at hw
    exact ⟨w, hwF, hw⟩
  · rintro ⟨w, hwF, hw⟩
    refine ⟨Submodule.Quotient.mk ⟨w, hwF⟩, ?_⟩
    change Submodule.Quotient.mk (⟨dI C n w, Fl.dI_mem p n w hwF⟩ : Fl.F p n) =
      Submodule.Quotient.mk ⟨x, hx.1⟩
    exact (Submodule.Quotient.eq _).mpr hw

theorem hcl_neg {p q : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Cyc Fl p q n) :
    hcl Fl (-x) (neg_mem hx) = -hcl Fl x hx := rfl

theorem hcl_eq_zero_of_mem {p q : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Cyc Fl p q n)
    (hq : x ∈ Fl.F q n) : hcl Fl x hx = 0 :=
  (hcl_eq_zero_iff Fl x hx).mpr ⟨0, zero_mem _, by rw [map_zero, zero_sub]; exact neg_mem hq⟩

theorem hcl_dI_eq_zero {p q : ℤ} {n : ℕ} (w : C.X (n + 1)) (hw : w ∈ Fl.F p (n + 1))
    (hx : dI C n w ∈ Cyc Fl p q n) : hcl Fl (dI C n w) hx = 0 :=
  (hcl_eq_zero_iff Fl _ hx).mpr ⟨w, hw, by rw [sub_self]; exact zero_mem _⟩

theorem hcl_congr {p q : ℤ} {n : ℕ} {x y : C.X n} (h : x = y) (hx : x ∈ Cyc Fl p q n)
    (hy : y ∈ Cyc Fl p q n) : hcl Fl x hx = hcl Fl y hy := by
  subst h; rfl

/-- A linear map out of `Hₙ(F_p C / F_q C)`, determined on representatives. -/
noncomputable def HRel.desc {p q : ℤ} {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f : Cyc Fl p q n →ₗ[R] M) (hf : ∀ x hx, hcl Fl x hx = 0 → f ⟨x, hx⟩ = 0) :
    HRel Fl p q n →ₗ[R] M :=
  (LinearMap.ker (toHRel Fl p q n)).liftQ f (fun x hx => hf x.1 x.2 hx) ∘ₗ
    ((toHRel Fl p q n).quotKerEquivOfSurjective (toHRel_surjective Fl p q n)).symm.toLinearMap

theorem HRel.desc_hcl {p q : ℤ} {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f : Cyc Fl p q n →ₗ[R] M) (hf : ∀ x hx, hcl Fl x hx = 0 → f ⟨x, hx⟩ = 0) (x : C.X n)
    (hx : x ∈ Cyc Fl p q n) : HRel.desc Fl f hf (hcl Fl x hx) = f ⟨x, hx⟩ := by
  simp only [HRel.desc, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [show ((toHRel Fl p q n).quotKerEquivOfSurjective (toHRel_surjective Fl p q n)).symm
      (hcl Fl x hx) = Submodule.Quotient.mk ⟨x, hx⟩ from
    LinearEquiv.symm_apply_eq _ |>.mpr rfl]
  rfl

/-! ### Maps induced by inclusions of filtration pairs -/

/-! ### The connecting homomorphism -/

theorem dO_mem_Cyc {a b c : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Cyc Fl a b n) :
    dO C n x ∈ Cyc Fl b c (n - 1) := by
  refine ⟨hx.2, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, dO_dO]
  exact zero_mem _

/-- The connecting map on representatives: `x ↦ [dx]`. -/
def toDelta (a b c : ℤ) (n : ℕ) : Cyc Fl a b n →ₗ[R] HRel Fl b c (n - 1) :=
  toHRel Fl b c (n - 1) ∘ₗ (dO C n).restrict fun x hx => dO_mem_Cyc Fl x hx

theorem hcl_dO_eq_zero {b c : ℤ} {n : ℕ} (y : C.X n) (hy : y ∈ Fl.F b n)
    (h : dO C n y ∈ Cyc Fl b c (n - 1)) : hcl Fl (dO C n y) h = 0 := by
  rcases n with _ | m
  · exact hcl_eq_zero_of_mem Fl _ h (by rw [dO_zero]; exact zero_mem _)
  · exact hcl_dI_eq_zero Fl (n := m) y hy h

/-- The connecting homomorphism `Hₙ(F_a/F_b) → H_{n-1}(F_b/F_c)` of
`0 → F_b/F_c → F_a/F_c → F_a/F_b → 0`: lift a cycle to `x ∈ F_a C_n`, take `[dx]`. -/
noncomputable def delta (a b c : ℤ) (n : ℕ) : HRel Fl a b n →ₗ[R] HRel Fl b c (n - 1) :=
  HRel.desc Fl (toDelta Fl a b c n) (by
    intro x hx h
    obtain ⟨w, hw, hwx⟩ := (hcl_eq_zero_iff Fl x hx).mp h
    show hcl Fl (dO C n x) (dO_mem_Cyc (c := c) Fl x hx) = 0
    have hy : dI C n w - x ∈ Cyc Fl b b n := ⟨hwx, Fl.d_mem _ _ _ hwx⟩
    have he : dO C n x = -dO C n (dI C n w - x) := by
      rw [map_sub, dO_dI]; abel
    rw [hcl_congr Fl he _ (neg_mem (dO_mem_Cyc (c := c) Fl _ hy)), hcl_neg Fl _ (dO_mem_Cyc (c := c) Fl _ hy), neg_eq_zero]
    exact hcl_dO_eq_zero Fl _ hwx _)

theorem delta_hcl {a b c : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Cyc Fl a b n) :
    delta Fl a b c n (hcl Fl x hx) = hcl Fl (dO C n x) (dO_mem_Cyc Fl x hx) :=
  HRel.desc_hcl Fl _ _ x hx

/-! ### Exactness of `H(F_b/F_c) → H(F_a/F_c) → H(F_a/F_b) →δ H(F_b/F_c)` -/

/-! ### `d₁` is the connecting map -/

theorem firstPageEquiv_mkE (a : ℤ) (n : ℕ) (x : C.X n) (hx : x ∈ Zr Fl (0 + 1) a n) :
    firstPageEquiv Fl a n (mkE Fl x hx) = hcl Fl (p := a) (q := a - 1) x hx := rfl

/-! ### Remaining structure: `d ∘ d = 0` and naturality -/

section Naturality

variable {D : ChainComplex (ModuleCat.{u} R) ℕ} {Fl} {Gl : Filtration D} (Φ : FilteredHom Fl Gl)

theorem FilteredHom.mem_Cyc {p q : ℤ} {n : ℕ} {x : C.X n} (hx : x ∈ Cyc Fl p q n) :
    (Φ.φ.f n).hom x ∈ Cyc Gl p q n := by
  refine ⟨Φ.mem p n x hx.1, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  change (D.d n (n - 1)).hom ((Φ.φ.f n).hom x) ∈ _
  rw [chain_comm_apply]
  exact Φ.mem _ _ _ hx.2

/-- The induced map on relative homology. -/
noncomputable def FilteredHom.HRelMap (p q : ℤ) (n : ℕ) : HRel Fl p q n →ₗ[R] HRel Gl p q n :=
  HRel.desc Fl (toHRel Gl p q n ∘ₗ ((Φ.φ.f n).hom).restrict fun _ hx => Φ.mem_Cyc hx) (by
    intro x hx h
    obtain ⟨w, hw, hwx⟩ := (hcl_eq_zero_iff Fl x hx).mp h
    refine (hcl_eq_zero_iff Gl _ _).mpr ⟨(Φ.φ.f (n + 1)).hom w, Φ.mem _ _ _ hw, ?_⟩
    change (D.d (n + 1) n).hom ((Φ.φ.f (n + 1)).hom w) - (Φ.φ.f n).hom x ∈ _
    rw [chain_comm_apply, ← map_sub]
    exact Φ.mem _ _ _ hwx)

theorem FilteredHom.HRelMap_hcl {p q : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Cyc Fl p q n) :
    Φ.HRelMap p q n (hcl Fl x hx) = hcl Gl ((Φ.φ.f n).hom x) (Φ.mem_Cyc hx) :=
  HRel.desc_hcl Fl _ _ x hx

/-- Naturality of `E¹ ≃ H(F_a/F_{a-1})`. -/
theorem FilteredHom.firstPageEquiv_natural (a : ℤ) (n : ℕ) (e : E Fl 0 a n) :
    firstPageEquiv Gl a n (Φ.Emap 0 a n e) = Φ.HRelMap a (a - 1) n (firstPageEquiv Fl a n e) := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
  rw [Φ.Emap_mkE, firstPageEquiv_mkE, firstPageEquiv_mkE]
  exact (Φ.HRelMap_hcl (q := a - 1) x (show x ∈ Cyc Fl a (a - 1) n from hx)).symm

end Naturality

/-! ### Comparison with Mathlib's homology sequence -/

section Mathlib

theorem down_next' (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  rcases n with _ | n
  · simp [ComplexShape.next_eq_self']
  · simp

theorem Filtration.d_mem' (p : ℤ) (i j : ℕ) (x : C.X i) (hx : x ∈ Fl.F p i) :
    (C.d i j).hom x ∈ Fl.F p j := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · obtain rfl : j + 1 = i := h
    exact Fl.dI_mem p j x hx
  · rw [C.shape i j h]
    exact zero_mem _

/-- The differential `C_i → C_j` on `F_p/F_q`. -/
def relD (p q : ℤ) (i j : ℕ) : RelQ Fl p q i →ₗ[R] RelQ Fl p q j :=
  Submodule.mapQ _ _ ((C.d i j).hom.restrict fun x hx => Fl.d_mem' p i j x hx)
    fun x hx => Fl.d_mem' q i j x.1 hx

theorem relD_mk (p q : ℤ) (i j : ℕ) (x : C.X i) (hx : x ∈ Fl.F p i) :
    relD Fl p q i j (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨(C.d i j).hom x, Fl.d_mem' p i j x hx⟩ := rfl

/-- The Mathlib chain complex `F_p C / F_q C`. -/
noncomputable def relComplex (p q : ℤ) : ChainComplex (ModuleCat.{u} R) ℕ where
  X n := ModuleCat.of R (RelQ Fl p q n)
  d i j := ModuleCat.ofHom (relD Fl p q i j)
  shape i j h := by
    ext ⟨x, hx⟩
    simp only [LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_ofHom,
      Submodule.mkQ_apply]
    rw [relD_mk, Submodule.Quotient.mk_eq_zero]
    show (C.d i j).hom x ∈ Fl.F q j
    rw [C.shape i j h]
    exact zero_mem _
  d_comp_d' i j k _ _ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_ofHom,
      Submodule.mkQ_apply, ModuleCat.hom_comp]
    rw [relD_mk, relD_mk, Submodule.Quotient.mk_eq_zero]
    show (C.d j k).hom ((C.d i j).hom x) ∈ Fl.F q k
    have h := congrArg (fun φ => ModuleCat.Hom.hom φ x) (C.d_comp_d i j k)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
    rw [h]
    exact zero_mem _

variable {a b c : ℤ}

section Elementwise

variable (K : ChainComplex (ModuleCat.{u} R) ℕ)

theorem iCycles_injective' (n : ℕ) : Function.Injective (K.iCycles n).hom :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

theorem homologyπ_surjective' (n : ℕ) : Function.Surjective (K.homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- The homology class of a cycle is zero iff the cycle is a boundary. -/
theorem homologyπ_eq_zero_iff' (n : ℕ) (z : K.cycles n) :
    (K.homologyπ n).hom z = 0 ↔ (K.iCycles n).hom z ∈ LinearMap.range (K.d (n + 1) n).hom := by
  have hι : Function.Injective (K.homologyι n).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have he : Function.Injective
      (K.opcyclesIsoSc' (n + 1) n (n - 1) (by simp) (down_next' n)).hom.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [← hι.eq_iff, map_zero]
  have h1 : (K.homologyι n).hom ((K.homologyπ n).hom z) =
      (K.pOpcycles n).hom ((K.iCycles n).hom z) :=
    congrArg (fun φ => ModuleCat.Hom.hom φ z) (K.homology_π_ι n)
  erw [h1]
  rw [← he.eq_iff, map_zero]
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ ((K.iCycles n).hom z))
    (K.pOpcycles_opcyclesIsoSc'_hom (n + 1) n (n - 1) (by simp) (down_next' n))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h2
  erw [h2]
  exact ShortComplex.moduleCat_pOpcycles_eq_zero_iff _ _

end Elementwise

/-- A representative `x ∈ F_p C_n` with `dx ∈ F_q` as an element of `F_p C_n / F_q C_n`. -/
noncomputable def relRep (p q : ℤ) (n : ℕ) : Cyc Fl p q n →ₗ[R] (relComplex Fl p q).X n :=
  ((Fl.F q n).comap (Fl.F p n).subtype).mkQ ∘ₗ Submodule.inclusion (fun _ hx => hx.1)

theorem relD_relRep (p q : ℤ) (n : ℕ) (x : Cyc Fl p q n) :
    relD Fl p q n (n - 1) (relRep Fl p q n x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr x.2.2

/-- Representatives as cycles of the Mathlib complex `F_p/F_q`. -/
noncomputable def cycMap (p q : ℤ) (n : ℕ) :
    ModuleCat.of R (Cyc Fl p q n) ⟶ (relComplex Fl p q).cycles n :=
  (relComplex Fl p q).liftCycles (ModuleCat.ofHom (relRep Fl p q n)) (n - 1) (down_next' n) (by
    ext x
    exact relD_relRep Fl p q n x)

theorem iCycles_cycMap (p q : ℤ) (n : ℕ) (x : Cyc Fl p q n) :
    ((relComplex Fl p q).iCycles n).hom ((cycMap Fl p q n).hom x) = relRep Fl p q n x :=
  congrArg (fun φ : ModuleCat.of R (Cyc Fl p q n) ⟶ (relComplex Fl p q).X n => φ.hom x)
    ((relComplex Fl p q).liftCycles_i (ModuleCat.ofHom (relRep Fl p q n)) (n - 1) (down_next' n)
      (by ext x; exact relD_relRep Fl p q n x))

theorem relRep_mem_range_iff {p q : ℤ} {n : ℕ} (x : Cyc Fl p q n) :
    relRep Fl p q n x ∈ LinearMap.range ((relComplex Fl p q).d (n + 1) n).hom ↔
      hcl Fl x.1 x.2 = 0 := by
  rw [hcl_eq_zero_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨⟨w, hwF⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    change Submodule.Quotient.mk (⟨dI C n w, _⟩ : Fl.F p n) =
      Submodule.Quotient.mk ⟨x.1, x.2.1⟩ at hw
    exact ⟨w, hwF, (Submodule.Quotient.eq ((Fl.F q n).comap (Fl.F p n).subtype)).mp hw⟩
  · rintro ⟨w, hwF, hw⟩
    exact ⟨Submodule.Quotient.mk ⟨w, hwF⟩,
      (Submodule.Quotient.eq ((Fl.F q n).comap (Fl.F p n).subtype)).mpr hw⟩

/-- The comparison map from the concrete homology to Mathlib's homology. -/
noncomputable def toMathlibHomology (p q : ℤ) (n : ℕ) :
    HRel Fl p q n →ₗ[R] (relComplex Fl p q).homology n :=
  HRel.desc Fl (cycMap Fl p q n ≫ (relComplex Fl p q).homologyπ n).hom (by
    intro x hx h
    change ((relComplex Fl p q).homologyπ n).hom ((cycMap Fl p q n).hom ⟨x, hx⟩) = 0
    rw [homologyπ_eq_zero_iff', iCycles_cycMap]
    exact (relRep_mem_range_iff Fl ⟨x, hx⟩).mpr h)

theorem toMathlibHomology_hcl {p q : ℤ} {n : ℕ} (x : C.X n) (hx : x ∈ Cyc Fl p q n) :
    toMathlibHomology Fl p q n (hcl Fl x hx) =
      ((relComplex Fl p q).homologyπ n).hom ((cycMap Fl p q n).hom ⟨x, hx⟩) :=
  HRel.desc_hcl Fl _ _ x hx

theorem toMathlibHomology_bijective (p q : ℤ) (n : ℕ) :
    Function.Bijective (toMathlibHomology Fl p q n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hcl_surjective Fl y
    rw [LinearMap.mem_ker, toMathlibHomology_hcl, homologyπ_eq_zero_iff', iCycles_cycMap] at hy
    exact (Submodule.mem_bot R).mpr ((relRep_mem_range_iff Fl ⟨x, hx⟩).mp hy)
  · intro h
    obtain ⟨z, rfl⟩ := homologyπ_surjective' _ n h
    obtain ⟨⟨x, hxF⟩, hz⟩ := Submodule.Quotient.mk_surjective _
      (((relComplex Fl p q).iCycles n).hom z)
    have hd := congrArg (fun φ => ModuleCat.Hom.hom φ z) ((relComplex Fl p q).iCycles_d n (n - 1))
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hd
    rw [← hz] at hd
    have hx : x ∈ Cyc Fl p q n :=
      ⟨hxF, (Submodule.Quotient.mk_eq_zero ((Fl.F q (n - 1)).comap (Fl.F p (n - 1)).subtype)).mp hd⟩
    refine ⟨hcl Fl x hx, ?_⟩
    rw [toMathlibHomology_hcl]
    congr 1
    apply iCycles_injective'
    rw [iCycles_cycMap, ← hz]
    rfl

/-- `Hₙ(F_p/F_q)` (concrete) `≃` Mathlib's `(F_p/F_q).homology n`. -/
noncomputable def homologyEquiv (p q : ℤ) (n : ℕ) :
    HRel Fl p q n ≃ₗ[R] (relComplex Fl p q).homology n :=
  LinearEquiv.ofBijective _ (toMathlibHomology_bijective Fl p q n)

end Mathlib

/-! ### The bundled statement -/

end StableAdams.ArithmeticFractureSquare.FilteredSpectral
