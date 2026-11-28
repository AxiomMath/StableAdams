module

public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

/-!
# Degreewise convergence of the spectral sequence of a filtered chain complex

Under the first-quadrant hypotheses `F_a C = 0` for `a < 0` and `F_n C_n = C_n`:

* the pages `E^{r+1}_{a,n}` vanish for `a < 0` and for `a > n` (first quadrant);
* for `a ≤ r ≤ s` the identity on representatives is a surjection `E^{r+1}_{a,n} ↠ E^{s+1}_{a,n}`
  (`stageMap`), and the abutment `E^∞_{a,n} := E^{n+2}_{a,n}` is identified with
  `F_aHₙ/F_{a-1}Hₙ` by sending a surviving cycle to its homology class (`EinfEquiv`);
* the left edge: the image of `Hₙ(F_0 C) → Hₙ(C)` is `F_0Hₙ(C)`, and this map factors through
  `E²_{0,n} ↠ E^∞_{0,n} ≅ F_0Hₙ(C)` (`leftEdge_factor`);
* the bottom row: the permanent part `E^∞_{n,n} ↪ E²_{n,n}` (`rowIncl`, `permPart`), and for a
  filtered chain map to a complex whose spectral sequence is concentrated on the bottom row from
  page two, identifying the source bottom row with `H(D)`, the homology map has image the permanent
  part and kernel `F_{n-1}Hₙ(C)` (`rowConcentrated_range_ker`).

Here the page index `r` denotes page `r + 1` and `n` is the total degree, so the row is `b = n - a`.
-/

open CategoryTheory

universe u

namespace StableAdams.ArithmeticFractureSquare.FilteredSpectral

open FieldDuality

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ} (Fl : Filtration C)

/-! ### First-quadrant vanishing -/

section Vanishing

variable {Fl}

/-- Pages vanish to the left of the first quadrant. -/
theorem E_eq_zero_of_neg (hF : FirstQuadrant Fl) {r : ℕ} {a : ℤ} {n : ℕ} (ha : a < 0)
    (e : E Fl r a n) : e = 0 := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
  have hx0 : x = 0 := by
    have := hx.1
    rw [hF.neg a ha n] at this
    exact (Submodule.mem_bot R).mp this
  subst hx0
  exact (mkE_eq_zero Fl _ _).mpr (zero_mem _)

/-- Pages vanish below the first quadrant (`b = n - a < 0`). -/
theorem E_eq_zero_of_gt (hF : FirstQuadrant Fl) {r : ℕ} {a : ℤ} {n : ℕ} (ha : (n : ℤ) < a)
    (e : E Fl r a n) : e = 0 := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
  refine (mkE_eq_zero Fl _ _).mpr (Zr_le_Bd Fl ⟨?_, Fl.F_congr (by push_cast; ring) hx.2⟩)
  rw [hF.F_top (by omega)]
  trivial

/-- If a page vanishes at `(a, n)`, so does the next one. -/
theorem E_eq_zero_succ {r : ℕ} {a : ℤ} {n : ℕ} (h : ∀ e : E Fl r a n, e = 0)
    (e : E Fl (r + 1) a n) : e = 0 := by
  apply (nextPageEquiv Fl r a n).injective
  rw [map_zero]
  obtain ⟨⟨f, hf⟩, hfe⟩ := Submodule.Quotient.mk_surjective _ (nextPageEquiv Fl r a n e)
  rw [← hfe]
  have : (⟨f, hf⟩ : LinearMap.ker (dr Fl r a n)) = 0 := Subtype.ext (h f)
  rw [this, Submodule.Quotient.mk_zero]

theorem E_eq_zero_of_le {r s : ℕ} {a : ℤ} {n : ℕ} (hrs : r ≤ s) (h : ∀ e : E Fl r a n, e = 0) :
    ∀ e : E Fl s a n, e = 0 := by
  induction s, hrs using Nat.le_induction with
  | base => exact h
  | succ s _ ih => exact E_eq_zero_succ ih

end Vanishing

/-! ### Stabilization and the abutment -/

section Stable

variable {Fl}

theorem mem_Zr_of_cycle {r : ℕ} {p : ℤ} {n : ℕ} {x : C.X n} (hxF : x ∈ Fl.F p n)
    (hx : dO C n x = 0) : x ∈ Zr Fl r p n :=
  ⟨hxF, by rw [SetLike.mem_coe, Submodule.mem_comap, hx]; exact zero_mem _⟩

theorem Zr_stable (hF : FirstQuadrant Fl) {r s : ℕ} {a : ℤ} {n : ℕ} (har : a ≤ r) (x : C.X n)
    (hx : x ∈ Zr Fl (r + 1) a n) : x ∈ Zr Fl (s + 1) a n :=
  mem_Zr_of_cycle hx.1 (dO_eq_zero_of_mem_Zr hF har hx)

theorem Bd_stable (hF : FirstQuadrant Fl) {r s : ℕ} {a : ℤ} {n : ℕ} (har : a ≤ r) (hrs : r ≤ s) :
    Bd Fl r a n ≤ Bd Fl s a n := by
  refine sup_le ?_ ?_
  · intro x hx
    have h0 : dO C n x = 0 := by
      have := hx.2
      rw [SetLike.mem_coe, Submodule.mem_comap, hF.neg _ (by omega)] at this
      exact (Submodule.mem_bot R).mp this
    exact Submodule.mem_sup_left (mem_Zr_of_cycle hx.1 h0)
  · rintro _ ⟨y, hy, rfl⟩
    exact Submodule.mem_sup_right
      ⟨y, ⟨Fl.mono (by omega) _ hy.1, Fl.F_congr (by ring) hy.2⟩, rfl⟩

/-- For `a ≤ r ≤ s`, the identity on representatives `E^{r+1}_{a,n} → E^{s+1}_{a,n}` (no outgoing
differentials leave column `a` from page `a + 1` on). -/
def stageMap (hF : FirstQuadrant Fl) {r s : ℕ} {a : ℤ} {n : ℕ} (har : a ≤ r) (hrs : r ≤ s) :
    E Fl r a n →ₗ[R] E Fl s a n :=
  Submodule.mapQ _ _ (Submodule.inclusion fun x hx => Zr_stable hF har x hx)
    fun _ hx => Bd_stable hF har hrs hx

theorem stageMap_mkE (hF : FirstQuadrant Fl) {r s : ℕ} {a : ℤ} {n : ℕ} (har : a ≤ r)
    (hrs : r ≤ s) (x : C.X n) (hx : x ∈ Zr Fl (r + 1) a n) :
    stageMap hF har hrs (mkE Fl x hx) = mkE Fl x (Zr_stable hF har x hx) := rfl

theorem stageMap_surjective (hF : FirstQuadrant Fl) {r s : ℕ} {a : ℤ} {n : ℕ} (har : a ≤ r)
    (hrs : r ≤ s) : Function.Surjective (stageMap hF (n := n) har hrs) := by
  intro e
  obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
  exact ⟨mkE Fl x (Zr_anti Fl (by omega) a n hx), rfl⟩

/-- The convergence isomorphism on a representative: the class of the surviving cycle. -/
theorem convergenceEquiv_mkE (hF : FirstQuadrant Fl) (r : ℕ) (a : ℤ) (n : ℕ) (har : a ≤ r)
    (hrn : (n : ℤ) + 1 ≤ a + r) (x : C.X n) (hx : x ∈ Zr Fl (r + 1) a n) :
    convergenceEquiv Fl hF r a n har hrn (mkE Fl x hx) =
      Submodule.Quotient.mk ⟨hcls x (dO_eq_zero_of_mem_Zr hF har hx), mem_FH _ _ hx.1⟩ := rfl

variable (Fl) in
/-- The abutment `E^∞_{a,n}`, realized as the page `E^{n+2}_{a,n}` (stable for `0 ≤ a ≤ n + 1`). -/
abbrev Einf (a : ℤ) (n : ℕ) := E Fl (n + 1) a n

/-- `filtered-chain-degreewise-convergence`: `E^∞_{a,n} ≅ F_aHₙ(C)/F_{a-1}Hₙ(C)`, a surviving cycle
going to its homology class. -/
noncomputable def EinfEquiv (hF : FirstQuadrant Fl) (a : ℤ) (n : ℕ) (h0 : 0 ≤ a)
    (ha : a ≤ (n : ℤ) + 1) : Einf Fl a n ≃ₗ[R] SubQuot (FH Fl a n) (FH Fl (a - 1) n) :=
  convergenceEquiv Fl hF (n + 1) a n (by push_cast; omega) (by push_cast; omega)

theorem EinfEquiv_mkE (hF : FirstQuadrant Fl) (a : ℤ) (n : ℕ) (h0 : 0 ≤ a)
    (ha : a ≤ (n : ℤ) + 1) (x : C.X n) (hx : x ∈ Zr Fl (n + 1 + 1) a n) :
    EinfEquiv hF a n h0 ha (mkE Fl x hx) = Submodule.Quotient.mk
      ⟨hcls x (dO_eq_zero_of_mem_Zr hF (by push_cast; omega) hx), mem_FH _ _ hx.1⟩ := rfl

end Stable

/-! ### Naturality -/

section Naturality

variable {D : ChainComplex (ModuleCat.{u} R) ℕ} {Fl} {Gl : Filtration D} (Φ : FilteredHom Fl Gl)

theorem FilteredHom.dO_map (n : ℕ) (x : C.X n) :
    dO D n ((Φ.φ.f n).hom x) = (Φ.φ.f (n - 1)).hom (dO C n x) :=
  chain_comm_apply Φ.φ n (n - 1) x

theorem FilteredHom.dI_map (n : ℕ) (x : C.X (n + 1)) :
    dI D n ((Φ.φ.f (n + 1)).hom x) = (Φ.φ.f n).hom (dI C n x) :=
  chain_comm_apply Φ.φ (n + 1) n x

theorem FilteredHom.map_cycle {n : ℕ} {x : C.X n} (hx : dO C n x = 0) :
    dO D n ((Φ.φ.f n).hom x) = 0 := by
  rw [Φ.dO_map, hx, map_zero]

/-- The induced map `Hₙ(C) → Hₙ(D)`. -/
noncomputable def FilteredHom.Hmap (n : ℕ) : Hc C n →ₗ[R] Hc D n :=
  Submodule.mapQ _ _ (((Φ.φ.f n).hom).restrict fun _ hx =>
      LinearMap.mem_ker.mpr (Φ.map_cycle (LinearMap.mem_ker.mp hx))) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨(Φ.φ.f (n + 1)).hom y, (Φ.dI_map n y).trans (congrArg _ hy)⟩)

theorem FilteredHom.Hmap_hcls {n : ℕ} (x : C.X n) (hx : dO C n x = 0) :
    Φ.Hmap n (hcls x hx) = hcls ((Φ.φ.f n).hom x) (Φ.map_cycle hx) := rfl

end Naturality

/-! ### The left edge -/

section LeftEdge

/-- `d` restricted to `F_p`, incoming into degree `n`. -/
def dFIn (p : ℤ) (n : ℕ) : Fl.F p (n + 1) →ₗ[R] Fl.F p n :=
  (dI C n).restrict fun x hx => Fl.dI_mem p n x hx

/-- `Hₙ(F_p C)`, the homology of the subcomplex `F_p C`. -/
abbrev HF (p : ℤ) (n : ℕ) := SubQuot (LinearMap.ker (dF Fl p n)) (LinearMap.range (dFIn Fl p n))

theorem dO_eq_zero_of_mem_ker_dF {p : ℤ} {n : ℕ} {x : Fl.F p n}
    (hx : x ∈ LinearMap.ker (dF Fl p n)) : dO C n x.1 = 0 :=
  congrArg Subtype.val (LinearMap.mem_ker.mp hx)

theorem mem_ker_dF {p : ℤ} {n : ℕ} (x : C.X n) (hxF : x ∈ Fl.F p n) (hx : dO C n x = 0) :
    (⟨x, hxF⟩ : Fl.F p n) ∈ LinearMap.ker (dF Fl p n) :=
  LinearMap.mem_ker.mpr (Subtype.ext hx)

/-- The class in `Hₙ(F_p C)` of a cycle lying in `F_p C_n`. -/
def hclsF {p : ℤ} {n : ℕ} (x : C.X n) (hxF : x ∈ Fl.F p n) (hx : dO C n x = 0) : HF Fl p n :=
  Submodule.Quotient.mk ⟨⟨x, hxF⟩, mem_ker_dF Fl x hxF hx⟩

theorem hclsF_surjective {p : ℤ} {n : ℕ} (h : HF Fl p n) :
    ∃ x hxF hx, hclsF Fl (p := p) (n := n) x hxF hx = h := by
  obtain ⟨⟨⟨x, hxF⟩, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  exact ⟨x, hxF, dO_eq_zero_of_mem_ker_dF Fl hx, rfl⟩

/-- `Hₙ(F_p C) → Hₙ(C)`, induced by the inclusion `F_p C ⊆ C`. -/
noncomputable def HFincl (p : ℤ) (n : ℕ) : HF Fl p n →ₗ[R] Hc C n :=
  Submodule.mapQ _ _ (LinearMap.codRestrict (LinearMap.ker (dO C n))
      ((Fl.F p n).subtype ∘ₗ (LinearMap.ker (dF Fl p n)).subtype)
      fun x => LinearMap.mem_ker.mpr (dO_eq_zero_of_mem_ker_dF Fl x.2)) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨y.1, congrArg Subtype.val hy⟩)

theorem HFincl_hclsF {p : ℤ} {n : ℕ} (x : C.X n) (hxF : x ∈ Fl.F p n) (hx : dO C n x = 0) :
    HFincl Fl p n (hclsF Fl x hxF hx) = hcls x hx := rfl

/-- `filtered-chain-degreewise-convergence` (edge): the image of `Hₙ(F_p C) → Hₙ(C)` is `F_pHₙ(C)`. -/
theorem range_HFincl (p : ℤ) (n : ℕ) : LinearMap.range (HFincl Fl p n) = FH Fl p n := by
  ext h
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨x, hxF, hx, rfl⟩ := hclsF_surjective Fl g
    exact mem_FH x hx hxF
  · rintro ⟨⟨x, hx⟩, hxF, rfl⟩
    exact ⟨hclsF Fl x hxF (LinearMap.mem_ker.mp hx), rfl⟩

theorem HFincl_mem_FH {p : ℤ} {n : ℕ} (y : HF Fl p n) : HFincl Fl p n y ∈ FH Fl p n := by
  rw [← range_HFincl]
  exact ⟨y, rfl⟩

/-- `Hₙ(F_p C) → E^{r+1}_{p,n}`: a cycle of `F_p C_n` is a permanent representative. -/
noncomputable def HFtoE (r : ℕ) (p : ℤ) (n : ℕ) : HF Fl p n →ₗ[R] E Fl r p n :=
  Submodule.mapQ _ _ (LinearMap.codRestrict (Zr Fl (r + 1) p n)
      ((Fl.F p n).subtype ∘ₗ (LinearMap.ker (dF Fl p n)).subtype)
      fun x => mem_Zr_of_cycle x.1.2 (dO_eq_zero_of_mem_ker_dF Fl x.2)) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    change x.1 ∈ Bd Fl r p n
    have hxy : x.1 = dI C n y.1 := (congrArg Subtype.val hy).symm
    rw [hxy]
    exact Submodule.mem_sup_right ⟨y.1, ⟨Fl.mono (by omega) _ y.2,
      Fl.F_congr (by ring) (Fl.d_mem p (n + 1) y.1 y.2)⟩, rfl⟩)

theorem HFtoE_hclsF (r : ℕ) {p : ℤ} {n : ℕ} (x : C.X n) (hxF : x ∈ Fl.F p n)
    (hx : dO C n x = 0) : HFtoE Fl r p n (hclsF Fl x hxF hx) = mkE Fl x (mem_Zr_of_cycle hxF hx) :=
  rfl

variable {Fl}

/-- `F_0Hₙ/F_{-1}Hₙ ≅ F_0Hₙ`, since `F_{-1}Hₙ = 0`. -/
noncomputable def FHzeroEquiv (hF : FirstQuadrant Fl) (n : ℕ) :
    SubQuot (FH Fl 0 n) (FH Fl (0 - 1) n) ≃ₗ[R] FH Fl 0 n :=
  Submodule.quotEquivOfEqBot _ (by
    rw [FH_neg hF (a := 0 - 1) (by norm_num), Submodule.comap_bot, Submodule.ker_subtype])

/-- The edge map `E²_{0,n} ↠ E^∞_{0,n}` (column `0` has no outgoing differentials). -/
noncomputable def leftEdgeProj (hF : FirstQuadrant Fl) (n : ℕ) : E Fl 1 0 n →ₗ[R] Einf Fl 0 n :=
  stageMap hF (r := 1) (s := n + 1) (by norm_num) (by omega)

theorem leftEdgeProj_surjective (hF : FirstQuadrant Fl) (n : ℕ) :
    Function.Surjective (leftEdgeProj hF n) :=
  stageMap_surjective hF _ _

/-- The left edge `E^∞_{0,n} ≅ F_0Hₙ(C)`. -/
noncomputable def leftEdgeEquiv (hF : FirstQuadrant Fl) (n : ℕ) : Einf Fl 0 n ≃ₗ[R] FH Fl 0 n :=
  (EinfEquiv hF 0 n le_rfl (by omega)).trans (FHzeroEquiv hF n)

/-- `filtered-chain-degreewise-convergence` (left edge): `Hₙ(F_0 C) → Hₙ(C)` factors as
`Hₙ(F_0 C) → E²_{0,n} ↠ E^∞_{0,n} ≅ F_0Hₙ(C) ⊆ Hₙ(C)`. -/
theorem leftEdge_factor (hF : FirstQuadrant Fl) (n : ℕ) (y : HF Fl 0 n) :
    ((leftEdgeEquiv hF n (leftEdgeProj hF n (HFtoE Fl 1 0 n y)) : FH Fl 0 n) : Hc C n) =
      HFincl Fl 0 n y := by
  obtain ⟨x, hxF, hx, rfl⟩ := hclsF_surjective Fl y
  rfl

end LeftEdge

/-! ### The bottom row -/

section BottomRow

variable {Fl}

theorem Bd_row (hF : FirstQuadrant Fl) {r s : ℕ} {n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    Bd Fl s n n ≤ Bd Fl r n n := by
  refine sup_le (fun x hx => Submodule.mem_sup_left (Zr_anti Fl hrs _ n hx)) ?_
  rintro _ ⟨y, -, rfl⟩
  refine Submodule.mem_sup_right ⟨y, ⟨?_, ?_⟩, rfl⟩
  · rw [hF.F_top (by omega)]
    trivial
  · rw [SetLike.mem_coe, Submodule.mem_comap, hF.F_top (by omega)]
    trivial

theorem Bd_row_of_mem (hF : FirstQuadrant Fl) {r s : ℕ} {n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    {x : C.X n} (hx : x ∈ Zr Fl (s + 1) n n) (hB : x ∈ Bd Fl r n n) : x ∈ Bd Fl s n n := by
  obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp hB
  obtain ⟨y, -, rfl⟩ := ht
  have hdz : dO C n z = dO C n x := by
    rw [← hzt, map_add, dO_dI, add_zero]
  rw [← hzt]
  refine Submodule.add_mem_sup ⟨hz.1, ?_⟩ ⟨y, ⟨?_, ?_⟩, rfl⟩
  · rw [SetLike.mem_coe, Submodule.mem_comap, hdz]
    exact Fl.F_congr (by push_cast; ring) hx.2
  · rw [hF.F_top (by omega)]
    trivial
  · rw [SetLike.mem_coe, Submodule.mem_comap, hF.F_top (by omega)]
    trivial

/-- On the bottom row `b = 0` from page two there are no incoming differentials, so
`E^{s+1}_{n,n} ⊆ E^{r+1}_{n,n}` for `1 ≤ r ≤ s`, the identity on representatives. -/
def rowIncl (hF : FirstQuadrant Fl) {r s : ℕ} {n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    E Fl s n n →ₗ[R] E Fl r n n :=
  Submodule.mapQ _ _ (Submodule.inclusion (Zr_anti Fl (by omega) _ n))
    fun _ hx => Bd_row hF hr hrs hx

theorem rowIncl_mkE (hF : FirstQuadrant Fl) {r s : ℕ} {n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (x : C.X n) (hx : x ∈ Zr Fl (s + 1) n n) :
    rowIncl hF hr hrs (mkE Fl x hx) = mkE Fl x (Zr_anti Fl (by omega) _ n hx) := rfl

theorem rowIncl_injective (hF : FirstQuadrant Fl) {r s : ℕ} {n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    Function.Injective (rowIncl hF (n := n) hr hrs) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro e he
  obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
  rw [LinearMap.mem_ker, rowIncl_mkE, mkE_eq_zero] at he
  exact (Submodule.mem_bot R).mpr ((mkE_eq_zero Fl x hx).mpr (Bd_row_of_mem hF hr hrs hx he))

theorem rowIncl_comp (hF : FirstQuadrant Fl) {r s t : ℕ} {n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hst : s ≤ t) :
    rowIncl hF hr hrs ∘ₗ rowIncl hF (hr.trans hrs) hst = rowIncl hF (n := n) hr (hrs.trans hst) := by
  ext ⟨x, hx⟩
  rfl

variable (Fl) in
/-- The permanent part `E^∞_{n,n} ⊆ E²_{n,n}` of the bottom row. -/
def permPart (hF : FirstQuadrant Fl) (n : ℕ) : Submodule R (E Fl 1 n n) :=
  LinearMap.range (rowIncl hF (r := 1) (s := n + 1) (n := n) le_rfl (by omega))

theorem mem_permPart_iff (hF : FirstQuadrant Fl) (n : ℕ) (e : E Fl 1 n n) :
    e ∈ permPart Fl hF n ↔
      ∃ (x : C.X n) (hxF : x ∈ Fl.F n n) (hx : dO C n x = 0),
        mkE Fl x (mem_Zr_of_cycle hxF hx) = e := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl f
    exact ⟨x, hx.1, dO_eq_zero_of_mem_Zr hF (by push_cast; omega) hx, rfl⟩
  · rintro ⟨x, hxF, hx, rfl⟩
    exact ⟨mkE Fl x (mem_Zr_of_cycle hxF hx), rfl⟩

/-- One step of degeneration: if the target of `d_{r+1}` out of `(n, n)` vanishes, the inclusion
`E^{r+2}_{n,n} ⊆ E^{r+1}_{n,n}` is onto. -/
theorem rowIncl_succ_surjective (hF : FirstQuadrant Fl) {r : ℕ} {n : ℕ} (hr : 1 ≤ r)
    (hvan : ∀ e : E Fl r ((n : ℤ) - (r + 1)) (n - 1), e = 0) :
    Function.Surjective (rowIncl hF (r := r) (s := r + 1) (n := n) hr (by omega)) := by
  intro e
  obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
  have hd := hvan (dr Fl r n n (mkE Fl x hx))
  rw [dr_mkE, mkE_eq_zero] at hd
  rcases n with _ | m
  · refine ⟨mkE Fl x ⟨hx.1, ?_⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, dO_zero]
    exact zero_mem _
  · obtain ⟨w, hw, hxw⟩ : ∃ w : C.X (m + 1), w ∈ Zr Fl r (((m + 1 : ℕ) : ℤ) - 1) (m + 1) ∧
        dO C (m + 1) x - dO C (m + 1) w ∈
          Fl.F (((m + 1 : ℕ) : ℤ) - ((r + 1 + 1 : ℕ) : ℤ)) (m + 1 - 1) := by
      obtain ⟨z, hz, t, ht, hzt⟩ := Submodule.mem_sup.mp hd
      obtain ⟨y, hy, rfl⟩ := ht
      refine ⟨y, ⟨Fl.F_congr (by push_cast; ring) hy.1, Fl.F_congr (by push_cast; ring) hy.2⟩, ?_⟩
      have hdy : dO C (m + 1) x - dO C (m + 1) y = z := by
        rw [← hzt]
        exact add_sub_cancel_right z (dI C m y)
      rw [hdy]
      exact Fl.F_congr (by push_cast; ring) hz.1
    have hxy : x - w ∈ Zr Fl (r + 1 + 1) ((m + 1 : ℕ) : ℤ) (m + 1) := by
      refine ⟨?_, ?_⟩
      · rw [hF.F_top le_rfl]
        trivial
      · rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
        exact hxw
    refine ⟨mkE Fl (x - w) hxy, ?_⟩
    rw [rowIncl_mkE, mkE_eq_iff, show x - w - x = -w by abel]
    exact neg_mem (Zr_le_Bd Fl hw)

/-- Bottom-row concentration from page two. -/
def RowConcentrated (Fl : Filtration C) : Prop :=
  ∀ (a : ℤ) (m : ℕ), a ≠ m → ∀ e : E Fl 1 a m, e = 0

theorem RowConcentrated.eq_zero {hrow : RowConcentrated Fl} {r : ℕ} (hr : 1 ≤ r) {a : ℤ} {m : ℕ}
    (ha : a ≠ m) (e : E Fl r a m) : e = 0 :=
  E_eq_zero_of_le hr (hrow a m ha) e

theorem rowIncl_surjective_of_row (hF : FirstQuadrant Fl) (hrow : RowConcentrated Fl) {n : ℕ} :
    ∀ s (hs : 1 ≤ s), Function.Surjective (rowIncl hF (r := 1) (s := s) (n := n) le_rfl hs) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro e
    obtain ⟨x, hx, rfl⟩ := mkE_surjective Fl e
    exact ⟨mkE Fl x hx, rfl⟩
  | succ s hs ih =>
    rw [← rowIncl_comp hF le_rfl hs (Nat.le_succ s)]
    exact ih.comp (rowIncl_succ_surjective hF hs
      (RowConcentrated.eq_zero (hrow := hrow) hs (by omega)))

theorem FH_le_of_E_eq_zero (hF : FirstQuadrant Fl) (r : ℕ) (a : ℤ) (n : ℕ) (har : a ≤ r)
    (hrn : (n : ℤ) + 1 ≤ a + r) (h : ∀ e : E Fl r a n, e = 0) : FH Fl a n ≤ FH Fl (a - 1) n := by
  intro g hg
  have h0 : (Submodule.Quotient.mk ⟨g, hg⟩ : SubQuot (FH Fl a n) (FH Fl (a - 1) n)) = 0 := by
    rw [← (convergenceEquiv Fl hF r a n har hrn).apply_symm_apply (Submodule.Quotient.mk ⟨g, hg⟩),
      h ((convergenceEquiv Fl hF r a n har hrn).symm _), map_zero]
  exact (Submodule.Quotient.mk_eq_zero
    (Submodule.comap (FH Fl a n).subtype (FH Fl (a - 1) n))).mp h0

/-- Under bottom-row concentration, `F_{k-1}Hₙ = 0` for `k ≤ n`. -/
theorem FH_eq_bot_of_row (hF : FirstQuadrant Fl) (hrow : RowConcentrated Fl) (n : ℕ) :
    ∀ k : ℕ, k ≤ n → FH Fl ((k : ℤ) - 1) n = ⊥
  | 0, _ => FH_neg hF (by norm_num) n
  | k + 1, hk => by
    rw [eq_bot_iff, ← FH_eq_bot_of_row hF hrow n k (by omega),
      show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring]
    exact FH_le_of_E_eq_zero hF (n + 1) k n (by push_cast; omega) (by push_cast; omega)
      (RowConcentrated.eq_zero (hrow := hrow) (by omega) (by omega))

/-- `F_nHₙ/F_{n-1}Hₙ ≅ Hₙ` under bottom-row concentration. -/
noncomputable def topQuotEquiv (hF : FirstQuadrant Fl) (hrow : RowConcentrated Fl) (n : ℕ) :
    SubQuot (FH Fl n n) (FH Fl ((n : ℤ) - 1) n) ≃ₗ[R] Hc C n :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [FH_eq_bot_of_row hF hrow n n le_rfl, Submodule.comap_bot, Submodule.ker_subtype])).trans
    (LinearEquiv.ofTop _ (FH_top hF n))

/-- For a spectral sequence concentrated on the bottom row from page two, the identification
`E²_{n,0} ≅ E^∞_{n,0} ≅ F_nHₙ/F_{n-1}Hₙ = Hₙ`. -/
noncomputable def rowEquiv (hF : FirstQuadrant Fl) (hrow : RowConcentrated Fl) (n : ℕ) :
    E Fl 1 n n ≃ₗ[R] Hc C n :=
  (LinearEquiv.ofBijective (rowIncl hF (r := 1) (s := n + 1) (n := n) le_rfl (by omega))
      ⟨rowIncl_injective hF _ _, rowIncl_surjective_of_row hF hrow _ _⟩).symm.trans
    ((EinfEquiv hF n n (by omega) (by omega)).trans (topQuotEquiv hF hrow n))

theorem rowEquiv_mkE (hF : FirstQuadrant Fl) (hrow : RowConcentrated Fl) {n : ℕ} (x : C.X n)
    (hxF : x ∈ Fl.F n n) (hx : dO C n x = 0) :
    rowEquiv hF hrow n (mkE Fl x (mem_Zr_of_cycle hxF hx)) = hcls x hx := by
  rw [rowEquiv, LinearEquiv.trans_apply]
  have : (LinearEquiv.ofBijective (rowIncl hF (r := 1) (s := n + 1) (n := n) le_rfl (by omega))
      ⟨rowIncl_injective hF _ _, rowIncl_surjective_of_row hF hrow _ _⟩).symm
        (mkE Fl x (mem_Zr_of_cycle hxF hx)) = mkE Fl x (mem_Zr_of_cycle hxF hx) := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [this]
  rfl

variable {D : ChainComplex (ModuleCat.{u} R) ℕ} {Gl : Filtration D} (Φ : FilteredHom Fl Gl)

/-- The bottom-row comparison `E²_{n,0}(C) → E²_{n,0}(D) ≅ Hₙ(D)`. -/
noncomputable def FilteredHom.bottomRowMap (hG : FirstQuadrant Gl) (hrow : RowConcentrated Gl)
    (n : ℕ) : E Fl 1 n n →ₗ[R] Hc D n :=
  (rowEquiv hG hrow n).toLinearMap ∘ₗ Φ.Emap 1 n n

theorem FilteredHom.bottomRowMap_mkE (hG : FirstQuadrant Gl) (hrow : RowConcentrated Gl) {n : ℕ}
    (x : C.X n) (hxF : x ∈ Fl.F n n) (hx : dO C n x = 0) :
    Φ.bottomRowMap hG hrow n (mkE Fl x (mem_Zr_of_cycle hxF hx)) = Φ.Hmap n (hcls x hx) :=
  rowEquiv_mkE hG hrow _ (Φ.mem _ _ _ hxF) (Φ.map_cycle hx)

/-- `filtered-chain-degreewise-convergence` (bottom row): if the target spectral sequence is
concentrated on the row `b = 0` from page two and the source bottom row
`E²_{n,0}(C) → E²_{n,0}(D) ≅ Hₙ(D)` is injective, then the homology map `Hₙ(C) → Hₙ(D)` has image
the permanent part `E^∞_{n,0}(C) ⊆ E²_{n,0}(C)` (under this map) and kernel `F_{n-1}Hₙ(C)`. -/
theorem FilteredHom.rowConcentrated_range_ker (hF : FirstQuadrant Fl) (hG : FirstQuadrant Gl)
    (hrow : RowConcentrated Gl) (n : ℕ) (hι : Function.Injective (Φ.bottomRowMap hG hrow n)) :
    LinearMap.range (Φ.Hmap n) = (permPart Fl hF n).map (Φ.bottomRowMap hG hrow n) ∧
      LinearMap.ker (Φ.Hmap n) = FH Fl ((n : ℤ) - 1) n := by
  constructor
  · ext h
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ g
      have hx0 : dO C n x = 0 := LinearMap.mem_ker.mp hx
      have hxF : x ∈ Fl.F n n := by rw [hF.top n]; trivial
      exact ⟨mkE Fl x (mem_Zr_of_cycle hxF hx0),
        (mem_permPart_iff hF n _).mpr ⟨x, hxF, hx0, rfl⟩, Φ.bottomRowMap_mkE hG hrow x hxF hx0⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, hxF, hx0, rfl⟩ := (mem_permPart_iff hF n e).mp he
      exact ⟨hcls x hx0, (Φ.bottomRowMap_mkE hG hrow x hxF hx0).symm⟩
  · ext h
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    have hx0 : dO C n x = 0 := LinearMap.mem_ker.mp hx
    have hxF : x ∈ Fl.F n n := by rw [hF.top n]; trivial
    change Φ.Hmap n (hcls x hx0) = 0 ↔ hcls x hx0 ∈ FH Fl ((n : ℤ) - 1) n
    have hZ : x ∈ Zr Fl (n + 1 + 1) (n : ℤ) n := mem_Zr_of_cycle hxF hx0
    rw [← Φ.bottomRowMap_mkE hG hrow x hxF hx0, ← map_zero (Φ.bottomRowMap hG hrow n),
      hι.eq_iff, show mkE Fl x (mem_Zr_of_cycle hxF hx0) =
        rowIncl hF (r := 1) (s := n + 1) le_rfl (by omega) (mkE Fl x hZ) from rfl,
      ← map_zero (rowIncl hF (r := 1) (s := n + 1) (n := n) le_rfl (by omega)),
      (rowIncl_injective hF _ _).eq_iff,
      ← (EinfEquiv hF n n (by omega) (by omega)).map_eq_zero_iff, EinfEquiv_mkE,
      Submodule.Quotient.mk_eq_zero]
    rfl

/-- The same, with the source bottom row identified with `H(D)` (an isomorphism). -/
theorem FilteredHom.rowConcentrated_range_ker' (hF : FirstQuadrant Fl) (hG : FirstQuadrant Gl)
    (hrow : RowConcentrated Gl) (n : ℕ) (hι : Function.Bijective (Φ.bottomRowMap hG hrow n)) :
    LinearMap.range (Φ.Hmap n) = (permPart Fl hF n).map (Φ.bottomRowMap hG hrow n) ∧
      LinearMap.ker (Φ.Hmap n) = FH Fl ((n : ℤ) - 1) n :=
  Φ.rowConcentrated_range_ker hF hG hrow n hι.1

end BottomRow

/-! ### Naturality of the left edge -/

/-! ### The bundled statement -/

end StableAdams.ArithmeticFractureSquare.FilteredSpectral
