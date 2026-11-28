module

public import StableAdams.Algebra.Homology.TotalComplex.MappingCone
public import StableAdams.Algebra.Homology.TotalComplex.Staircase
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The staircase lemma with a degree bound

The staircase induction `Staircase.stair` in total degree `m + 1` only uses column acyclicity at the
positions `(p, q)` with `p + q = m + 1`. Here the column hypotheses are required only in total
degrees `≤ D`:

* `ColAcyc0Le D`, `ColAcycSLe D`: column cocycles at positions `(p, q)` with `p + q ≤ D` die after
  refinement;
* **`tot_acyclic_zeroLe`**, **`tot_acyclic_succLe`**: total cocycles of degree `≤ D` die;
* `ColInj0Le`, `ColInjSLe` (germ injectivity of the column maps at positions of total degree `≤ D`),
  `ColSurj0Lt`, `ColSurjSLt` (germ surjectivity at positions of total degree `< D`);
* **`coneColAcyc0Le`**, **`coneColAcycSLe`**: under those, the cone columns are germ-acyclic at
  positions of total degree `≤ D`.
-/

noncomputable section

universe v

open CategoryTheory

namespace StableAdams.EtaleHomotopyType

namespace Diag

namespace Staircase

section stair

variable {J : Type*} [Category J] {X : J → ℕ → ℕ → Type*} [∀ j p q, AddCommGroup (X j p q)]
  {dh : ∀ j p q, X j p q →+ X j (p + 1) q} {dv : ∀ j p q, X j p q →+ X j p (q + 1)}
  {res : ∀ {j j' : J} (_f : j' ⟶ j) (p q : ℕ), X j p q →+ X j' p q}

variable (dv res) in
/-- Column cocycles in degree `0` die after refinement, in columns `p ≤ D`. -/
def ColAcyc0Le (D : ℕ) : Prop :=
  ∀ (j : J) (p : ℕ), p ≤ D → ∀ x : X j p 0, dv j p 0 x = 0 → ∃ (j' : J) (f : j' ⟶ j), res f p 0 x = 0

variable (dv res) in
/-- Column cocycles at positions `(p, q + 1)` with `p + q + 1 ≤ D` become boundaries after
refinement. -/
def ColAcycSLe (D : ℕ) : Prop :=
  ∀ (j : J) (p q : ℕ), p + q + 1 ≤ D → ∀ x : X j p (q + 1), dv j p (q + 1) x = 0 →
    ∃ (j' : J) (f : j' ⟶ j) (w : X j' p q), res f p (q + 1) x = dv j' p q w

/-- **The bounded staircase lemma in degree `0`.** -/
theorem tot_acyclic_zeroLe {D : ℕ} (h0 : ColAcyc0Le dv res D) {j : J} (ψ : Tot X j 0)
    (hψ : δT dh dv j 0 ψ = 0) : ∃ (j' : J) (f : j' ⟶ j), resT res f 0 ψ = 0 := by
  have hv : dv j 0 0 (ψ ⟨(0, 0), rfl⟩) = 0 := by
    have := congrFun hψ ⟨(0, 1), rfl⟩
    simpa [δT, hc, vc] using this
  obtain ⟨j', f, hf⟩ := h0 j 0 (Nat.zero_le _) _ hv
  refine ⟨j', f, ?_⟩
  funext ⟨⟨p, q⟩, h⟩
  have hp : p = 0 := by simp at h; omega
  have hq : q = 0 := by simp at h; omega
  subst hp hq
  exact hf

variable (hres_dh : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    res f (p + 1) q (dh j p q x) = dh j' p q (res f p q x))
  (hres_dv : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    res f p (q + 1) (dv j p q x) = dv j' p q (res f p q x))
  (hres_comp : ∀ {j j' j'' : J} (g : j'' ⟶ j') (f : j' ⟶ j) p q (x : X j p q),
    res (g ≫ f) p q x = res g p q (res f p q x))
  (hdh : ∀ j p q (x : X j p q), dh j (p + 1) q (dh j p q x) = 0)
  (hdv : ∀ j p q (x : X j p q), dv j p (q + 1) (dv j p q x) = 0)
  (hcomm : ∀ j p q (x : X j p q), dh j p (q + 1) (dv j p q x) = dv j (p + 1) q (dh j p q x))

include hres_dh hres_dv hres_comp hdh hdv hcomm in
/-- The bounded staircase induction. -/
theorem stairLe {D : ℕ} (hS : ColAcycSLe dv res D) (h0 : ColAcyc0Le dv res D) (m : ℕ)
    (hmD : m + 1 ≤ D) :
    ∀ (k p : ℕ), p + k = m + 2 → ∀ {j : J} (ψ : Tot X j (m + 1)), δT dh dv j (m + 1) ψ = 0 →
      (∀ (r s : ℕ) (h : r + s = m + 1), r < p → ψ ⟨(r, s), h⟩ = 0) →
      ∃ (j' : J) (f : j' ⟶ j) (ω : Tot X j' m), resT res f (m + 1) ψ = δT dh dv j' m ω := by
  intro k
  induction k with
  | zero =>
    intro p hp j ψ _ hz
    refine ⟨j, 𝟙 j, 0, ?_⟩
    have hψ : ψ = 0 := funext fun ⟨⟨r, s⟩, h⟩ => hz r s h (by simp at h; omega)
    rw [hψ, map_zero, map_zero]
  | succ k ih =>
    intro p hp j ψ hψ hz
    obtain ⟨q, hq⟩ : ∃ q, p + q = m + 1 := ⟨m + 1 - p, by omega⟩
    have hv : dv j p q (ψ ⟨(p, q), hq⟩) = 0 := by
      have e := congrFun hψ ⟨(p, q + 1), by omega⟩
      simp only [δT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at e
      have hc0 : hc dh ψ p (q + 1) (by omega) = 0 := by
        rcases p with _ | p
        · rfl
        · change dh j p (q + 1) (ψ ⟨(p, q + 1), by omega⟩) = 0
          rw [hz p (q + 1) (by omega) (by omega), map_zero]
      rw [hc0, zero_add] at e
      have e' : vc dv ψ p (q + 1) (by omega) = dv j p q (ψ ⟨(p, q), hq⟩) := rfl
      rw [e'] at e
      have hsq : ((-1 : ℤ) ^ p) * ((-1 : ℤ) ^ p) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      have := congrArg (fun t => ((-1 : ℤ) ^ p) • t) e
      simpa [smul_smul, hsq] using this
    rcases q with _ | q'
    · obtain ⟨j', f, hf⟩ := h0 j p (by omega) _ hv
      obtain ⟨j'', g, ω, hω⟩ := ih (p + 1) (by omega) (resT res f (m + 1) ψ)
        (by rw [← resT_δT hres_dh hres_dv, hψ, map_zero]) (by
          intro r s h hr
          change res f r s (ψ ⟨(r, s), h⟩) = 0
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
          · rw [hz r s h hr, map_zero]
          · obtain rfl : s = 0 := by omega
            exact hf)
      exact ⟨j'', g ≫ f, ω, by rw [resT_comp hres_comp]; exact hω⟩
    · obtain ⟨j', f, w, hw⟩ := hS j p q' (by omega) _ hv
      let i₀ : AD m := ⟨(p, q'), by omega⟩
      let ω₀ : Tot X j' m := Pi.single i₀ (((-1 : ℤ) ^ p) • w)
      have hω₀ : ∀ (r s : ℕ) (h : r + s = m), (r, s) ≠ (p, q') → ω₀ ⟨(r, s), h⟩ = 0 :=
        fun r s h hne => Pi.single_eq_of_ne (fun e => hne (congrArg Subtype.val e)) _
      have hδ : ∀ (r s : ℕ) (h : r + s = m + 1), r < p → δT dh dv j' m ω₀ ⟨(r, s), h⟩ = 0 := by
        intro r s h hr
        simp only [δT, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have h1 : hc dh ω₀ r s h = 0 := by
          rcases r with _ | r
          · rfl
          · change dh j' r s (ω₀ ⟨(r, s), by omega⟩) = 0
            rw [hω₀ r s _ (by intro e; simp at e; omega), map_zero]
        have h2 : vc dv ω₀ r s h = 0 := by
          rcases s with _ | s
          · rfl
          · change dv j' r s (ω₀ ⟨(r, s), by omega⟩) = 0
            rw [hω₀ r s _ (by intro e; simp at e; omega), map_zero]
        rw [h1, h2, smul_zero, add_zero]
      have hδp : δT dh dv j' m ω₀ ⟨(p, q' + 1), hq⟩ = dv j' p q' w := by
        simp only [δT, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have h1 : hc dh ω₀ p (q' + 1) hq = 0 := by
          rcases p with _ | p
          · rfl
          · change dh j' p (q' + 1) (ω₀ ⟨(p, q' + 1), by omega⟩) = 0
            rw [hω₀ p (q' + 1) _ (by intro e; simp at e), map_zero]
        have h2 : vc dv ω₀ p (q' + 1) hq = dv j' p q' (((-1 : ℤ) ^ p) • w) := by
          change dv j' p q' (ω₀ i₀) = _
          exact congrArg _ (Pi.single_eq_same i₀ _)
        have hsq : ((-1 : ℤ) ^ p) * ((-1 : ℤ) ^ p) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; simp
        rw [h1, h2, zero_add, map_zsmul, smul_smul, hsq, one_smul]
      let ψ' : Tot X j' (m + 1) := resT res f (m + 1) ψ - δT dh dv j' m ω₀
      obtain ⟨j'', g, ω, hω⟩ := ih (p + 1) (by omega) ψ'
        (by
          simp only [ψ', map_sub]
          rw [← resT_δT hres_dh hres_dv, hψ, map_zero, δT_δT hdh hdv hcomm, sub_zero]) (by
          intro r s h hr
          change res f r s (ψ ⟨(r, s), h⟩) - δT dh dv j' m ω₀ ⟨(r, s), h⟩ = 0
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
          · rw [hz r s h hr, map_zero, hδ r s h hr, sub_zero]
          · obtain rfl : s = q' + 1 := by omega
            rw [hδp, ← hw, sub_self])
      refine ⟨j'', g ≫ f, ω + resT res g m ω₀, ?_⟩
      rw [resT_comp hres_comp, map_add, ← resT_δT hres_dh hres_dv, ← hω]
      simp only [ψ', map_sub, sub_add_cancel]

include hres_dh hres_dv hres_comp hdh hdv hcomm in
/-- **The bounded staircase lemma in positive degree `m + 1 ≤ D`.** -/
theorem tot_acyclic_succLe {D : ℕ} (hS : ColAcycSLe dv res D) (h0 : ColAcyc0Le dv res D) {m : ℕ}
    (hmD : m + 1 ≤ D) {j : J} (ψ : Tot X j (m + 1)) (hψ : δT dh dv j (m + 1) ψ = 0) :
    ∃ (j' : J) (f : j' ⟶ j) (ω : Tot X j' m), resT res f (m + 1) ψ = δT dh dv j' m ω :=
  stairLe hres_dh hres_dv hres_comp hdh hdv hcomm hS h0 m hmD (m + 2) 0 (by omega) ψ hψ
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))

end stair

/-! ### Bounded germ isomorphisms of columns and the cone -/

section cone

variable {J : Type*} [Category J] {X Y : J → ℕ → ℕ → Type v} [∀ j p q, AddCommGroup (X j p q)]
  [∀ j p q, AddCommGroup (Y j p q)]
  {dvX : ∀ j p q, X j p q →+ X j p (q + 1)} {dvY : ∀ j p q, Y j p q →+ Y j p (q + 1)}
  {resX : ∀ {j j' : J} (_f : j' ⟶ j) (p q : ℕ), X j p q →+ X j' p q}
  {resY : ∀ {j j' : J} (_f : j' ⟶ j) (p q : ℕ), Y j p q →+ Y j' p q}
  {g : ∀ j p q, Y j p q →+ X j p q}

variable (dvX dvY resX resY g)

/-- Germ surjectivity of the column maps in degree `0`, columns `p < D`. -/
def ColSurj0Lt (D : ℕ) : Prop := ∀ (j : J) (p : ℕ), p < D → ∀ x : X j p 0, dvX j p 0 x = 0 →
  ∃ (j' : J) (f : j' ⟶ j) (y : Y j' p 0), dvY j' p 0 y = 0 ∧ resX f p 0 x = g j' p 0 y

/-- Germ surjectivity of the column maps at positions `(p, q + 1)` with `p + q + 1 < D`. -/
def ColSurjSLt (D : ℕ) : Prop := ∀ (j : J) (p q : ℕ), p + q + 1 < D →
  ∀ x : X j p (q + 1), dvX j p (q + 1) x = 0 →
  ∃ (j' : J) (f : j' ⟶ j) (y : Y j' p (q + 1)) (w : X j' p q), dvY j' p (q + 1) y = 0 ∧
    resX f p (q + 1) x = g j' p (q + 1) y + dvX j' p q w

/-- Germ injectivity of the column maps in degree `0`, columns `p ≤ D`. -/
def ColInj0Le (D : ℕ) : Prop := ∀ (j : J) (p : ℕ), p ≤ D → ∀ y : Y j p 0, dvY j p 0 y = 0 →
  g j p 0 y = 0 → ∃ (j' : J) (f : j' ⟶ j), resY f p 0 y = 0

/-- Germ injectivity of the column maps at positions `(p, q + 1)` with `p + q + 1 ≤ D`. -/
def ColInjSLe (D : ℕ) : Prop := ∀ (j : J) (p q : ℕ), p + q + 1 ≤ D →
  ∀ (y : Y j p (q + 1)) (x : X j p q),
  dvY j p (q + 1) y = 0 → g j p (q + 1) y = dvX j p q x →
    ∃ (j' : J) (f : j' ⟶ j) (y' : Y j' p q), resY f p (q + 1) y = dvY j' p q y'

variable {dvX dvY resX resY g}

variable (hresX_dv : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    resX f p (q + 1) (dvX j p q x) = dvX j' p q (resX f p q x))
  (hresX_comp : ∀ {j j' j'' : J} (g' : j'' ⟶ j') (f : j' ⟶ j) p q (x : X j p q),
    resX (g' ≫ f) p q x = resX g' p q (resX f p q x))
  (hresY_dv : ∀ {j j' : J} (f : j' ⟶ j) p q (y : Y j p q),
    resY f p (q + 1) (dvY j p q y) = dvY j' p q (resY f p q y))
  (hresY_comp : ∀ {j j' j'' : J} (g' : j'' ⟶ j') (f : j' ⟶ j) p q (y : Y j p q),
    resY (g' ≫ f) p q y = resY g' p q (resY f p q y))
  (hg_res : ∀ {j j' : J} (f : j' ⟶ j) p q (y : Y j p q),
    resX f p q (g j p q y) = g j' p q (resY f p q y))

/-- **Bounded germ-acyclicity of the cone columns in degree `0`.** -/
theorem coneColAcyc0Le {D : ℕ} (hI0 : ColInj0Le dvY resY g D) :
    ColAcyc0Le (coneDv dvX dvY g) (coneRes resX resY) D := by
  intro j p hp z hz
  have h1 : dvY j p 0 z = 0 := congrArg Prod.fst hz
  have h2 : ((-1 : ℤ) ^ p) • g j p 0 z = 0 := congrArg Prod.snd hz
  have h2' : g j p 0 z = 0 := by
    have := congrArg (((-1 : ℤ) ^ p) • ·) h2
    simpa [smul_smul, sgn_sq] using this
  obtain ⟨j', f, hf⟩ := hI0 j p hp z h1 h2'
  exact ⟨j', f, hf⟩

include hg_res hresX_dv hresY_dv hresX_comp hresY_comp in
/-- **Bounded germ-acyclicity of the cone columns in positive degree**: at positions of total
degree `≤ D`, from injectivity at total degrees `≤ D` and surjectivity at total degrees `< D`. -/
theorem coneColAcycSLe {D : ℕ}
    (hg_dv : ∀ j p q (y : Y j p q), g j p (q + 1) (dvY j p q y) = dvX j p q (g j p q y))
    (hIS : ColInjSLe dvX dvY resY g D) (hS0 : ColSurj0Lt dvX dvY resX g D)
    (hSS : ColSurjSLt dvX dvY resX g D) :
    ColAcycSLe (coneDv dvX dvY g) (coneRes resX resY) D := by
  intro j p q hpq z hz
  obtain ⟨y, x⟩ := z
  set s : ℤ := (-1 : ℤ) ^ p with hs
  have hss : s * s = 1 := sgn_sq p
  have h1 : dvY j p (q + 1) y = 0 := congrArg Prod.fst hz
  have h2 : s • g j p (q + 1) y - dvX j p q x = 0 := congrArg Prod.snd hz
  have h2' : dvX j p q x = s • g j p (q + 1) y := (sub_eq_zero.1 h2).symm
  have hgy : g j p (q + 1) y = dvX j p q (s • x) := by
    rw [map_zsmul, h2', smul_smul, hss, one_smul]
  obtain ⟨j1, f1, y', hy'⟩ := hIS j p q hpq y (s • x) h1 hgy
  set u : X j1 p q := resX f1 p q x - s • g j1 p q y' with hu
  have hdu : dvX j1 p q u = 0 := by
    rw [hu, map_sub, map_zsmul, ← hresX_dv, h2', map_zsmul, hg_res, ← hg_dv, ← hy', sub_self]
  rcases q with _ | q'
  · obtain ⟨j2, f2, yh, hyh, hres⟩ := hS0 j1 p (by omega) u hdu
    refine ⟨j2, f2 ≫ f1, ((resY f2 p 0 y' + s • yh : Y j2 p 0) : Cone X Y j2 p 0), Prod.ext ?_ ?_⟩
    · show resY (f2 ≫ f1) p 1 y = dvY j2 p 0 (resY f2 p 0 y' + s • yh)
      rw [hresY_comp, hy', hresY_dv, map_add, map_zsmul, hyh, smul_zero, add_zero]
    · show resX (f2 ≫ f1) p 0 x = s • g j2 p 0 (resY f2 p 0 y' + s • yh)
      have hx : resX f1 p 0 x = u + s • g j1 p 0 y' := by rw [hu, sub_add_cancel]
      rw [hresX_comp, hx, map_add, hres, map_zsmul, hg_res, map_add, map_zsmul, smul_add,
        smul_smul, hss, one_smul, add_comm]
  · obtain ⟨j2, f2, yh, wh, hyh, hres⟩ := hSS j1 p q' (by omega) u hdu
    refine ⟨j2, f2 ≫ f1,
      ((resY f2 p (q' + 1) y' + s • yh, -wh) : Y j2 p (q' + 1) × X j2 p q'), Prod.ext ?_ ?_⟩
    · show resY (f2 ≫ f1) p (q' + 2) y = dvY j2 p (q' + 1) (resY f2 p (q' + 1) y' + s • yh)
      rw [hresY_comp, hy', hresY_dv, map_add, map_zsmul, hyh, smul_zero, add_zero]
    · show resX (f2 ≫ f1) p (q' + 1) x =
        s • g j2 p (q' + 1) (resY f2 p (q' + 1) y' + s • yh) - dvX j2 p q' (-wh)
      have hx : resX f1 p (q' + 1) x = u + s • g j1 p (q' + 1) y' := by rw [hu, sub_add_cancel]
      rw [hresX_comp, hx, map_add, hres, map_zsmul, hg_res, map_add, map_zsmul, smul_add,
        smul_smul, hss, one_smul, map_neg, sub_neg_eq_add]
      abel

end cone

end Staircase

end Diag

end StableAdams.EtaleHomotopyType
