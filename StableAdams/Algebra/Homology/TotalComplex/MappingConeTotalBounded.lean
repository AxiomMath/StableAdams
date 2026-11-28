module

public import StableAdams.Algebra.Homology.TotalComplex.StaircaseBounded
public import StableAdams.Algebra.Homology.TotalComplex.MappingConeTotal
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Germ comparison of total complexes with a degree bound

With germ injectivity of the column maps at positions of total degree `≤ D` and germ surjectivity
at total degree `< D`:

* `totSurjSLe`, `totSurj0Le`: the total map is germ surjective in degrees `N` with `N + 1 ≤ D`;
* `totInjSLe`, `totInj0Le`: the total map is germ injective in degrees `N ≤ D`.

The cone total complex is germ-acyclic in degrees `≤ D` by `tot_acyclic_succLe`.
-/

noncomputable section

universe v

open CategoryTheory

namespace StableAdams.EtaleHomotopyType

namespace Diag

namespace Staircase

variable {J : Type*} [Category J] {X Y : J → ℕ → ℕ → Type v} [∀ j p q, AddCommGroup (X j p q)]
  [∀ j p q, AddCommGroup (Y j p q)]
  {dhX : ∀ j p q, X j p q →+ X j (p + 1) q} {dvX : ∀ j p q, X j p q →+ X j p (q + 1)}
  {dhY : ∀ j p q, Y j p q →+ Y j (p + 1) q} {dvY : ∀ j p q, Y j p q →+ Y j p (q + 1)}
  {resX : ∀ {j j' : J} (_f : j' ⟶ j) (p q : ℕ), X j p q →+ X j' p q}
  {resY : ∀ {j j' : J} (_f : j' ⟶ j) (p q : ℕ), Y j p q →+ Y j' p q}
  {g : ∀ j p q, Y j p q →+ X j p q}

attribute [local simp] AddMonoidHom.prod_apply AddMonoidHom.coe_prodMap Prod.map_apply
  AddMonoidHom.comp_apply AddMonoidHom.coe_fst AddMonoidHom.coe_snd

section main

variable (hdhX : ∀ j p q (x : X j p q), dhX j (p + 1) q (dhX j p q x) = 0)
  (hdvX : ∀ j p q (x : X j p q), dvX j p (q + 1) (dvX j p q x) = 0)
  (hcommX : ∀ j p q (x : X j p q), dhX j p (q + 1) (dvX j p q x) = dvX j (p + 1) q (dhX j p q x))
  (hdhY : ∀ j p q (y : Y j p q), dhY j (p + 1) q (dhY j p q y) = 0)
  (hdvY : ∀ j p q (y : Y j p q), dvY j p (q + 1) (dvY j p q y) = 0)
  (hcommY : ∀ j p q (y : Y j p q), dhY j p (q + 1) (dvY j p q y) = dvY j (p + 1) q (dhY j p q y))
  (hg_dh : ∀ j p q (y : Y j p q), g j (p + 1) q (dhY j p q y) = dhX j p q (g j p q y))
  (hg_dv : ∀ j p q (y : Y j p q), g j p (q + 1) (dvY j p q y) = dvX j p q (g j p q y))
  (hresX_dh : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    resX f (p + 1) q (dhX j p q x) = dhX j' p q (resX f p q x))
  (hresX_dv : ∀ {j j' : J} (f : j' ⟶ j) p q (x : X j p q),
    resX f p (q + 1) (dvX j p q x) = dvX j' p q (resX f p q x))
  (hresX_comp : ∀ {j j' j'' : J} (g' : j'' ⟶ j') (f : j' ⟶ j) p q (x : X j p q),
    resX (g' ≫ f) p q x = resX g' p q (resX f p q x))
  (hresY_dh : ∀ {j j' : J} (f : j' ⟶ j) p q (y : Y j p q),
    resY f (p + 1) q (dhY j p q y) = dhY j' p q (resY f p q y))
  (hresY_dv : ∀ {j j' : J} (f : j' ⟶ j) p q (y : Y j p q),
    resY f p (q + 1) (dvY j p q y) = dvY j' p q (resY f p q y))
  (hresY_comp : ∀ {j j' j'' : J} (g' : j'' ⟶ j') (f : j' ⟶ j) p q (y : Y j p q),
    resY (g' ≫ f) p q y = resY g' p q (resY f p q y))
  (hg_res : ∀ {j j' : J} (f : j' ⟶ j) p q (y : Y j p q),
    resX f p q (g j p q y) = g j' p q (resY f p q y))
  {D : ℕ} (hI0 : ColInj0Le dvY resY g D) (hIS : ColInjSLe dvX dvY resY g D)
  (hS0 : ColSurj0Lt dvX dvY resX g D) (hSS : ColSurjSLt dvX dvY resX g D)

include hdhX hdvX hcommX hdhY hdvY hcommY hg_dh hg_dv hresX_dh hresX_dv hresX_comp hresY_dh
  hresY_dv hresY_comp hg_res hI0 hIS hS0 hSS

lemma coneTot_acyclic_succLe {j : J} {m : ℕ} (hmD : m + 1 ≤ D) (Ψ : Tot (Cone X Y) j (m + 1))
    (hΨ : δT (coneDh dhX dhY) (coneDv dvX dvY g) j (m + 1) Ψ = 0) :
    ∃ (j' : J) (f : j' ⟶ j) (Ω : Tot (Cone X Y) j' m),
      resT (coneRes resX resY) f (m + 1) Ψ = δT (coneDh dhX dhY) (coneDv dvX dvY g) j' m Ω :=
  tot_acyclic_succLe (fun f p q z => coneRes_dh hresX_dh hresY_dh f p q z)
    (fun f p q z => coneRes_dv hresX_dv hresY_dv hg_res f p q z)
    (fun g' f p q z => coneRes_comp hresX_comp hresY_comp g' f p q z)
    (fun j p q z => coneDh_coneDh hdhX hdhY j p q z)
    (fun j p q z => coneDv_coneDv hdvX hdvY hg_dv j p q z)
    (fun j p q z => coneComm hcommX hcommY hg_dh j p q z)
    (coneColAcycSLe hresX_dv hresX_comp hresY_dv hresY_comp hg_res hg_dv hIS hS0 hSS)
    (coneColAcyc0Le hI0) hmD Ψ hΨ

omit hdhX hdvX hcommX hdhY hdvY hcommY hg_dh hg_dv hresX_dh hresX_dv hresX_comp hresY_dh
  hresY_dv hresY_comp hg_res hIS hS0 hSS in
lemma coneTot_acyclic_zeroLe {j : J} (Ψ : Tot (Cone X Y) j 0)
    (hΨ : δT (coneDh dhX dhY) (coneDv dvX dvY g) j 0 Ψ = 0) :
    ∃ (j' : J) (f : j' ⟶ j), resT (coneRes resX resY) f 0 Ψ = 0 :=
  tot_acyclic_zeroLe (coneColAcyc0Le hI0) Ψ hΨ

/-- **Germ surjectivity of the total map**, positive degree. -/
theorem totSurjSLe {j : J} {m : ℕ} (hmD : m + 2 ≤ D) (ψ : Tot X j (m + 1)) (hψ : δT dhX dvX j (m + 1) ψ = 0) :
    ∃ (j' : J) (f : j' ⟶ j) (χ : Tot Y j' (m + 1)) (ω : Tot X j' m),
      δT dhY dvY j' (m + 1) χ = 0 ∧
        resT resX f (m + 1) ψ = gT (g := g) χ + δT dhX dvX j' m ω := by
  let Ψ : Tot (Cone X Y) j (m + 2) := coneMkS 0 ψ
  have hΨ : δT (coneDh dhX dhY) (coneDv dvX dvY g) j (m + 2) Ψ = 0 := by
    refine cone_ext _ _ ?_ ?_
    · rw [yPart_δT, yPart_coneMkS, map_zero, yPart_zero]
    · rw [xPart_δT, yPart_coneMkS, xPart_coneMkS, hψ, gT_zero, sub_zero, xPart_zero]
  obtain ⟨j', f, Ω, hΩ⟩ := coneTot_acyclic_succLe hdhX hdvX hcommX hdhY hdvY hcommY hg_dh hg_dv
    hresX_dh hresX_dv hresX_comp hresY_dh hresY_dv hresY_comp hg_res hI0 hIS hS0 hSS hmD Ψ hΨ
  refine ⟨j', f, yPart Ω, -xPart Ω, ?_, ?_⟩
  · rw [← yPart_δT, ← hΩ, yPart_resT, yPart_coneMkS, map_zero]
  · have hx := congrArg xPart hΩ
    rw [xPart_resT, xPart_coneMkS, xPart_δT] at hx
    rw [hx, map_neg, sub_eq_add_neg]

/-- **Germ surjectivity of the total map**, degree `0`. -/
theorem totSurj0Le {j : J} (hD : 1 ≤ D) (ψ : Tot X j 0) (hψ : δT dhX dvX j 0 ψ = 0) :
    ∃ (j' : J) (f : j' ⟶ j) (χ : Tot Y j' 0),
      δT dhY dvY j' 0 χ = 0 ∧ resT resX f 0 ψ = gT (g := g) χ := by
  let Ψ : Tot (Cone X Y) j 1 := coneMkS 0 ψ
  have hΨ : δT (coneDh dhX dhY) (coneDv dvX dvY g) j 1 Ψ = 0 := by
    refine cone_ext _ _ ?_ ?_
    · rw [yPart_δT, yPart_coneMkS, map_zero, yPart_zero]
    · rw [xPart_δT, yPart_coneMkS, xPart_coneMkS, hψ, gT_zero, sub_zero, xPart_zero]
  obtain ⟨j', f, Ω, hΩ⟩ := coneTot_acyclic_succLe hdhX hdvX hcommX hdhY hdvY hcommY hg_dh hg_dv
    hresX_dh hresX_dv hresX_comp hresY_dh hresY_dv hresY_comp hg_res hI0 hIS hS0 hSS hD Ψ hΨ
  refine ⟨j', f, yPart Ω, ?_, ?_⟩
  · rw [← yPart_δT, ← hΩ, yPart_resT, yPart_coneMkS, map_zero]
  · have hx := congrArg xPart hΩ
    rw [xPart_resT, xPart_coneMkS, xPart_δT_zero] at hx
    exact hx

/-- **Germ injectivity of the total map**, positive degree. -/
theorem totInjSLe {j : J} {m : ℕ} (hmD : m + 1 ≤ D) (χ : Tot Y j (m + 1)) (ω : Tot X j m)
    (hχ : δT dhY dvY j (m + 1) χ = 0) (hω : gT (g := g) χ = δT dhX dvX j m ω) :
    ∃ (j' : J) (f : j' ⟶ j) (χ' : Tot Y j' m), resT resY f (m + 1) χ = δT dhY dvY j' m χ' := by
  let Ψ : Tot (Cone X Y) j (m + 1) := coneMkS χ ω
  have hΨ : δT (coneDh dhX dhY) (coneDv dvX dvY g) j (m + 1) Ψ = 0 := by
    refine cone_ext _ _ ?_ ?_
    · rw [yPart_δT, yPart_coneMkS, hχ, yPart_zero]
    · rw [xPart_δT, yPart_coneMkS, xPart_coneMkS, hω, sub_self, xPart_zero]
  obtain ⟨j', f, Ω, hΩ⟩ := coneTot_acyclic_succLe hdhX hdvX hcommX hdhY hdvY hcommY hg_dh hg_dv
    hresX_dh hresX_dv hresX_comp hresY_dh hresY_dv hresY_comp hg_res hI0 hIS hS0 hSS hmD Ψ hΨ
  refine ⟨j', f, yPart Ω, ?_⟩
  have hy := congrArg yPart hΩ
  rw [yPart_resT, yPart_coneMkS, yPart_δT] at hy
  exact hy

set_option linter.unusedSectionVars false in
/-- **Germ injectivity of the total map**, degree `0`. -/
theorem totInj0Le {j : J} (χ : Tot Y j 0) (hχ : δT dhY dvY j 0 χ = 0) (hg : gT (g := g) χ = 0) :
    ∃ (j' : J) (f : j' ⟶ j), resT resY f 0 χ = 0 := by
  let Ψ : Tot (Cone X Y) j 0 := coneMk0 χ
  have hΨ : δT (coneDh dhX dhY) (coneDv dvX dvY g) j 0 Ψ = 0 := by
    refine cone_ext _ _ ?_ ?_
    · rw [yPart_δT, yPart_coneMk0, hχ, yPart_zero]
    · rw [xPart_δT_zero, yPart_coneMk0, hg, xPart_zero]
  obtain ⟨j', f, hf⟩ := coneTot_acyclic_zeroLe (resX := resX) hI0 Ψ hΨ
  refine ⟨j', f, ?_⟩
  have hy := congrArg yPart hf
  rwa [yPart_resT, yPart_coneMk0, yPart_zero] at hy

end main

end Staircase

end Diag

end StableAdams.EtaleHomotopyType
