module

public import StableAdams.Algebra.Homology.TotalComplex.MappingCone
public import StableAdams.Algebra.Homology.TotalComplex.Staircase
import Mathlib.Algebra.GroupWithZero.Action.Hom
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The total complex of the cone is the cone of the total map

For the cone system of `g : Y ⟶ X`:

* `yPart`, `xPart`: the components of a total cone cochain in `Tot Y` and in `Tot X` (shifted);
* **`yPart_δT`**: `yPart (δ Ψ) = δ (yPart Ψ)`; **`xPart_δT`**: `xPart (δ Ψ) = g (yPart Ψ) - δ (xPart Ψ)`,
  and `xPart_δT_zero` in degree `0`;
* `coneMk0`, `coneMkS`: total cone cochains with given components.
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

/-- The `Y`-component of a cone cochain. -/
def coneY (j : J) (p : ℕ) : ∀ q, Cone X Y j p q →+ Y j p q
  | 0 => AddMonoidHom.id _
  | q + 1 => AddMonoidHom.fst _ _

lemma coneY_coneDh (j : J) (p q : ℕ) (z : Cone X Y j p q) :
    coneY j (p + 1) q (coneDh dhX dhY j p q z) = dhY j p q (coneY j p q z) := by
  rcases q with _ | q <;> rfl

lemma coneY_coneDv (j : J) (p q : ℕ) (z : Cone X Y j p q) :
    coneY j p (q + 1) (coneDv dvX dvY g j p q z) = dvY j p q (coneY j p q z) := by
  rcases q with _ | q <;> rfl

lemma coneY_coneRes {j j' : J} (f : j' ⟶ j) (p q : ℕ) (z : Cone X Y j p q) :
    coneY j' p q (coneRes resX resY f p q z) = resY f p q (coneY j p q z) := by
  rcases q with _ | q <;> rfl

/-- The `Y`-part of a total cone cochain. -/
def yPart {j : J} {N : ℕ} (Ψ : Tot (Cone X Y) j N) : Tot Y j N := fun pq =>
  coneY j pq.1.1 pq.1.2 (Ψ pq)

/-- The `X`-part of a total cone cochain, in degree one lower. -/
def xPart {j : J} {m : ℕ} (Ψ : Tot (Cone X Y) j (m + 1)) : Tot X j m := fun pq =>
  (Ψ ⟨(pq.1.1, pq.1.2 + 1), by have := pq.2; omega⟩ : Y j pq.1.1 (pq.1.2 + 1) × X j pq.1.1 pq.1.2).2

/-- The total map `g`. -/
def gT {j : J} {N : ℕ} (χ : Tot Y j N) : Tot X j N := fun pq => g j pq.1.1 pq.1.2 (χ pq)

attribute [local simp] AddMonoidHom.prod_apply AddMonoidHom.coe_prodMap Prod.map_apply
  AddMonoidHom.comp_apply AddMonoidHom.coe_fst AddMonoidHom.coe_snd

lemma coneY_hc {j : J} {N : ℕ} (Ψ : Tot (Cone X Y) j N) (p q : ℕ) (h : p + q = N + 1) :
    coneY j p q (hc (coneDh dhX dhY) Ψ p q h) = hc dhY (yPart Ψ) p q h := by
  rcases p with _ | p
  · exact map_zero _
  · exact coneY_coneDh j p q _

lemma coneY_vc {j : J} {N : ℕ} (Ψ : Tot (Cone X Y) j N) (p q : ℕ) (h : p + q = N + 1) :
    coneY j p q (vc (coneDv dvX dvY g) Ψ p q h) = vc dvY (yPart Ψ) p q h := by
  rcases q with _ | q
  · exact map_zero _
  · exact coneY_coneDv j p q _

/-- **The `Y`-part of the cone differential.** -/
lemma yPart_δT {j : J} {N : ℕ} (Ψ : Tot (Cone X Y) j N) :
    yPart (δT (coneDh dhX dhY) (coneDv dvX dvY g) j N Ψ) = δT dhY dvY j N (yPart Ψ) := by
  funext ⟨⟨p, q⟩, h⟩
  change coneY j p q (hc (coneDh dhX dhY) Ψ p q h + ((-1 : ℤ) ^ p) • vc (coneDv dvX dvY g) Ψ p q h) =
    hc dhY (yPart Ψ) p q h + ((-1 : ℤ) ^ p) • vc dvY (yPart Ψ) p q h
  rw [map_add, map_zsmul, coneY_hc, coneY_vc]

/-- **The `X`-part of the cone differential.** -/
lemma xPart_δT {j : J} {m : ℕ} (Ψ : Tot (Cone X Y) j (m + 1)) :
    xPart (δT (coneDh dhX dhY) (coneDv dvX dvY g) j (m + 1) Ψ) =
      gT (g := g) (yPart Ψ) - δT dhX dvX j m (xPart Ψ) := by
  funext ⟨⟨p, q⟩, h⟩
  have hss : ((-1 : ℤ) ^ p) * ((-1 : ℤ) ^ p) = 1 := sgn_sq p
  simp only [xPart, yPart, gT, δT, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply]
  rcases p with _ | p <;> rcases q with _ | q
  · simp at h
  · simp [hc, vc, coneDv, coneY, xPart]
  · simp [hc, vc, coneDh, coneDv, coneY, smul_smul, hss, xPart]
    abel
  · simp only [hc, vc, coneDh, coneDv, coneY, xPart, AddMonoidHom.prod_apply,
      AddMonoidHom.coe_prodMap, Prod.map_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_fst,
      AddMonoidHom.coe_snd, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, Prod.snd_add,
      Prod.smul_snd, AddMonoidHom.coe_smul, Pi.smul_apply, Prod.map_snd, Prod.map_fst,
      smul_sub, smul_smul, hss, one_smul]
    abel

/-- The `X`-part of the cone differential in degree `0`. -/
lemma xPart_δT_zero {j : J} (Ψ : Tot (Cone X Y) j 0) :
    xPart (δT (coneDh dhX dhY) (coneDv dvX dvY g) j 0 Ψ) = gT (g := g) (yPart Ψ) := by
  funext ⟨⟨p, q⟩, h⟩
  have hp : p = 0 := by simp at h; omega
  have hq : q = 0 := by simp at h; omega
  subst hp hq
  simp [xPart, yPart, gT, δT, hc, vc, coneDv, coneY]

/-- A cone cochain with given parts. -/
def coneMkS {j : J} {m : ℕ} (y : Tot Y j (m + 1)) (x : Tot X j m) : Tot (Cone X Y) j (m + 1) :=
  fun pq => match pq with
    | ⟨(p, 0), h⟩ => (y ⟨(p, 0), h⟩ : Y j p 0)
    | ⟨(p, q + 1), h⟩ => ((y ⟨(p, q + 1), h⟩, x ⟨(p, q), by simp at h ⊢; omega⟩) : Y j p (q + 1) × X j p q)

lemma yPart_coneMkS {j : J} {m : ℕ} (y : Tot Y j (m + 1)) (x : Tot X j m) :
    yPart (coneMkS (X := X) y x) = y := by
  funext ⟨⟨p, q⟩, h⟩
  rcases q with _ | q <;> rfl

lemma xPart_coneMkS {j : J} {m : ℕ} (y : Tot Y j (m + 1)) (x : Tot X j m) :
    xPart (coneMkS (X := X) y x) = x := by
  funext ⟨⟨p, q⟩, h⟩
  rfl

/-- A total cone cochain is determined by its parts. -/
lemma cone_ext {j : J} {m : ℕ} (Ψ Ψ' : Tot (Cone X Y) j (m + 1)) (hy : yPart Ψ = yPart Ψ')
    (hx : xPart Ψ = xPart Ψ') : Ψ = Ψ' := by
  funext ⟨⟨p, q⟩, h⟩
  rcases q with _ | q
  · exact congrFun hy ⟨(p, 0), h⟩
  · exact Prod.ext (congrFun hy ⟨(p, q + 1), h⟩) (congrFun hx ⟨(p, q), by simp at h ⊢; omega⟩)

lemma yPart_resT {j j' : J} (f : j' ⟶ j) {N : ℕ} (Ψ : Tot (Cone X Y) j N) :
    yPart (resT (coneRes resX resY) f N Ψ) = resT resY f N (yPart Ψ) := by
  funext pq
  exact coneY_coneRes f _ _ _

lemma xPart_resT {j j' : J} (f : j' ⟶ j) {m : ℕ} (Ψ : Tot (Cone X Y) j (m + 1)) :
    xPart (resT (coneRes resX resY) f (m + 1) Ψ) = resT resX f m (xPart Ψ) := by
  funext pq
  rfl

/-- A degree-`0` cone cochain with given `Y`-part. -/
def coneMk0 {j : J} (y : Tot Y j 0) : Tot (Cone X Y) j 0 :=
  fun pq => match pq with
    | ⟨(p, 0), h⟩ => (y ⟨(p, 0), h⟩ : Y j p 0)
    | ⟨(p, q + 1), h⟩ => absurd h (by simp)

lemma yPart_coneMk0 {j : J} (y : Tot Y j 0) : yPart (coneMk0 (X := X) y) = y := by
  funext ⟨⟨p, q⟩, h⟩
  rcases q with _ | q
  · rfl
  · simp at h

lemma yPart_zero {j : J} {N : ℕ} : yPart (0 : Tot (Cone X Y) j N) = 0 := by
  funext ⟨⟨p, q⟩, h⟩
  rcases q with _ | q <;> rfl

lemma xPart_zero {j : J} {m : ℕ} : xPart (0 : Tot (Cone X Y) j (m + 1)) = 0 := rfl

lemma gT_zero {j : J} {N : ℕ} : gT (g := g) (0 : Tot Y j N) = 0 := by
  funext pq; exact map_zero _

end Staircase

end Diag

end StableAdams.EtaleHomotopyType
