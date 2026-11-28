module

public import StableAdams.Topology.VectorBundle.Classification.Uniqueness
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy class of the classifying map of a bundle does not depend on the ambient space

* `appV v = (v, 0)` and `aGC f = aG ∘ f = diag(f, 0)`: padding a presentation through `ℂᴷ` by a zero coordinate
  gives a presentation through `ℂᴷ⁺¹` (`Presentation.amb`, through `pbAmb : Pb f ≃ₜ Pb (aG ∘ f)`) with the same map
  to `G∞(n)` (`ginfC_aGC`);
* **`classifying_unique_amb`**: two presentations of a bundle as pullbacks of tautological bundles through any two
  ambient spaces `ℂ^{K₁}`, `ℂ^{K₂}` give homotopic maps to `G∞(n)`.
-/

noncomputable section

open Matrix Set Function Topology Bundle

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X : Type} [TopologicalSpace X] {n K : ℕ}

/-! ### Padding vectors by a zero coordinate -/

/-- `(v, 0)`. -/
def appV (v : Fin K → ℂ) : Fin (K + 1) → ℂ := Fin.snoc (α := fun _ => ℂ) v 0

@[simp] theorem appV_castSucc (v : Fin K → ℂ) (i : Fin K) : appV v i.castSucc = v i :=
  Fin.snoc_castSucc (α := fun _ => ℂ) _ _ _

@[simp] theorem appV_last (v : Fin K → ℂ) : appV v (Fin.last K) = 0 := Fin.snoc_last (α := fun _ => ℂ) _ _

theorem appV_add (v w : Fin K → ℂ) : appV (v + w) = appV v + appV w := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem appV_smul (c : ℂ) (v : Fin K → ℂ) : appV (c • v) = c • appV v := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem appV_restr (w : Fin (K + 1) → ℂ) (h : w (Fin.last K) = 0) : appV (fun i => w i.castSucc) = w := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [h]

theorem continuous_appV : Continuous (appV : (Fin K → ℂ) → Fin (K + 1) → ℂ) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [appV_last]; exact continuous_const
  · simp only [appV_castSucc]; exact continuous_apply i

theorem mulVec_aG_castSucc (P : Grass n K) (w : Fin (K + 1) → ℂ) (i : Fin K) :
    ((aG P).1 *ᵥ w) i.castSucc = (P.1 *ᵥ fun j => w j.castSucc) i := by
  simp [aG, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

theorem mulVec_aG_last (P : Grass n K) (w : Fin (K + 1) → ℂ) : ((aG P).1 *ᵥ w) (Fin.last K) = 0 := by
  simp [aG, Matrix.mulVec, dotProduct]

theorem aG_mulVec_appV (P : Grass n K) (v : Fin K → ℂ) : (aG P).1 *ᵥ appV v = appV (P.1 *ᵥ v) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [mulVec_aG_last, appV_last]
  · rw [mulVec_aG_castSucc, appV_castSucc]
    simp

/-! ### Padding presentations -/

/-- `x ↦ diag(f(x), 0)`. -/
def aGC (f : C(X, Grass n K)) : C(X, Grass n (K + 1)) := ⟨fun x => aG (f x), continuous_aG.comp f.continuous⟩

theorem ginfC_aGC (f : C(X, Grass n K)) : ginfC (aGC f) = ginfC f :=
  ContinuousMap.ext fun x => stgG_aG (f x)

/-- The pullbacks along `f` and `aG ∘ f`. -/
def pbAmb (f : C(X, Grass n K)) : PbOf f ≃ₜ PbOf (aGC f) where
  toFun p := ⟨(p.1.1, appV p.1.2), (aG_mulVec_appV (f p.1.1) p.1.2).trans (congrArg appV p.2)⟩
  invFun q := ⟨(q.1.1, fun i => q.1.2 i.castSucc),
    funext fun i => (mulVec_aG_castSucc (f q.1.1) q.1.2 i).symm.trans (congrFun q.2 i.castSucc)⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (funext fun _ => appV_castSucc _ _))
  right_inv q := Subtype.ext (Prod.ext rfl (appV_restr _
    ((mulVec_aG_last (f q.1.1) q.1.2).symm.trans (congrFun q.2 (Fin.last K))).symm))
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_appV.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_pi fun i => (continuous_apply i.castSucc).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem pbAmb_fst (f : C(X, Grass n K)) (p : PbOf f) : (pbAmb f p).1.1 = p.1.1 := rfl

theorem pbAmb_snd (f : C(X, Grass n K)) (p : PbOf f) : (pbAmb f p).1.2 = appV p.1.2 := rfl

section Bundle

variable {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]

/-- **The padded presentation** through `ℂᴷ⁺¹`. -/
def Presentation.amb {f : C(X, Grass n K)} (P : Presentation (E := E) f) : Presentation (E := E) (aGC f) where
  Ψ := P.Ψ.trans (pbAmb f)
  fst v := by rw [Homeomorph.trans_apply, pbAmb_fst, P.fst]
  add x v w := by
    simp only [Homeomorph.trans_apply, pbAmb_snd]
    rw [P.add, appV_add]
  smul x c v := by
    simp only [Homeomorph.trans_apply, pbAmb_snd]
    rw [P.smul, appV_smul]

theorem exists_pad {f : C(X, Grass n K)} (P : Presentation (E := E) f) (k : ℕ) :
    ∃ f' : C(X, Grass n (K + k)), Nonempty (Presentation (E := E) f') ∧ ginfC f' = ginfC f := by
  induction k with
  | zero => exact ⟨f, ⟨P⟩, rfl⟩
  | succ k ih =>
    obtain ⟨f', ⟨P'⟩, h⟩ := ih
    exact ⟨aGC f', ⟨P'.amb⟩, (ginfC_aGC f').trans h⟩

theorem exists_cast {M M' : ℕ} (h : M = M') (f : C(X, Grass n M)) (P : Presentation (E := E) f) :
    ∃ f' : C(X, Grass n M'), Nonempty (Presentation (E := E) f') ∧ ginfC f' = ginfC f := by
  subst h
  exact ⟨f, ⟨P⟩, rfl⟩

/-- **Presentations through any two ambient spaces give homotopic maps to `G∞(n)`.** -/
theorem classifying_unique_amb {K₁ K₂ : ℕ} {f : C(X, Grass n K₁)} {g : C(X, Grass n K₂)}
    (P₁ : Presentation (E := E) f) (P₂ : Presentation (E := E) g) : (ginfC f).Homotopic (ginfC g) := by
  obtain ⟨f', ⟨P₁'⟩, hf⟩ := exists_pad P₁ K₂
  obtain ⟨g₀, ⟨P₂₀⟩, hg₀⟩ := exists_pad P₂ K₁
  obtain ⟨g', ⟨P₂'⟩, hg'⟩ := exists_cast (Nat.add_comm K₂ K₁) g₀ P₂₀
  have h := classifying_unique P₁' P₂'
  rw [hf, hg', hg₀] at h
  exact h

end Bundle

end StableAdams.ConnectiveComplexKTheory.KGeom
