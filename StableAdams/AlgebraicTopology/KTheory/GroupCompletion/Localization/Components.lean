module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Rank
public import StableAdams.AlgebraicTopology.GammaSpace.May.LevelOne
public import StableAdams.AlgebraicTopology.GammaSpace.DiscretePiZero
import Mathlib.Tactic.Linter.HaveILetI
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The components of the localization: `π₀(sGamma(𝟏)) ≅ ℤ`, and grouplikeness

**Singular nerves of internal categories** (generic):

* `eq_singBase`: every vertex of `B_sing C` is the constant simplex at its object;
* `edgeS f`: the constant singular `1`-simplex at the string of an arrow `f`, with faces the constant vertices at
  `src f` and `tgt f` (`edgeS_δ₁`, `edgeS_δ₀`); hence **`mk_singBase_src_tgt`**: the source and target of any arrow
  lie in the same component.

**The localization.**

* `u1 : (0, 0) → (1, 1)`, the arrow adding one complementary line; `stabArr a c : a → (a₁ + c, a₂ + c)`
  (`sTen` of the identity and `c` copies of `u1`); **`pi0_stab`**;
* **`sPi0Rank`**: the rank of a component of `sGamma(𝟏)`, via the coherent rank `sRank`; through
  `oneSingIso : B_sing 𝒜(𝟏) ≅ B_sing 𝒜` it is `m − n` at a vertex (`sPi0Rank_mk`); it is **bijective**
  (`sPi0Rank_bijective`);
* **`sPi0Rank_mul`**: it is additive for the Γ-monoid structure (Segal vertices and Γ-naturality of `sRank`);
* **`sPi0MulEquiv : π₀(sGamma(𝟏)) ≃* Multiplicative ℤ`** and **`sGamma_grouplike`**.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-! ### Vertices and edges of singular nerves -/

section Nerve

variable (C : ContArrowCat.{0})

theorem std0_eq (w w' : stdSimplex ℝ (Fin (0 + 1))) : w = w' :=
  Subtype.ext (funext fun i => by
    have h1 := w.2.2
    have h2 := w'.2.2
    have e : ∀ b : Fin (0 + 1), b = 0 := fun b => Fin.ext (by have := b.2; omega)
    rw [Finset.sum_eq_single (0 : Fin (0 + 1)) (fun b _ hb => absurd (e b) hb)
      (fun h => absurd (Finset.mem_univ _) h)] at h1 h2
    rw [e i]
    exact h1.trans h2.symm)

/-- The object of a vertex. -/
abbrev vtx (σ : C.singNerve.obj (op ⦋0⦌)) : C.Ob := (gsxAt σ (Classical.arbitrary _)).obj 0

theorem eq_singBase (σ : C.singNerve.obj (op ⦋0⦌)) : σ = C.singBase (vtx C σ) (op ⦋0⦌) := by
  apply (TopCat.toSSetObjEquivSet (C.internalNerve.obj (op ⦋0⦌)) (op ⦋0⦌)).injective
  refine ContinuousMap.ext fun w => ?_
  change (gsxAt σ w : C.Level 0) = C.constString (vtx C σ) 0
  rw [std0_eq w (Classical.arbitrary _)]
  exact ComposableArrows.ext₀ rfl

/-- The string of an arrow. -/
def arrStr (f : C.Mor) : C.Level 1 :=
  ComposableArrows.mk₁ (show (C.src f : C.Obj) ⟶ C.tgt f from ⟨f, rfl, rfl⟩)

/-- The constant singular edge at an arrow. -/
def edgeS (f : C.Mor) : C.singNerve.obj (op ⦋1⦌) :=
  (TopCat.toSSetObjEquiv (C.internalNerve.obj (op ⦋1⦌)) (op ⦋1⦌)).symm (ContinuousMap.const _ (arrStr C f))

theorem edgeS_δ₁ (f : C.Mor) : C.singNerve.δ 1 (edgeS C f) = C.singBase (C.src f) (op ⦋0⦌) := by
  apply (TopCat.toSSetObjEquiv (C.internalNerve.obj (op ⦋0⦌)) (op ⦋0⦌)).injective
  rw [ContArrowCat.singBase, Equiv.apply_symm_apply]
  refine ContinuousMap.ext fun w => ?_
  exact ComposableArrows.ext₀ rfl

theorem edgeS_δ₀ (f : C.Mor) : C.singNerve.δ 0 (edgeS C f) = C.singBase (C.tgt f) (op ⦋0⦌) := by
  apply (TopCat.toSSetObjEquiv (C.internalNerve.obj (op ⦋0⦌)) (op ⦋0⦌)).injective
  rw [ContArrowCat.singBase, Equiv.apply_symm_apply]
  refine ContinuousMap.ext fun w => ?_
  exact ComposableArrows.ext₀ rfl

/-- **The source and target of an arrow lie in the same component.** -/
theorem mk_singBase_src_tgt (f : C.Mor) :
    SSet.π₀.mk (X := C.singNerve) (C.singBase (C.src f) (op ⦋0⦌)) =
      SSet.π₀.mk (X := C.singNerve) (C.singBase (C.tgt f) (op ⦋0⦌)) :=
  SSet.π₀.sound (SSet.Edge.mk (edgeS C f) (edgeS_δ₁ C f) (edgeS_δ₀ C f))

end Nerve

/-! ### Stabilization arrows of the localization -/

/-- **One complementary line**: `(0, 0) → (1, 1)`, `φ = 1`. -/
def u1 : SMor where
  m := 0
  n := 0
  M := 1
  N := 1
  α := 0
  β := 0
  φ := idV 1
  hrank := rfl
  sα := RS_zero _ _
  sβ := RS_zero _ _
  sφ := RS_idV 1
  e1 := by rw [mmV_zero_right, idV_zero_eq]
  e2 := by rw [mmV_zero_right, idV_zero_eq]
  e3 := by rw [ctV_idV, mmV_idV_left (rowS (RS_idV 1)) le_rfl, mmV_size_zero, add_zero]
  e4 := by rw [ctV_idV, mmV_idV_left (rowS (RS_idV 1)) le_rfl, mmV_size_zero, add_zero]
  e5 := by rw [ctV_zero, mmV_zero_left]
  e6 := mmV_zero_right _ _

/-- `c` complementary lines. -/
def uc (c : ℕ) : SMor := Nat.rec (sId (0, 0)) (fun _ u => sTen u u1) c

theorem uc_succ (c : ℕ) : uc (c + 1) = sTen (uc c) u1 := rfl

theorem uc_fields (c : ℕ) : (uc c).m = 0 ∧ (uc c).n = 0 ∧ (uc c).M = c ∧ (uc c).N = c := by
  induction c
  case zero => exact ⟨rfl, rfl, rfl, rfl⟩
  case succ c ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [uc_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (uc c).m + 0 = 0; omega
    · change (uc c).n + 0 = 0; omega
    · change (uc c).M + 1 = c + 1; omega
    · change (uc c).N + 1 = c + 1; omega

/-- **The stabilization arrow** `a → (a₁ + c, a₂ + c)`. -/
def stabArr (a : ℕ × ℕ) (c : ℕ) : SMor := sTen (sId a) (uc c)

/-- **Stabilization does not change the component.** -/
theorem pi0_stab (a : ℕ × ℕ) (c : ℕ) :
    SSet.π₀.mk (X := sContPermCat.toContArrowCat.singNerve) (sContPermCat.toContArrowCat.singBase a (op ⦋0⦌)) =
      SSet.π₀.mk (X := sContPermCat.toContArrowCat.singNerve)
        (sContPermCat.toContArrowCat.singBase ((a.1 + c, a.2 + c) : ℕ × ℕ) (op ⦋0⦌)) := by
  have h := mk_singBase_src_tgt sContPermCat.toContArrowCat (stabArr a c)
  obtain ⟨h1, h2, h3, h4⟩ := uc_fields c
  have hs : sContPermCat.toContArrowCat.src (stabArr a c) = a := by
    change (a.1 + (uc c).m, a.2 + (uc c).n) = a
    rw [h1, h2]
    exact Prod.ext (Nat.add_zero _) (Nat.add_zero _)
  have ht : sContPermCat.toContArrowCat.tgt (stabArr a c) = ((a.1 + c, a.2 + c) : ℕ × ℕ) := by
    change (a.1 + (uc c).M, a.2 + (uc c).N) = _
    rw [h3, h4]
  rwa [hs, ht] at h

/-- **Objects of equal virtual rank lie in the same component.** -/
theorem pi0_of_sRho {a b : ℕ × ℕ} (h : sRho a = sRho b) :
    SSet.π₀.mk (X := sContPermCat.toContArrowCat.singNerve) (sContPermCat.toContArrowCat.singBase a (op ⦋0⦌)) =
      SSet.π₀.mk (X := sContPermCat.toContArrowCat.singNerve) (sContPermCat.toContArrowCat.singBase b (op ⦋0⦌)) := by
  have e : ((a.1 + b.1, a.2 + b.1) : ℕ × ℕ) = ((b.1 + a.1, b.2 + a.1) : ℕ × ℕ) := by
    simp only [sRho] at h
    exact Prod.ext (by omega) (by omega)
  rw [pi0_stab a b.1, pi0_stab b a.1, e]

/-! ### The rank of components -/

theorem sRho_tens (a b : ℕ × ℕ) : sRho (a.1 + b.1, a.2 + b.2) = sRho a + sRho b := by
  simp only [sRho]; push_cast; ring

/-- **The rank of a component of `sGamma(𝟏)`.** -/
def sPi0Rank (a : (sGamma.level 1).π₀) : ℤ :=
  MonoidGamma.evalOne ℤ (SSet.mapπ₀ (PtSSet.toSSet.map (sRank.hom.app (FinPt.of 1))) a)

/-- The rank-one identification `𝒜(𝟏) → 𝒜` of the localization. -/
abbrev sEps := epsOne sContPermCat

theorem sPi0Rank_mk (σ : (sGamma.level 1) _⦋0⦌) :
    sPi0Rank (SSet.π₀.mk σ) =
      sRho ((sEps.singNerveMap.app (op ⦋0⦌) σ : sContPermCat.toContArrowCat.singNerve.obj (op ⦋0⦌)) |>
        vtx sContPermCat.toContArrowCat) := by
  rw [sPi0Rank, SSet.mapπ₀_mk]
  rfl

theorem sPi0Rank_vertex (σ : (sGamma.level 1) _⦋0⦌) : sPi0Rank (SSet.π₀.mk σ) = (zRankVec sRho 1 σ).1 1 := by
  rw [sPi0Rank, SSet.mapπ₀_mk]
  rfl

theorem sPi0Rank_bijective : Function.Bijective sPi0Rank := by
  let I := oneSingIso sContPermCat
  have hφ : Function.Bijective (SSet.mapπ₀ I.hom) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨SSet.mapπ₀ I.inv, fun a => ?_, fun a => ?_⟩
    · rw [← SSet.mapπ₀_comp_apply, Iso.hom_inv_id, SSet.mapπ₀_id_apply]
    · rw [← SSet.mapπ₀_comp_apply, Iso.inv_hom_id, SSet.mapπ₀_id_apply]
  constructor
  · intro a b hab
    obtain ⟨σ, rfl⟩ := SSet.π₀.mk_surjective (X := (mayContPermCat sContPermCat (Fin 2) 0).toContArrowCat.singNerve) a
    obtain ⟨τ, rfl⟩ := SSet.π₀.mk_surjective (X := (mayContPermCat sContPermCat (Fin 2) 0).toContArrowCat.singNerve) b
    have hab' := (sPi0Rank_mk σ).symm.trans (hab.trans (sPi0Rank_mk τ))
    apply hφ.1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    change SSet.π₀.mk (sEps.singNerveMap.app _ σ) = SSet.π₀.mk (sEps.singNerveMap.app _ τ)
    rw [eq_singBase _ (sEps.singNerveMap.app _ σ), eq_singBase _ (sEps.singNerveMap.app _ τ)]
    exact pi0_of_sRho hab'
  · intro k
    let o : sContPermCat.toContArrowCat.Ob := ((k.toNat, (-k).toNat) : ℕ × ℕ)
    refine ⟨SSet.π₀.mk (show (sGamma.level 1) _⦋0⦌ from
      I.inv.app _ (sContPermCat.toContArrowCat.singBase o (op ⦋0⦌))), ?_⟩
    rw [sPi0Rank_mk]
    have : sEps.singNerveMap.app (op ⦋0⦌) (I.inv.app _ (sContPermCat.toContArrowCat.singBase o (op ⦋0⦌))) =
        sContPermCat.toContArrowCat.singBase o (op ⦋0⦌) := by
      change (I.inv ≫ I.hom).app _ _ = _
      rw [Iso.inv_hom_id]; rfl
    rw [this]
    change ((k.toNat : ℕ) : ℤ) - (((-k).toNat : ℕ) : ℤ) = k
    omega

/-- **The rank of components is additive** for the Γ-monoid structure. -/
theorem sPi0Rank_mul (a b : (sGamma.level 1).π₀) :
    letI := sGamma.piZeroCommMonoid sGamma_isSpecial
    sPi0Rank (a * b) = sPi0Rank a + sPi0Rank b := by
  letI := sGamma.piZeroCommMonoid sGamma_isSpecial
  obtain ⟨x, ha, hb⟩ := sGamma.exists_vertex_two sGamma_isSpecial a b
  rw [sGamma.piZeroCommMonoid_mul_eq sGamma_isSpecial x ha hb, ← ha, ← hb]
  have key : ∀ f : FinPt.of 2 ⟶ FinPt.of 1,
      sPi0Rank (SSet.π₀.mk (sGamma.act f _ x)) = (MonoidGamma.push f (zRankVec sRho 2 x)).1 1 := by
    intro f
    refine (sPi0Rank_vertex (show (sGamma.level 1) _⦋0⦌ from sGamma.act f _ x)).trans ?_
    exact congrArg (fun v : MonoidGamma.Vec ℤ (FinPt.of 1) => v.1 1)
      (zRankVec_act (P := sContPermCat) sRho (continuous_of_discreteTopology : Continuous (sRho : ℕ × ℕ → ℤ))
        (fun g => sRho_arr g) (fun a b => sRho_tens a b) (by simp [sRho]; rfl) f _ x)
  rw [key, key, key, MonoidGamma.push_fold_two, MonoidGamma.push_proj_one, MonoidGamma.push_proj_one]
  rfl

/-- **The component monoid of the localization is `(ℤ, +)`.** -/
def sPi0MulEquiv :
    letI := sGamma.piZeroCommMonoid sGamma_isSpecial
    (sGamma.level 1).π₀ ≃* Multiplicative ℤ :=
  letI := sGamma.piZeroCommMonoid sGamma_isSpecial
  { toFun := fun a => Multiplicative.ofAdd (sPi0Rank a)
    invFun := fun m => Function.surjInv sPi0Rank_bijective.2 (Multiplicative.toAdd m)
    left_inv := fun a => sPi0Rank_bijective.1 (Function.surjInv_eq sPi0Rank_bijective.2 _)
    right_inv := fun m => by simp [Function.surjInv_eq sPi0Rank_bijective.2]
    map_mul' := fun a b => by
      rw [sPi0Rank_mul]
      rfl }

/-- **The localization Γ-space is grouplike.** -/
theorem sGamma_grouplike :
    letI := sGamma.piZeroCommMonoid sGamma_isSpecial
    ∀ a : (sGamma.level 1).π₀, ∃ b, a * b = 1 := by
  let _ := sGamma.piZeroCommMonoid sGamma_isSpecial
  intro a
  refine ⟨sPi0MulEquiv.symm (sPi0MulEquiv a)⁻¹, sPi0MulEquiv.injective ?_⟩
  rw [map_mul, MulEquiv.apply_symm_apply, mul_inv_cancel, map_one]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
