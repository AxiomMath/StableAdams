/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.RingTheory.Localization.Int.AtPrime
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The algebra of the prime-to-`p` telescope

* `SC p`: the positive integers prime to `p`; `sq p k`: an enumeration in which every element of
  `SC p` occurs infinitely often (`exists_sq_eq`).
* The abstract telescope: a sequence `F : ℕ ⥤ AddCommGrpCat` with a cocone `ι` into an abelian group
  `T` with the stage-representation and stage-equality properties of a colimit, whose `k`-th
  transition is `s_k • α_k` for an additive bijection `α_k`. Then multiplication by every `s ∈ SC p` is
  bijective on `T` (`tel_smul_bijective`), every element of `T` is `ι₀(g)/s` (`tel_generated`), and `ι₀`
  is injective as soon as the stages have no prime-to-`p` torsion (`tel_ι_injective`), or as soon as the
  transitions are injective.
* **`isLocalizedModule_of`**: an additive map `f : ℤ → M` into a group on which every `s ∈ SC p` acts
  bijectively, injective and with every element of the form `f(n)/s`, exhibits `M` as the localization
  of `ℤ` at `(p)`; with `IsLocalizedModule.linearEquiv` this gives `M ≃ ℤ_{(p)}` sending `f n` to `n`.
-/

open CategoryTheory

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

variable (p : ℕ)

/-- The positive integers prime to `p`. -/
abbrev SC := {s : ℕ // 0 < s ∧ Nat.Coprime s p}

/-- The product of two elements of `SC p`. -/
def SC.mul (s t : SC p) : SC p := ⟨s.1 * t.1, Nat.mul_pos s.2.1 t.2.1, Nat.coprime_mul_iff_left.2 ⟨s.2.2, t.2.2⟩⟩

/-- An enumeration of `SC p` in which every element occurs infinitely often. -/
def sq (k : ℕ) : SC p :=
  if h : Nat.Coprime (k.unpair.1 + 1) p then ⟨k.unpair.1 + 1, Nat.succ_pos _, h⟩
  else ⟨1, Nat.one_pos, Nat.coprime_one_left p⟩

theorem exists_sq_eq (s : SC p) (k : ℕ) : ∃ j, k ≤ j ∧ sq p j = s := by
  refine ⟨Nat.pair (s.1 - 1) k, Nat.right_le_pair _ _, Subtype.ext ?_⟩
  have h1 : s.1 - 1 + 1 = s.1 := Nat.sub_add_cancel s.2.1
  have h2 : Nat.Coprime ((Nat.pair (s.1 - 1) k).unpair.1 + 1) p := by
    rw [Nat.unpair_pair, h1]; exact s.2.2
  simp only [sq, Nat.unpair_pair, h1]
  split_ifs with hc
  · rfl
  · exact absurd s.2.2 hc

/-! ### The abstract telescope -/

section Telescope

variable {p} {T : Type*} [AddCommGroup T] (F : ℕ ⥤ AddCommGrpCat.{0}) (ι : ∀ k, F.obj k →+ T)

/-- The transition `F_j ⟶ F_k`. -/
abbrev tr {j k : ℕ} (h : j ≤ k) : F.obj j →+ F.obj k := (F.map (homOfLE h)).hom

lemma tr_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (y : F.obj i) :
    tr F hjk (tr F hij y) = tr F (hij.trans hjk) y := by
  change (F.map (homOfLE hij) ≫ F.map (homOfLE hjk)).hom y = _
  rw [← F.map_comp]
  rfl

variable (hw : ∀ j k (h : j ≤ k) y, ι k (tr F h y) = ι j y)
  (hrep : ∀ x : T, ∃ k, ∃ y : F.obj k, ι k y = x)
  (heq : ∀ k (y y' : F.obj k), ι k y = ι k y' → ∃ j, ∃ h : k ≤ j, tr F h y = tr F h y')
  (α : ∀ k, F.obj k →+ F.obj (k + 1)) (hα : ∀ k, Function.Bijective (α k))
  (hstep : ∀ k (y : F.obj k), tr F (Nat.le_succ k) y = (sq p k).1 • α k y)

include hw hrep heq hstep in
/-- **Multiplication by every `s ∈ SC p` is bijective on the telescope.** -/
theorem tel_smul_bijective (s : SC p) : Function.Bijective (fun x : T => s.1 • x) := by
  constructor
  · intro x x' hxx
    simp only at hxx
    rw [← sub_eq_zero] at hxx ⊢
    rw [← smul_sub] at hxx
    generalize x - x' = z at hxx ⊢
    obtain ⟨k, y, rfl⟩ := hrep z
    have h0 : ι k (s.1 • y) = ι k 0 := by rw [map_nsmul, hxx, map_zero]
    obtain ⟨j, hkj, hj⟩ := heq k _ _ h0
    rw [map_nsmul, map_zero] at hj
    obtain ⟨j', hjj', hs⟩ := exists_sq_eq p s j
    have hj' : s.1 • tr F hjj' (tr F hkj y) = 0 := by rw [← map_nsmul, hj, map_zero]
    have hstep' := hstep j' (tr F hjj' (tr F hkj y))
    rw [hs, ← map_nsmul, hj', map_zero] at hstep'
    have e1 : ι k y = ι (j' + 1) (tr F (Nat.le_succ j') (tr F hjj' (tr F hkj y))) := by
      rw [hw, hw, hw]
    rw [e1, hstep', map_zero]
  · intro x
    obtain ⟨k, y, rfl⟩ := hrep x
    obtain ⟨j, hkj, hs⟩ := exists_sq_eq p s k
    refine ⟨ι (j + 1) (α j (tr F hkj y)), ?_⟩
    simp only
    rw [← map_nsmul, ← hs, ← hstep, hw, hw]

include hw hrep hα hstep in
/-- **Every element of the telescope is `ι₀(g)/s`.** -/
theorem tel_generated (x : T) : ∃ (g : F.obj 0) (s : SC p), s.1 • x = ι 0 g := by
  obtain ⟨k, y, rfl⟩ := hrep x
  induction k with
  | zero => exact ⟨y, ⟨1, Nat.one_pos, Nat.coprime_one_left p⟩, one_smul _ _⟩
  | succ k ih =>
    obtain ⟨z, rfl⟩ := (hα k).2 y
    obtain ⟨g, s, hg⟩ := ih z
    refine ⟨g, SC.mul p s (sq p k), ?_⟩
    have e : (sq p k).1 • ι (k + 1) (α k z) = ι k z := by
      rw [← map_nsmul, ← hstep, hw]
    change (s.1 * (sq p k).1) • _ = _
    rw [mul_smul, e, hg]

include heq in
/-- If every transition is injective, `ι₀` is injective. -/
theorem tel_ι_injective_of_tr (htr : ∀ k, Function.Injective (tr F (Nat.le_succ k))) :
    Function.Injective (ι 0) := by
  have hall : ∀ j (h : 0 ≤ j), Function.Injective (tr F h) := by
    intro j
    induction j with
    | zero => intro h y y' e; exact (by simpa [tr] using e)
    | succ j ih =>
      intro h y y' e
      have e' : tr F (Nat.le_succ j) (tr F (Nat.zero_le j) y) =
          tr F (Nat.le_succ j) (tr F (Nat.zero_le j) y') := by
        rw [tr_trans, tr_trans]; exact e
      exact ih (Nat.zero_le j) (htr j e')
  intro y y' e
  obtain ⟨j, h, hj⟩ := heq 0 y y' e
  exact hall j h hj

include heq hα hstep in
/-- **`ι₀` is injective when the stages have no prime-to-`p` torsion.** -/
theorem tel_ι_injective (htor : ∀ k (y : F.obj k), (sq p k).1 • y = 0 → y = 0) :
    Function.Injective (ι 0) := by
  refine tel_ι_injective_of_tr F ι heq fun k => ?_
  intro y y' e
  rw [← sub_eq_zero] at e ⊢
  rw [← map_sub, hstep, ← map_nsmul] at e
  exact htor k _ ((hα k).1 (e.trans (map_zero _).symm))

end Telescope

/-! ### Localization of `ℤ` at `(p)` -/

section Localize

variable [hp : Fact p.Prime] {M : Type*} [AddCommGroup M]

lemma natAbs_coprime_of_mem_primeCompl {x : ℤ} (hx : x ∈ (StableAdams.ArithmeticFractureSquare.PLocal.P p).primeCompl) :
    0 < x.natAbs ∧ Nat.Coprime x.natAbs p := by
  have hx' : ¬ (p : ℤ) ∣ x := fun h => hx (Ideal.mem_span_singleton.2 h)
  refine ⟨Int.natAbs_pos.2 fun h0 => hx' (h0 ▸ dvd_zero _), ?_⟩
  refine (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => hx' ?_))
  exact Int.natCast_dvd.2 h

lemma mem_primeCompl_of_SC (s : SC p) : (s.1 : ℤ) ∈ (StableAdams.ArithmeticFractureSquare.PLocal.P p).primeCompl := by
  intro hs
  have h1 : (p : ℤ) ∣ (s.1 : ℤ) := Ideal.mem_span_singleton.1 hs
  have h2 : p ∣ s.1 := Int.natCast_dvd_natCast.1 h1
  have h3 : p ∣ Nat.gcd s.1 p := Nat.dvd_gcd h2 dvd_rfl
  rw [s.2.2] at h3
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 h3)

/-- **Recognition of `ℤ_{(p)}`**: an injective additive `f : ℤ → M` into a group on which every
`s ∈ SC p` acts bijectively, with every element of `M` of the form `f(n)/s`, exhibits `M` as the
localization of `ℤ` at `(p)`. -/
theorem isLocalizedModule_of (f : ℤ →+ M)
    (hu : ∀ s : SC p, Function.Bijective (fun m : M => s.1 • m))
    (hsurj : ∀ m : M, ∃ (n : ℤ) (s : SC p), s.1 • m = f n) (hinj : Function.Injective f) :
    IsLocalizedModule (StableAdams.ArithmeticFractureSquare.PLocal.P p).primeCompl f.toIntLinearMap where
  map_units x := by
    rw [Module.End.isUnit_iff]
    obtain ⟨h0, hc⟩ := natAbs_coprime_of_mem_primeCompl p x.2
    have hb : Function.Bijective (fun m : M => (x : ℤ).natAbs • m) := hu ⟨_, h0, hc⟩
    generalize hxa : (x : ℤ).natAbs = a at hb
    rcases Int.natAbs_eq (x : ℤ) with hx | hx
    · have e : ⇑(algebraMap ℤ (Module.End ℤ M) (x : ℤ)) = fun m => a • m := by
        funext m
        rw [Module.algebraMap_end_apply, hx, hxa, natCast_zsmul]
      rw [e]; exact hb
    · have e : ⇑(algebraMap ℤ (Module.End ℤ M) (x : ℤ)) = fun m => -(a • m) := by
        funext m
        rw [Module.algebraMap_end_apply, hx, hxa, neg_smul, natCast_zsmul]
      rw [e]; exact (neg_bijective (G := M)).comp hb
  surj m := by
    obtain ⟨n, s, h⟩ := hsurj m
    refine ⟨⟨n, ⟨s.1, mem_primeCompl_of_SC p s⟩⟩, ?_⟩
    change (s.1 : ℤ) • m = f n
    rw [natCast_zsmul]; exact h
  exists_of_eq {a b} h := ⟨1, by rw [hinj h]⟩

end Localize

end StableAdams.PLocalPicardGroup.LocalSphere
