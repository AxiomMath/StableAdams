module

public import StableAdams.AlgebraicTopology.FractureSquare.HomotopyGroups
public import Mathlib.Algebra.Field.ZMod
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.Bockstein
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.TotalSpaceAcyclic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simply connected spaces with `ℤ_(p)`-local homotopy have `ℤ_(p)`-local reduced homology

**`isLocal_singH_succ`**: let `Z` be a simply connected space of pointed CW type
(`Telescope.HasPointedCWType`) whose higher homotopy groups `π_{k+2}(Z, z₀)` are
`SP p`-local (multiplication by every positive integer prime to `p` is bijective). Then every
positive-degree integral homology group `H_{k+1}(Z; ℤ)` (normalized singular chains, coefficients
`ULift ℤ`) is `SP p`-local. No finite generation is assumed. Degree zero is not claimed (it is `ℤ`).

Proof. For each prime `ℓ ≠ p`, with `R = ULift (ZMod ℓ)`: the homotopy groups are uniquely
`ℓ`-divisible, so `H_{q+1}(Z; R) = 0` for all `q` (`isZero_homology_succ_of_bijective`); the
Bockstein sequence of `0 → ℤ →ℓ ℤ → ℤ/ℓ → 0` then makes `ℓ •` bijective on `H_{k+1}(Z; ℤ)`
(`bijective_smul_homology_of_modl`, using `H_{k+1}` and `H_{k+2}` mod `ℓ`). Multiplicativity
assembles the primes into `SP p`.

A generic submonoid form is `isLocal_of_primes`.
-/

open CategoryTheory Limits AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.SerreSS
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

/-- Locality from the primes: if `ℓ •` is bijective for every prime `ℓ` not dividing `p`, then
`M` is `SP p`-local. -/
theorem isLocal_of_primes (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    (h : ∀ ℓ : ℕ, ℓ.Prime → ¬ p ∣ ℓ → Function.Bijective (fun x : M => ℓ • x)) :
    LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) M := by
  have key : ∀ n : ℕ, 0 < n → ¬ p ∣ n → Function.Bijective (fun x : M => n • x) := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro h0; exact absurd h0 (lt_irrefl 0)
    | one => intro _ _; simp only [one_smul]; exact Function.bijective_id
    | prime ℓ hℓ => intro _ hd; exact h ℓ hℓ hd
    | mul a b ha hb =>
      intro hpos hd
      have ha' := ha (Nat.pos_of_mul_pos_right hpos) fun h' => hd (h'.mul_right b)
      have hb' := hb (Nat.pos_of_mul_pos_left hpos) fun h' => hd (h'.mul_left a)
      have : (fun x : M => (a * b) • x) = (fun x : M => a • x) ∘ (fun x : M => b • x) := by
        funext x
        simp [mul_smul]
      rw [this]
      exact ha'.comp hb'
  intro s hs
  obtain ⟨hs0, hsp⟩ := (LocalizationCalculus.mem_Spos p s).1 hs
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs0.le
  have hn := key n (by exact_mod_cast hs0) fun h' => hsp (by exact_mod_cast h')
  convert hn using 2 with x
  simp

section Primes

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma natCast_ulift_zmod_self : ((ℓ : ℕ) : ULift.{u} (ZMod ℓ)) = 0 := by
  apply ULift.ext
  simp

lemma isUnit_natCast_ulift_zmod (n : ℕ) (hn : ¬ ℓ ∣ n) : IsUnit ((n : ℕ) : ULift.{u} (ZMod ℓ)) := by
  have h : ((n : ℕ) : ZMod ℓ) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have := (isUnit_iff_ne_zero.mpr h).map (ULift.ringEquiv.{0, u} : ULift.{u} (ZMod ℓ) ≃+* ZMod ℓ).symm
  simpa using this

end Primes

variable (p : ℕ) [Fact p.Prime] {Z : Type u} [TopologicalSpace Z] [SimplyConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀)

lemma subsingleton_pi1 : Subsingleton (HomotopyGroup (Fin 1) Z z₀) := by
  have : Subsingleton (FundamentalGroup Z z₀) :=
    ⟨fun a b => End.ext (Subsingleton.elim (α := Path.Homotopic.Quotient z₀ z₀) a.asHom b.asHom)⟩
  exact (HomotopyGroup.pi1EquivFundamentalGroup (X := Z) (x := z₀)).subsingleton

include hZ in
/-- **Mod `ℓ` acyclicity.** For a prime `ℓ ≠ p`, `H_{q+1}(Z; ℤ/ℓ) = 0`. -/
theorem isZero_modl_homology_succ
    (hloc : ∀ k : ℕ, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (Additive (π_ (k + 2) Z z₀)))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ¬ p ∣ ℓ) (q : ℕ) :
    IsZero (mathlibH (ULift.{u} (ZMod ℓ)) (TopCat.of Z) (q + 1)) := by
  have hsub := subsingleton_pi1 (Z := Z) (z₀ := z₀)
  have hab : ∀ a b : π_ 1 Z z₀, a * b = b * a := fun _ _ => Subsingleton.elim _ _
  have hmem : (ℓ : ℤ) ∈ ArithmeticFracture.SP p :=
    (LocalizationCalculus.mem_Spos p _).2 ⟨by exact_mod_cast (Fact.out : ℓ.Prime).pos,
      fun h => hℓp (by exact_mod_cast h)⟩
  have h1 : Function.Bijective (fun x : PiOneAb Z z₀ hab => ℓ • x) := by
    have : Subsingleton (PiOneAb Z z₀ hab) := hsub
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
  have hbij : ∀ k : ℕ, Function.Bijective (fun x : Additive (π_ (k + 2) Z z₀) => ℓ • x) := by
    intro k
    have := hloc k _ hmem
    convert this using 2 with x
    simp
  exact isZero_homology_succ_of_bijective (ULift.{u} (ZMod ℓ)) ℓ (natCast_ulift_zmod_self ℓ)
    (isUnit_natCast_ulift_zmod ℓ) hZ hab h1 hbij q

include hZ in
/-- **The Serre-class theorem.** For `Z` simply connected of pointed CW type with `SP p`-local
higher homotopy groups, every positive-degree integral homology group is `SP p`-local. -/
theorem isLocal_singH_succ
    (hloc : ∀ k : ℕ, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (Additive (π_ (k + 2) Z z₀)))
    (k : ℕ) :
    LocalizationCalculus.IsLocal (ArithmeticFracture.SP p)
      (SerreSS.singH (ULift.{u} ℤ) (TopCat.of Z) (k + 1)) := by
  refine isLocal_of_primes p _ fun ℓ hℓ hℓp => ?_
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hB := bijective_smul_homology_of_modl ℓ (TopCat.toSSet.obj (TopCat.of Z)) (k + 1)
    (isZero_modl_homology_succ p hZ hloc ℓ hℓp k) (isZero_modl_homology_succ p hZ hloc ℓ hℓp (k + 1))
  let e := abutmentEquiv (ULift.{u} ℤ) (TopCat.of Z) (k + 1)
  have : (fun x : SerreSS.singH (ULift.{u} ℤ) (TopCat.of Z) (k + 1) => ℓ • x) =
      e.symm ∘ (fun y : mathlibH (ULift.{u} ℤ) (TopCat.of Z) (k + 1) => ℓ • y) ∘ e := by
    funext x
    simp [map_nsmul]
  rw [this]
  exact e.symm.bijective.comp (hB.comp e.bijective)

end StableAdams.ArithmeticFractureSquare.SerreLocal
