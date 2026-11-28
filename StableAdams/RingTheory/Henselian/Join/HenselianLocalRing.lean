module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import StableAdams.RingTheory.Henselian.Join.LocalRing
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.RingTheory.Henselian.EtaleAtSection
import StableAdams.RingTheory.Henselian.NormalDomainCriterion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Artin's join theorem (Hübner–Schmidt 6.1): the algebraic core

Fix an algebraically closed field `Ω`, a subring `A ⊆ Ω` and its integral closure
`Ā = integralClosure A Ω`.  `Ā` is quadratically closed (`quadClosed_intClosure`), hence has
the irreducible intersection property.

For a henselian local subring `H ⊆ Ω` containing `A`, the integral closure `C` of `H` in `Ω` is
local (`HenselianLocalRing.isLocalRing_of_isIntegral`); let `p̄ = 𝔪_C ∩ Ā`.  Then `Ā_{p̄}` is
integral over `H` (`isIntegral_of_mem_locAt`).  If moreover `H ⊆ Ā_{p̄}` (true for henselizations
of normal domains, being ind-étale), the join `D = [H₁, H₂]` is local
(`join_isLocalRing_of_henselian`), its integral closure in `Ω` is the localization `Ā_U`, local
(`isLocalRing_intClosure_join`), and if `D` is normal it is henselian
(`henselianLocalRing_join`).
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing

universe u

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

/-- The integral closure of a subring `A` of `Ω`, as a subring. -/
abbrev intClosure (A : Subring Ω) : Subring Ω := (integralClosure A Ω).toSubring

theorem mem_intClosure {A : Subring Ω} {x : Ω} : x ∈ intClosure A ↔ IsIntegral A x := Iff.rfl

/-- An element integral over `intClosure A` is integral over `A`. -/
theorem isIntegral_of_isIntegral_intClosure {A : Subring Ω} {x : Ω}
    (hx : IsIntegral (intClosure A) x) : IsIntegral A x := by
  have hx' : IsIntegral (integralClosure A Ω) x := hx
  exact isIntegral_trans x hx'

/-- **The integral closure in an algebraically closed field is root-closed in every positive
degree**, in particular quadratically closed. -/
theorem hasRootsOfDegree_intClosure (A : Subring Ω) {n : ℕ} (hn : 0 < n) :
    HasRootsOfDegree n (intClosure A) := by
  intro f hf hd
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map (algebraMap (intClosure A) Ω)) (by
    rw [degree_eq_natDegree (hf.map _).ne_zero, hf.natDegree_map, hd]; exact_mod_cast hn.ne')
  have hrA : IsIntegral A r :=
    isIntegral_of_isIntegral_intClosure ⟨f, hf, by rwa [IsRoot, eval_map] at hr⟩
  refine ⟨⟨r, hrA⟩, ?_⟩
  apply Subtype.val_injective
  change algebraMap (intClosure A) Ω (f.eval ⟨r, hrA⟩) = 0
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
  exact hr

theorem quadClosed_intClosure (A : Subring Ω) : QuadClosed (intClosure A) :=
  hasRootsOfDegree_intClosure A (by norm_num)

/-- The integral closure of a henselian local subring of `Ω` is local. -/
theorem isLocalRing_intClosure_of_henselian (H : Subring Ω) [HenselianLocalRing H] :
    IsLocalRing (intClosure H) := by
  have hle : H ≤ intClosure H := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : H))
  letI : Algebra H (intClosure H) := (Subring.inclusion hle).toAlgebra
  have := algebraIsIntegral_of_forall hle fun x hx => hx
  exact HenselianLocalRing.isLocalRing_of_isIntegral (H := H) (B := intClosure H)

theorem intClosure_mono {A H : Subring Ω} (h : A ≤ H) : intClosure A ≤ intClosure H :=
  fun _ hx => isIntegral_mono h hx

/-- The prime `p̄ = 𝔪_C ∩ Ā` of `Ā = intClosure A` attached to a henselian local `H ⊇ A`. -/
noncomputable def contrPrime {A : Subring Ω} (H : Subring Ω) [HenselianLocalRing H] (h : A ≤ H) :
    Ideal (intClosure A) :=
  haveI := isLocalRing_intClosure_of_henselian H
  (maximalIdeal (intClosure H)).comap (Subring.inclusion (intClosure_mono h))

instance contrPrime.isPrime {A : Subring Ω} (H : Subring Ω) [HenselianLocalRing H] (h : A ≤ H) :
    (contrPrime H h).IsPrime := by
  haveI := isLocalRing_intClosure_of_henselian H
  unfold contrPrime
  exact Ideal.comap_isPrime _ _

/-- **`Ā_{p̄}` is integral over `H`.** -/
theorem isIntegral_of_mem_locAt {A : Subring Ω} (H : Subring Ω) [HenselianLocalRing H] (h : A ≤ H)
    {x : Ω} (hx : x ∈ locAt (intClosure A) (contrPrime H h)) : IsIntegral H x := by
  haveI := isLocalRing_intClosure_of_henselian H
  obtain ⟨a, s, hs, hxs⟩ := hx
  -- `s` is a unit of the local ring `intClosure H`
  have hsC : (Subring.inclusion (intClosure_mono h) s) ∉ maximalIdeal (intClosure H) := hs
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hsC
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.1 hsC
  have hts : (s : Ω) * (t : Ω) = 1 := congrArg Subtype.val ht
  have hs0 : (s : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one hts
  have hx' : x = a * t := by
    rw [← hxs, mul_assoc, hts, mul_one]
  rw [hx']
  exact (isIntegral_mono h a.2).mul t.2

/-- **Locality of the join of two henselian local subrings** (HS 6.1, locality), assuming each lies
in the corresponding localization `Ā_{p̄ᵢ}`. -/
theorem join_isLocalRing_of_henselian (A : Subring Ω) (H₁ H₂ : Subring Ω) [HenselianLocalRing H₁]
    [HenselianLocalRing H₂] (h₁ : A ≤ H₁) (h₂ : A ≤ H₂)
    (hl₁ : H₁ ≤ locAt (intClosure A) (contrPrime H₁ h₁))
    (hl₂ : H₂ ≤ locAt (intClosure A) (contrPrime H₂ h₂)) : IsLocalRing ↥(H₁ ⊔ H₂) := by
  let P : Bool → Ideal (intClosure A) := fun b => Bool.rec (contrPrime H₂ h₂) (contrPrime H₁ h₁) b
  have hP : ∀ b, (P b).IsPrime := fun b => by cases b <;> exact contrPrime.isPrime _ _
  let Hs : Bool → Subring Ω := fun b => Bool.rec H₂ H₁ b
  have hsup : (⨆ b, Hs b) = H₁ ⊔ H₂ := by
    rw [iSup_bool_eq]
  rw [← hsup]
  haveI : ∀ b, (P b).IsPrime := hP
  refine @join_isLocalRing Ω _ (intClosure A) (quadClosed_intClosure A).irredInter Bool _ P hP Hs ?_ ?_
  · intro b; cases b
    · exact hl₂
    · exact hl₁
  · intro b x hx; cases b
    · exact isIntegral_of_mem_locAt H₂ h₂ hx
    · exact isIntegral_of_mem_locAt H₁ h₁ hx

theorem locAt_congr (R : Subring Ω) {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (h : P = Q) :
    locAt R P = locAt R Q := by subst h; rfl

/-- `Ā = intClosure A` is integrally closed in `Ω`: elements integral over a localization of `Ā`
inside `Ω` lie in that localization. -/
theorem mem_locSub_of_isIntegral (A : Subring Ω) (U : Submonoid (intClosure A))
    (h0 : ∀ s ∈ U, (s : Ω) ≠ 0) {x : Ω} (hx : IsIntegral (locSub (intClosure A) U) x) :
    x ∈ locSub (intClosure A) U := by
  haveI := isLocalization_locSub (intClosure A) U h0
  haveI : IsScalarTower (intClosure A) (locSub (intClosure A) U) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization U x hx
  have hmA : IsIntegral A ((m : Ω) * x) := isIntegral_of_isIntegral_intClosure hm
  exact ⟨⟨(m : Ω) * x, hmA⟩, m, m.2, mul_comm _ _⟩

/-- **The integral closure of the join is the localization `Ā_U`, a local ring.** -/
theorem isLocalRing_intClosure_join (A : Subring Ω) (H₁ H₂ : Subring Ω) [HenselianLocalRing H₁]
    [HenselianLocalRing H₂] (h₁ : A ≤ H₁) (h₂ : A ≤ H₂)
    (hl₁ : H₁ ≤ locAt (intClosure A) (contrPrime H₁ h₁))
    (hl₂ : H₂ ≤ locAt (intClosure A) (contrPrime H₂ h₂)) : IsLocalRing ↥(intClosure (H₁ ⊔ H₂)) := by
  obtain ⟨P, hPd⟩ : ∃ P : Bool → Ideal (intClosure A),
      P = fun b => Bool.rec (contrPrime H₂ h₂) (contrPrime H₁ h₁) b := ⟨_, rfl⟩
  have hP : ∀ b, (P b).IsPrime := fun b => by subst hPd; cases b <;> exact contrPrime.isPrime _ _
  haveI : ∀ b, (P b).IsPrime := hP
  have hPt : P true = contrPrime H₁ h₁ := by rw [hPd]
  have hPf : P false = contrPrime H₂ h₂ := by rw [hPd]
  let L := locSub (intClosure A) (complSup P)
  have h0 := complSup_ne_zero (intClosure A) P
  have hLoc : IsLocalization (complSup P) L := isLocalization_locSub _ _ h0
  have : Nontrivial L := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hLloc : IsLocalRing L := (quadClosed_intClosure A).irredInter.isLocalRing_localization P L
  -- `intClosure (H₁ ⊔ H₂) = L`
  have hDL : H₁ ⊔ H₂ ≤ L := sup_le
    (hl₁.trans ((locAt_congr _ hPt).symm.le.trans (locAt_le_locSub (intClosure A) P true)))
    (hl₂.trans ((locAt_congr _ hPf).symm.le.trans (locAt_le_locSub (intClosure A) P false)))
  have hle : intClosure (H₁ ⊔ H₂) ≤ L := fun x hx =>
    mem_locSub_of_isIntegral A _ h0 (isIntegral_mono hDL hx)
  -- `L` is integral over the join (as in `join_isLocalRing`)
  have hiD : ∀ b, ∀ x ∈ locAt (intClosure A) (P b), IsIntegral ↥(H₁ ⊔ H₂) x := by
    intro b x hx
    cases b
    · rw [locAt_congr _ hPf] at hx
      exact isIntegral_mono le_sup_right (isIntegral_of_mem_locAt H₂ h₂ hx)
    · rw [locAt_congr _ hPt] at hx
      exact isIntegral_mono le_sup_left (isIntegral_of_mem_locAt H₁ h₁ hx)
  have hLint : ∀ x ∈ L, IsIntegral ↥(H₁ ⊔ H₂) x := by
    intro x hx
    obtain ⟨a, s, hs, rfl⟩ := (mem_locSub_iff _ h0 x).1 hx
    have hinv : IsIntegral ↥(H₁ ⊔ H₂) ((s : Ω)⁻¹) := by
      refine Submonoid.iSup_induction (fun i => (P i).primeCompl)
        (motive := fun s : intClosure A => IsIntegral ↥(H₁ ⊔ H₂) ((s : Ω)⁻¹)) hs ?_ ?_ ?_
      · intro i x hx; exact hiD i _ (inv_mem_locSub _ hx)
      · simpa using isIntegral_one
      · intro x y hx hy; rw [Subring.coe_mul, mul_inv]; exact hx.mul hy
    exact (hiD true _ (le_locSub _ _ a.2)).mul hinv
  have hge : L ≤ intClosure (H₁ ⊔ H₂) := fun x hx => hLint x hx
  have heq : intClosure (H₁ ⊔ H₂) = L := le_antisymm hle hge
  rw [heq]; exact hLloc

/-- **HS 6.1, henselian part**: if the join is moreover integrally closed, it is a henselian local
ring. -/
theorem henselianLocalRing_join (A : Subring Ω) (H₁ H₂ : Subring Ω) [HenselianLocalRing H₁]
    [HenselianLocalRing H₂] (h₁ : A ≤ H₁) (h₂ : A ≤ H₂)
    (hl₁ : H₁ ≤ locAt (intClosure A) (contrPrime H₁ h₁))
    (hl₂ : H₂ ≤ locAt (intClosure A) (contrPrime H₂ h₂)) [IsIntegrallyClosed ↥(H₁ ⊔ H₂)] :
    HenselianLocalRing ↥(H₁ ⊔ H₂) := by
  haveI := join_isLocalRing_of_henselian A H₁ H₂ h₁ h₂ hl₁ hl₂
  have hE := isLocalRing_intClosure_join A H₁ H₂ h₁ h₂ hl₁ hl₂
  haveI : FaithfulSMul ↥(H₁ ⊔ H₂) Ω := ⟨fun {a b} h => Subtype.ext (by simpa using h 1)⟩
  exact henselianLocalRing_of_isLocalRing_integralClosure (D := ↥(H₁ ⊔ H₂)) (Ω := Ω) hE

end StableAdams.HenselianJoin
