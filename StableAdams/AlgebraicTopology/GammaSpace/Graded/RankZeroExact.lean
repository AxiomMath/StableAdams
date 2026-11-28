module

public import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.GammaSpace.Graded.RankSplitting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rank-zero part of an exact additive extension

Restricting a surjective boundary to rank kernels retains its original kernel.
Rank coordinates commute with that restricted boundary.
-/

noncomputable section
universe u v w
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalRankSplitting

variable {A : Type u} {B : Type v} {C : Type w}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (b : B →+ C) (r : C →+ ℤ)

/-- The original boundary restricted to the kernel of its composite rank. -/
def rankKernelBoundary : (r.comp b).ker →+ r.ker where
  toFun x := ⟨b x.val, x.property⟩
  map_zero' := Subtype.ext (map_zero b)
  map_add' x y := Subtype.ext (map_add b x.val y.val)

/-- Forgetting kernel membership recovers the original boundary. -/
theorem rankKernelBoundary_val (x : (r.comp b).ker) :
    (rankKernelBoundary b r x).val = b x.val := rfl

/-- A surjective boundary is still surjective on its actual rank kernels. -/
theorem rankKernelBoundary_surjective (hb : Function.Surjective b) :
    Function.Surjective (rankKernelBoundary b r) := by
  intro c
  obtain ⟨x, hx⟩ := hb c.val
  have hr : (r.comp b) x = 0 := by
    change r (b x) = 0
    rw [hx]
    exact c.property
  exact ⟨⟨x, hr⟩, Subtype.ext hx⟩

/-- An exact inclusion lands in the composite rank kernel. -/
def rankKernelInclusion (i : A →+ B) (he : Function.Exact i b) :
    A →+ (r.comp b).ker :=
  i.codRestrict (r.comp b).ker fun a => by
    change r (b (i a)) = 0
    rw [(he (i a)).mpr ⟨a, rfl⟩, map_zero]

/-- The rank-kernel inclusion keeps the original value. -/
theorem rankKernelInclusion_val (i : A →+ B) (he : Function.Exact i b) (a : A) :
    (rankKernelInclusion b r i he a).val = i a := rfl

/-- Restricting the codomain of an injective inclusion preserves injectivity. -/
theorem rankKernelInclusion_injective (i : A →+ B) (he : Function.Exact i b)
    (hi : Function.Injective i) :
    Function.Injective (rankKernelInclusion b r i he) := by
  intro x y h
  exact hi (congrArg Subtype.val h)

/-- The restricted rank-kernel sequence retains the original exactness. -/
theorem rankKernel_exact (i : A →+ B) (he : Function.Exact i b) :
    Function.Exact (rankKernelInclusion b r i he) (rankKernelBoundary b r) := by
  intro x
  constructor
  · intro hx
    have hz : b x.val = 0 := congrArg Subtype.val hx
    obtain ⟨a, ha⟩ := (he x.val).mp hz
    exact ⟨a, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    exact (he (i a)).mpr ⟨a, rfl⟩

/-- An actual rank kernel vanishes precisely when its rank-one class generates. -/
theorem rankKernel_subsingleton_iff_zmultiples
    {M : Type u} [AddCommGroup M] (s : M →+ ℤ) (t : M) (ht : s t = 1) :
    Subsingleton s.ker ↔ Function.Surjective (fun n : ℤ => n • t) := by
  constructor
  · intro hs x
    let := hs
    refine ⟨s x, ?_⟩
    exact ((rankCoordinates_zero_iff s t ht x).mp (Subsingleton.elim _ _)).symm
  · intro hg
    refine ⟨fun x y => ?_⟩
    have hz (a : s.ker) : a.val = 0 := by
      obtain ⟨n, hn⟩ := hg a.val
      change n • t = a.val at hn
      have he : s (n • t) = 0 := by rw [hn]; exact a.property
      rw [map_zsmul, ht] at he
      have hn0 : n = 0 := by simpa using he
      rw [hn0, zero_zsmul] at hn
      exact hn.symm
    exact Subtype.ext ((hz x).trans (hz y).symm)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalRankSplitting
