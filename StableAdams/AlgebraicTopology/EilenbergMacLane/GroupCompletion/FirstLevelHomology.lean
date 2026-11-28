module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Reduced.DegreeOneCocycle
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `H̃₁` of the first level of a discrete Γ-space is the group completion

For a commutative monoid `M`, the first level `∇(H M)₁` of the discrete Γ-space `H M` has `1`-simplices `M` and
`2`-simplices `M × M`, with faces `(a, b) ↦ b, a + b, a` (`val1_face_zero`, `val1_face_one`, `val1_face_two`).
Pointed degree-`1` cocycles with values in an abelian group `A` are exactly additive maps `M →+ A`.

`GpIso f` for `f : M →+ M'`: precomposition `(M' →+ A) → (M →+ A)` is bijective for every abelian group `A`
in the same universe (that is, `f` induces an isomorphism of Grothendieck groups).

**`isIso_redHomology_one_monoidGamma`**: if `GpIso f`, then `∇(H f)₁` induces an isomorphism on `H̃₁(-; R)`, for
every coefficient module `R`. **`gpIso_natCast`**: `ℕ → ℤ` satisfies `GpIso`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial HomologicalComplex

universe u

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.GammaConnectivity

/-- `f` induces a bijection on additive maps to every abelian group (an isomorphism of group completions). -/
def GpIso {M M' : Type u} [AddCommMonoid M] [AddCommMonoid M'] (f : M →+ M') : Prop :=
  ∀ (A : Type u) [AddCommGroup A], Function.Bijective (fun h : M' →+ A => h.comp f)

/-- **`ℕ → ℤ` is a group completion.** -/
theorem gpIso_natCast : GpIso.{0} (Nat.castAddMonoidHom ℤ) := by
  intro A _
  refine ⟨fun h h' e => ?_, fun k => ⟨zmultiplesHom A (k 1), ?_⟩⟩
  · apply AddMonoidHom.ext_int
    have := DFunLike.congr_fun e 1
    simpa using this
  · apply AddMonoidHom.ext_nat
    simp

section Level

variable (M : Type u) [AddCommMonoid M]

/-- A `1`-simplex of `∇(H M)₁`. -/
def vec1 (m : M) : ((gammaSpace M).nablaLevel 1).obj (op ⦋1⦌) :=
  (⟨![0, m], rfl⟩ : Vec M (FinPt.of 1))

/-- A `2`-simplex of `∇(H M)₁`. -/
def vec2 (a b : M) : ((gammaSpace M).nablaLevel 1).obj (op ⦋2⦌) :=
  (⟨![0, a, b], rfl⟩ : Vec M (FinPt.of 2))

variable {M}

/-- The value of a `1`-simplex. -/
def val1 (v : ((gammaSpace M).nablaLevel 1).obj (op ⦋1⦌)) : M := (v : Vec M (FinPt.of 1)).1 1

theorem vec1_val1 (v : ((gammaSpace M).nablaLevel 1).obj (op ⦋1⦌)) : vec1 M (val1 v) = v := by
  refine Subtype.ext (funext fun s => ?_)
  fin_cases s
  · exact (v : Vec M (FinPt.of 1)).2.symm
  · rfl

theorem val1_vec1 (m : M) : val1 (vec1 M m) = m := rfl

theorem vec1_zero : vec1 M 0 = (((gammaSpace M).nablaLevel 1).obj (op ⦋1⦌)).point := by
  refine Subtype.ext (funext fun s => ?_)
  fin_cases s <;> rfl

/-- The value of a `2`-simplex at `i`. -/
def val2 (x : ((gammaSpace M).nablaLevel 1).obj (op ⦋2⦌)) (i : Fin 3) : M := (x : Vec M (FinPt.of 2)).1 i

theorem push_two_one (d : FinPt.of 2 ⟶ FinPt.of 1) (v : Vec M (FinPt.of 2)) :
    (push d v).1 1 = (if d.toFun 1 = 1 then v.1 1 else 0) + (if d.toFun 2 = 1 then v.1 2 else 0) := by
  rw [push_apply_ne _ _ (by decide), Finset.sum_filter, Fin.sum_univ_three, d.map_zero]
  simp

theorem push_two_one_of {d : FinPt.of 2 ⟶ FinPt.of 1} (v : Vec M (FinPt.of 2)) (c₁ c₂ : Fin 2)
    (h₁ : d.toFun 1 = c₁) (h₂ : d.toFun 2 = c₂) :
    (push d v).1 1 = (if c₁ = 1 then v.1 1 else 0) + (if c₂ = 1 then v.1 2 else 0) := by
  rw [push_two_one, h₁, h₂]

theorem val1_face_zero (x : ((gammaSpace M).nablaLevel 1).obj (op ⦋2⦌)) :
    val1 (face ((gammaSpace M).nablaLevel 1) 0 x) = val2 x 2 := by
  have h := push_two_one_of (M := M) (d := ((sphere 1).map (SimplexCategory.δ (0 : Fin 3)).op : FinPt.of 2 ⟶ FinPt.of 1))
    (x : Vec M (FinPt.of 2)) 0 1 (by decide) (by decide)
  simp only [show ((0 : Fin 2) = 1) = False by decide, show ((1 : Fin 2) = 1) = True by decide, ite_true, ite_false,
    add_zero, zero_add] at h
  exact h

theorem val1_face_one (x : ((gammaSpace M).nablaLevel 1).obj (op ⦋2⦌)) :
    val1 (face ((gammaSpace M).nablaLevel 1) 1 x) = val2 x 1 + val2 x 2 := by
  have h := push_two_one_of (M := M) (d := ((sphere 1).map (SimplexCategory.δ (1 : Fin 3)).op : FinPt.of 2 ⟶ FinPt.of 1))
    (x : Vec M (FinPt.of 2)) 1 1 (by decide) (by decide)
  simp only [show ((0 : Fin 2) = 1) = False by decide, show ((1 : Fin 2) = 1) = True by decide, ite_true, ite_false,
    add_zero, zero_add] at h
  exact h

theorem val1_face_two (x : ((gammaSpace M).nablaLevel 1).obj (op ⦋2⦌)) :
    val1 (face ((gammaSpace M).nablaLevel 1) 2 x) = val2 x 1 := by
  have h := push_two_one_of (M := M) (d := ((sphere 1).map (SimplexCategory.δ (2 : Fin 3)).op : FinPt.of 2 ⟶ FinPt.of 1))
    (x : Vec M (FinPt.of 2)) 1 0 (by decide) (by decide)
  simp only [show ((0 : Fin 2) = 1) = False by decide, show ((1 : Fin 2) = 1) = True by decide, ite_true, ite_false,
    add_zero, zero_add] at h
  exact h

theorem val2_vec2_one (a b : M) : val2 (vec2 M a b) 1 = a := rfl

theorem val2_vec2_two (a b : M) : val2 (vec2 M a b) 2 = b := rfl

/-- The additive map of a pointed cocycle. -/
def cocycleHom {A : Type u} [AddCommGroup A] (g : ((gammaSpace M).nablaLevel 1).obj (op ⦋1⦌) → A)
    (h0 : g (((gammaSpace M).nablaLevel 1).obj (op ⦋1⦌)).point = 0)
    (hc : ∀ x, g (face ((gammaSpace M).nablaLevel 1) 0 x) - g (face ((gammaSpace M).nablaLevel 1) 1 x) +
      g (face ((gammaSpace M).nablaLevel 1) 2 x) = 0) : M →+ A where
  toFun m := g (vec1 M m)
  map_zero' := by rw [vec1_zero]; exact h0
  map_add' a b := by
    have := hc (vec2 M a b)
    rw [← vec1_val1 (face _ 0 _), ← vec1_val1 (face _ 1 _), ← vec1_val1 (face _ 2 _), val1_face_zero,
      val1_face_one, val1_face_two, val2_vec2_one, val2_vec2_two] at this
    show g (vec1 M (a + b)) = g (vec1 M a) + g (vec1 M b)
    have e : g (vec1 M (a + b)) - (g (vec1 M a) + g (vec1 M b)) =
        -(g (vec1 M b) - g (vec1 M (a + b)) + g (vec1 M a)) := by abel
    rw [this, neg_zero] at e
    exact sub_eq_zero.1 e

end Level

section Main

variable {M M' : Type} [AddCommMonoid M] [AddCommMonoid M']

theorem nablaLevelMap_one_app_one (f : M →+ M') (v : ((gammaSpace M).nablaLevel 1).obj (op ⦋1⦌)) :
    val1 (((GammaSpace.nablaLevelMap (StableAdams.ConnectiveComplexKTheory.KGeom.gammaMonoidMap f) 1).app (op ⦋1⦌)).toFun v) =
      f (val1 v) := rfl

theorem nablaLevelMap_one_vec1 (f : M →+ M') (m : M) :
    ((GammaSpace.nablaLevelMap (StableAdams.ConnectiveComplexKTheory.KGeom.gammaMonoidMap f) 1).app (op ⦋1⦌)).toFun (vec1 M m) =
      vec1 M' (f m) := by
  rw [← vec1_val1 (((GammaSpace.nablaLevelMap (StableAdams.ConnectiveComplexKTheory.KGeom.gammaMonoidMap f) 1).app (op ⦋1⦌)).toFun
    (vec1 M m)), nablaLevelMap_one_app_one, val1_vec1]

theorem isZero_redChains_zero_monoidGamma (R : ModuleCat.{0} ℤ) (N : Type) [AddCommMonoid N] :
    IsZero ((redChains R ((gammaSpace N).nablaLevel 1)).X 0) :=
  @isZero_ZT_of_subsingleton R (((gammaSpace N).nablaLevel 1).obj (op ⦋0⦌))
    (nablaLevel_zero_subsingleton (gammaSpace N) 0)

/-- **The group completion in degree one**: if `f` induces an isomorphism of group completions, then
`∇(H f)₁` induces an isomorphism on `H̃₁(-; R)`. -/
theorem isIso_redHomology_one_monoidGamma (R : ModuleCat.{0} ℤ) (f : M →+ M') (hf : GpIso f) :
    IsIso (homologyMap (redChainsMap R (GammaSpace.nablaLevelMap (StableAdams.ConnectiveComplexKTheory.KGeom.gammaMonoidMap f) 1)) 1) := by
  refine isIso_redHomology_one _ (isZero_redChains_zero_monoidGamma R M) (isZero_redChains_zero_monoidGamma R M')
    fun T g hg => ?_
  let h := cocycleHom g hg.1 hg.2
  obtain ⟨h', hh'⟩ := (hf (R ⟶ T)).2 h
  have hh0 : h'.comp f = h := hh'
  have hh'' : ∀ m, h' (f m) = g (vec1 M m) := fun m => DFunLike.congr_fun hh0 m
  refine ⟨fun v => h' (val1 v), ⟨⟨?_, fun x => ?_⟩, funext fun v => ?_⟩, ?_⟩
  · exact h'.map_zero
  · simp only
    rw [val1_face_zero, val1_face_one, val1_face_two, map_add]
    abel
  · simp only
    rw [nablaLevelMap_one_app_one, hh'', vec1_val1]
  · rintro g'' ⟨hc, he⟩
    let k := cocycleHom g'' hc.1 hc.2
    have hk : k.comp f = h := by
      refine AddMonoidHom.ext fun m => ?_
      change g'' (vec1 M' (f m)) = g (vec1 M m)
      rw [← nablaLevelMap_one_vec1 f m, ← he]
    have hkh : k = h' := (hf (R ⟶ T)).1 (hk.trans hh0.symm)
    funext v
    rw [← hkh, ← vec1_val1 v]
    rfl

end Main

end StableAdams.ConnectiveComplexKTheory.HZ
