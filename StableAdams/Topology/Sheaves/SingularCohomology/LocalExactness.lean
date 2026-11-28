module

public import StableAdams.Topology.Sheaves.SingularCohomology.LocallyZeroQuotient
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local exactness of the singular cochain sheaves

The singular cochain complex `Q^•` is exact in
positive degrees locally at every point having arbitrarily small open neighbourhoods `N` with
`ConstCoh.H k (Sing N) (n + 1) = 0` (e.g. the acyclic neighbourhoods of the analytic point spaces).

* **`simpD_exact_of_vanish`**: if `ConstCoh.H k S (n + 1) = 0`, every simplicial `(n+1)`-cocycle `S_{n+1} → k`
  is a coboundary (`concHEquivConstCoh`);
* **`qD_locally_exact`**: a cocycle of `Q^{n+1}(U)` is, near every such point, the coboundary of a section of `Qⁿ`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Simplicial StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable (k : Type u) [Field k]

/-- **Vanishing `ConstCoh` in degree `n + 1` makes simplicial `(n+1)`-cocycles coboundaries.** -/
theorem simpD_exact_of_vanish (S : SSet.{u}) (n : ℕ) (h : ∀ c : ConstCoh.H k S (n + 1), c = 0)
    (f : S _⦋n + 1⦌ → k) (hf : simpD k S (n + 1) f = 0) : ∃ b : S _⦋n⦌ → k, simpD k S n b = f := by
  let z : (simpD k S (n + 1)).ker := ⟨f, hf⟩
  let cls : Resolution.concH (fun m => S _⦋m⦌ → k) (simpD k S) (n + 1) := QuotientAddGroup.mk z
  have hcls : cls = 0 := (concHEquivConstCoh k S (n + 1)).injective (by rw [h (concHEquivConstCoh k S (n + 1) cls), map_zero])
  have hmem := (QuotientAddGroup.eq_zero_iff z).1 hcls
  rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range] at hmem
  exact hmem

variable {X : TopCat.{u}}

/-- **Local exactness of `Q^•` in positive degrees.** -/
theorem qD_locally_exact (n : ℕ) {U : Opens X} (q : (qPre (X := X) k (n + 1)).obj (op U))
    (hq : (qD k (n + 1)).app (op U) q = 0) {x : X} (hx : x ∈ U)
    (hloc : ∀ O : Opens X, x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0) :
    ∃ (W : Opens X) (h : W ≤ U), x ∈ W ∧ ∃ b : (qPre (X := X) k n).obj (op W),
      (qD k n).app (op W) b = (qPre k (n + 1)).map (homOfLE h).op q := by
  induction q using QuotientAddGroup.induction_on with
  | H c =>
    have hdc : (cochD k (n + 1)).app (op U) c ∈ locZero k (n + 2) U := (QuotientAddGroup.eq_zero_iff _).1 hq
    obtain ⟨W0, h0, hxW0, e0⟩ := hdc x hx
    obtain ⟨N, hxN, hNW0, hvan⟩ := hloc W0 hxW0
    let hNU : N ≤ U := hNW0.trans (leOfHom h0)
    have hdcN : (cochD k (n + 1)).app (op N) ((cochPre k (n + 1)).map (homOfLE hNU).op c) = 0 := by
      have nat := congrArg (fun f => f c) (congrArg ConcreteCategory.hom
        ((cochD (X := X) k (n + 1)).naturality (homOfLE hNU).op))
      simp only [ConcreteCategory.comp_apply] at nat
      rw [nat]
      have hh : homOfLE hNU = homOfLE hNW0 ≫ h0 := Subsingleton.elim _ _
      rw [hh, cochPre_map_comp_apply, e0, map_zero]
    obtain ⟨b, hb⟩ := simpD_exact_of_vanish k (TopCat.toSSet.obj (TopCat.of N)) n hvan _ hdcN
    refine ⟨N, hNU, hxN, QuotientAddGroup.mk b, ?_⟩
    change (QuotientAddGroup.mk (simpD k _ n b) : _ ⧸ _) = QuotientAddGroup.mk _
    rw [hb]

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
