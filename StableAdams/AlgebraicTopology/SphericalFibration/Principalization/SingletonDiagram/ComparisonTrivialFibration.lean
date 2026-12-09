module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.ComparisonLiftInvariant
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.MatchingMapTrivialFibration
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.ComparisonLiftMatching
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `ρ : Nat_k(F, E) → Nat_k(F, K)` is a trivial Serre fibration

* `rgood_succ`: the inductive step. Naturality for every rigid map follows from the unique
  factorization `f = (S ⟶ supp f) ≫ (supp f ⟶ T)`: the matching condition gives naturality for the
  retraction and the latching prescription for the inclusion; equal-degree nonidentity maps are
  covered by this factorization.
* **`rho_hasRLPSet`**: right lifting against every `∂I^m ⊆ I^m` (including `m = 0`: surjectivity).
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]
  {m : ℕ} {g : C(cubeBoundary m, NE Yf E)} {h : C(Cube m, NE Yf (Kfun E))}

theorem exists_crd_not_mem {U T : Rig n} (hUT : U.carrier ⊆ T.carrier) (hne : U.carrier ≠ T.carrier) :
    ∃ j : Crd T, j.1.succ ∉ U.carrier := by
  obtain ⟨a, haT, haU⟩ := Finset.exists_of_ssubset ⟨hUT, fun h' => hne (Finset.Subset.antisymm hUT h')⟩
  have ha0 : a ≠ 0 := fun h' => haU (h' ▸ U.base_mem)
  exact ⟨⟨a.pred ha0, by rw [Fin.succ_pred]; exact haT⟩, by rw [Fin.succ_pred]; exact haU⟩

theorem rgood_succ {k : ℕ} (hk : 1 ≤ k) {L : ∀ S : Rig n, C(Fobj Yf S × Cube m, E.obj S)}
    (hL : RGood g h k L) (hmS : ∀ S : Rig n, 2 ≤ RigidSubset.deg S → ∀ r, HasRLPSet (cubeBoundary r) (mS E S)) :
    ∃ L', RGood g h (k + 1) L' := by
  classical
  choose ℓ hℓA hℓm using fun (S : Rig n) (hS : RigidSubset.deg S = k + 1) =>
    step_lift hL hS (hmS S (by omega))
  let L' : ∀ S : Rig n, C(Fobj Yf S × Cube m, E.obj S) := fun S =>
    if hS : RigidSubset.deg S = k + 1 then ℓ S hS else L S
  have hlow : ∀ S, RigidSubset.deg S ≤ k → L' S = L S := fun S hS => by
    simp only [L']; rw [dite_eq_right (by omega)]
  have hhigh : ∀ S (hS : RigidSubset.deg S = k + 1), L' S = ℓ S hS := fun S hS => by
    simp only [L']; rw [dite_eq_left hS]
  -- naturality for retractions
  have hretr : ∀ (S U : Rig n) (hUS : U.carrier ⊆ S.carrier), RigidSubset.deg S ≤ k + 1 → ∀ x t,
      E.map (RigidSubset.retr hUS) (L' S (x, t)) = L' U (Fmap Yf (RigidSubset.retr hUS) x, t) := by
    intro S U hUS hS x t
    by_cases hUS' : U.carrier = S.carrier
    · obtain rfl : U = S := RigidSubset.ext hUS'
      rw [retr_self, E.map_id, Fmap_id]; rfl
    · have hss : U.carrier ⊂ S.carrier := ⟨hUS, fun h' => hUS' (Finset.Subset.antisymm hUS h')⟩
      have hUd : RigidSubset.deg U ≤ k := by have := RigidSubset.deg_lt_of_ssubset hss; omega
      rw [hlow U hUd]
      by_cases hSk : RigidSubset.deg S = k + 1
      · rw [hhigh S hSk]
        have := congrArg (fun z => (mt E z).1 ⟨U, hss⟩) (hℓm S hSk (x, t))
        exact this
      · rw [hlow S (by omega)]
        exact hL.2.2.2 S U _ (by omega) hUd x t
  -- naturality for inclusions
  have hincl : ∀ (U T : Rig n) (hUT : U.carrier ⊆ T.carrier), RigidSubset.deg T ≤ k + 1 → ∀ y t,
      E.map (RigidSubset.incl hUT) (L' U (y, t)) = L' T (Fmap Yf (RigidSubset.incl hUT) y, t) := by
    intro U T hUT hT y t
    by_cases hUT' : U.carrier = T.carrier
    · obtain rfl : U = T := RigidSubset.ext hUT'
      rw [incl_self, E.map_id, Fmap_id]; rfl
    · have hss : U.carrier ⊂ T.carrier := ⟨hUT, fun h' => hUT' (Finset.Subset.antisymm hUT h')⟩
      have hUd : RigidSubset.deg U ≤ k := by have := RigidSubset.deg_lt_of_ssubset hss; omega
      rw [hlow U hUd]
      by_cases hTk : RigidSubset.deg T = k + 1
      · obtain ⟨j, hj⟩ := exists_crd_not_mem hUT hUT'
        have hcj : coord Yf (Fmap Yf (RigidSubset.incl hUT) y) j = Yf.y₀ j.1 := by
          rw [coord_Fmap, dite_eq_right (show j.1.succ ∉ (RigidSubset.incl hUT).supp from hj)]
        have hUD : U.carrier ⊆ (del T j).carrier := fun a ha =>
          Finset.mem_erase.2 ⟨fun h' => hj (h' ▸ ha), hUT ha⟩
        have hD : RigidSubset.deg (del T j) ≤ k := by have := deg_del T j; omega
        rw [hhigh T hTk, hℓA T hTk _ (Or.inr (mem_iUnion.2 ⟨j, hcj⟩)), Gfun_lat hL hTk j _ hcj t]
        show _ = E.map _ (L (del T j) (Fmap Yf _ (Fmap Yf _ y), t))
        rw [← Fmap_comp, incl_comp_retr_sub hUT (del_subset T j) hUD,
          ← hL.2.2.2 U (del T j) (RigidSubset.incl hUD) hUd hD, ← ConcreteCategory.comp_apply,
          ← E.map_comp, incl_comp_incl]
      · rw [hlow T (by omega)]
        exact hL.2.2.2 U T _ hUd (by omega) y t
  refine ⟨L', fun S hS x t => ?_, fun S hS x s => ?_, fun S hS x t => ?_, fun S T f hS hT x t => ?_⟩
  · rw [hlow S (by omega)]; exact hL.1 S hS x t
  · by_cases hSk : RigidSubset.deg S = k + 1
    · rw [hhigh S hSk, hℓA S hSk _ (Or.inl s.2)]
      exact Gfun_bdry S x s
    · rw [hlow S (by omega)]; exact hL.2.1 S (by omega) x s
  · by_cases hSk : RigidSubset.deg S = k + 1
    · have h2 : 2 ≤ RigidSubset.deg S := by omega
      rw [hhigh S hSk, ← qS_comp_mS h2, ContinuousMap.comp_apply, hℓm S hSk]
      exact qS_hM hL hSk h2 x t
    · rw [hlow S (by omega)]; exact hL.2.2.1 S (by omega) x t
  · rw [← RigidSubset.retr_comp_incl f, E.map_comp, ConcreteCategory.comp_apply, hretr S _ f.le_src hS,
      hincl _ T f.le_tgt hT, ← Fmap_comp]

theorem deg_le_n (S : Rig n) : RigidSubset.deg S ≤ n := by
  unfold RigidSubset.deg
  calc (S.carrier.erase 0).card ≤ (Finset.univ.erase (0 : Fin (n + 1))).card :=
        Finset.card_le_card (Finset.erase_subset_erase _ (Finset.subset_univ _))
    _ = n := by simp

variable (Yf E) in
/-- **`ρ` has the right lifting property against every disk boundary.** -/
theorem rho_hasRLPSet (hR : IsReedyFibrant E) (hrw : ∀ S, IsCubicalWeakEquivalence (rmap E S)) (m : ℕ) :
    HasRLPSet (cubeBoundary m) (rhoK Yf E) := by
  intro g h hgh
  have hmS := mS_hasRLPSet hR hrw
  have hall : ∀ k, 1 ≤ k → ∃ L, RGood g h k L := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨_, rgood_one hgh⟩
    | succ k hk ih =>
      obtain ⟨L, hL⟩ := ih
      exact rgood_succ hk hL hmS
  obtain ⟨L, hL⟩ := hall (n + 1) (by omega)
  have hd : ∀ S : Rig n, RigidSubset.deg S ≤ n + 1 := fun S => (deg_le_n S).trans (by omega)
  have hgen := StableAdams.ArithmeticFractureSquare.Serre.isGeneratedBy_tests_of_compact.{u} (Cube m)
  let lset : Cube m → NatSet Yf E := fun t =>
    ⟨fun S => WithGeneratedByTopology.equiv (curryOf (L S) t), fun S T f x =>
      hL.2.2.2 S T f (hd S) (hd T) x t⟩
  have hlc : Continuous lset := Continuous.subtype_mk (continuous_pi fun S =>
    WithGeneratedByTopology.continuous_equiv.comp (curryOf (L S)).continuous) _
  refine ⟨⟨WithGeneratedByTopology.equiv.symm ∘ lset, StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp hlc⟩,
    fun s => ?_, ?_⟩
  · show WithGeneratedByTopology.equiv.symm (lset s) = g s
    apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := NatSet Yf E)).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (funext fun S => ContinuousMapGeneratedBy.ext (funext fun x =>
      hL.2.1 S (hd S) x s))
  · ext t
    apply (WithGeneratedByTopology.equiv (X := tests.{u}) (Y := NatSet Yf (Kfun E))).injective
    show rhoSet (lset t) = nat (h t)
    exact Subtype.ext (funext fun S => ContinuousMapGeneratedBy.ext (funext fun x =>
      hL.2.2.1 S (hd S) x t))

end StableAdams.ConnectiveComplexKTheory.Principalization
