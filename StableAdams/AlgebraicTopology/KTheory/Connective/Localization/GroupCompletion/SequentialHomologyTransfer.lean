module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.BGLHomology
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.RectificationFoldAction
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transfer of the sequential homology datum along localizations; naturality of the Γ-fold action

* **`seqData_of_iso`**: `SeqData` transfers along isomorphisms commuting with the data;
* **`seqData_of_loc`**: `SeqData (φ₀, ψ₀, u₀)` transfers to `(φ, ψ, u)` along `S`-localizations `λ_M : M₀ → M`,
  `λ_N : N₀ → N` (kernel `S`-torsion, `S`-multiples of every element in the image) into `S`-local modules, when
  `λ_M φ₀ = φ λ_M`, `λ_N ψ₀ = ψ λ_N`, `u λ_M = λ_N u₀` and `u φ = ψ u`;
* **`actH_natural`**: the Γ-fold action `actH` is natural in maps of special Γ-spaces:
  `actH A v ≫ H(φ) = H(φ) ≫ actH B (φ v)` (`segalMap_naturality`).
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar StableAdams.ConnectiveComplexKTheory.HomologicalFibre

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

section Alg

variable {M₀ N₀ M N : Type} [AddCommGroup M₀] [AddCommGroup N₀] [AddCommGroup M] [AddCommGroup N]
  [iM₀ : Module ℤ M₀] [iN₀ : Module ℤ N₀] [iM : Module ℤ M] [iN : Module ℤ N]
  {φ₀ : M₀ →ₗ[ℤ] M₀} {ψ₀ : N₀ →ₗ[ℤ] N₀} {u₀ : M₀ →ₗ[ℤ] N₀}
  {φ : M →ₗ[ℤ] M} {ψ : N →ₗ[ℤ] N} {u : M →ₗ[ℤ] N} (lM : M₀ →ₗ[ℤ] M) (lN : N₀ →ₗ[ℤ] N)
  (hφ : lM ∘ₗ φ₀ = φ ∘ₗ lM) (hψ : lN ∘ₗ ψ₀ = ψ ∘ₗ lN) (hu : u ∘ₗ lM = lN ∘ₗ u₀) (huφ : u ∘ₗ φ = ψ ∘ₗ u)

lemma pow_comm {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    {f : A →ₗ[ℤ] A} {g : B →ₗ[ℤ] B} {l : A →ₗ[ℤ] B} (h : l ∘ₗ f = g ∘ₗ l) (k : ℕ) (x : A) :
    l ((f ^ k) x) = (g ^ k) (l x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    exact congrArg (g ^ k) (LinearMap.congr_fun h x)

include hφ hψ hu huφ

/-- **`SeqData` transfers along isomorphisms.** -/
theorem seqData_of_iso (hM : Function.Bijective lM) (hN : Function.Bijective lN) (h : SeqData φ₀ ψ₀ u₀) :
    SeqData φ ψ u := by
  obtain ⟨-, hb, hs, hk⟩ := h
  refine ⟨huφ, ⟨fun y y' e => ?_, fun y => ?_⟩, fun y => ?_, fun x x' e => ?_⟩
  · obtain ⟨n, rfl⟩ := hN.2 y
    obtain ⟨n', rfl⟩ := hN.2 y'
    rw [← LinearMap.comp_apply ψ lN, ← LinearMap.comp_apply ψ lN, ← hψ] at e
    exact congrArg lN (hb.1 (hN.1 e))
  · obtain ⟨n, rfl⟩ := hN.2 y
    obtain ⟨m, rfl⟩ := hb.2 n
    exact ⟨lN m, (LinearMap.congr_fun hψ m).symm⟩
  · obtain ⟨n, rfl⟩ := hN.2 y
    obtain ⟨k, x, hx⟩ := hs n
    refine ⟨k, lM x, ?_⟩
    rw [← pow_comm hψ, hx]
    exact (LinearMap.congr_fun hu x).symm
  · obtain ⟨m, rfl⟩ := hM.2 x
    obtain ⟨m', rfl⟩ := hM.2 x'
    have e1 : lN (u₀ m) = lN (u₀ m') := by
      rw [← LinearMap.comp_apply lN u₀, ← LinearMap.comp_apply lN u₀, ← hu]
      exact e
    obtain ⟨k, hk'⟩ := hk m m' (hN.1 e1)
    exact ⟨k, by rw [← pow_comm hφ, ← pow_comm hφ, hk']⟩

variable (S : Submonoid ℤ)

/-- **`SeqData` transfers along `S`-localizations into `S`-local modules.** -/
theorem seqData_of_loc (hlM : (∀ a, lM a = 0 → ∃ s ∈ S, s • a = 0) ∧ ∀ b, ∃ s ∈ S, ∃ a, s • b = lM a)
    (hlN : (∀ a, lN a = 0 → ∃ s ∈ S, s • a = 0) ∧ ∀ b, ∃ s ∈ S, ∃ a, s • b = lN a)
    (hMl : ∀ s ∈ S, Function.Bijective (fun b : M => s • b))
    (hNl : ∀ s ∈ S, Function.Bijective (fun b : N => s • b)) (h : SeqData φ₀ ψ₀ u₀) : SeqData φ ψ u := by
  obtain rfl : iM₀ = AddCommGroup.toIntModule M₀ := Subsingleton.elim _ _
  obtain rfl : iN₀ = AddCommGroup.toIntModule N₀ := Subsingleton.elim _ _
  obtain rfl : iM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  obtain rfl : iN = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  obtain ⟨-, hb, hs, hk⟩ := h
  have hψinj : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).2 fun y hy => ?_
    obtain ⟨s, hsS, n, hn⟩ := hlN.2 y
    have h1 : lN (ψ₀ n) = 0 := by
      rw [← LinearMap.comp_apply lN ψ₀, hψ, LinearMap.comp_apply, ← hn, map_zsmul, hy, smul_zero]
    obtain ⟨t, htS, ht⟩ := hlN.1 _ h1
    have h2 : ψ₀ (t • n) = 0 := by rw [map_zsmul, ht]
    have h3 : t • n = 0 := by
      have := hb.1 (show ψ₀ (t • n) = ψ₀ 0 by rw [h2, map_zero])
      exact this
    have h4 : (t * s) • y = 0 := by rw [mul_smul, hn, ← map_zsmul, h3, map_zero]
    exact (hNl _ (S.mul_mem htS hsS)).1 (show (t * s) • y = (t * s) • (0 : N) by rw [h4, smul_zero])
  refine ⟨huφ, ⟨hψinj, fun y => ?_⟩, fun y => ?_, fun x x' e => ?_⟩
  · obtain ⟨s, hsS, n, hn⟩ := hlN.2 y
    obtain ⟨m, rfl⟩ := hb.2 n
    obtain ⟨z, hz⟩ := (hNl s hsS).2 (lN m)
    refine ⟨z, (hNl s hsS).1 ?_⟩
    change s • ψ z = s • y
    rw [← map_zsmul, show s • z = lN m from hz, hn]
    exact (LinearMap.congr_fun hψ m).symm
  · obtain ⟨s, hsS, n, hn⟩ := hlN.2 y
    obtain ⟨k, x, hx⟩ := hs n
    obtain ⟨x', hx'⟩ := (hMl s hsS).2 (lM x)
    refine ⟨k, x', (hNl s hsS).1 ?_⟩
    change s • (ψ ^ k) y = s • u x'
    rw [← map_zsmul, ← map_zsmul, show s • x' = lM x from hx', hn, ← pow_comm hψ, hx]
    exact (LinearMap.congr_fun hu x).symm
  · obtain ⟨s, hsS, m, hm⟩ := hlM.2 x
    obtain ⟨s', hs'S, m', hm'⟩ := hlM.2 x'
    have key : ∀ a, lN (u₀ a) = u (lM a) := fun a => (LinearMap.congr_fun hu a).symm
    have e1 : lN (u₀ (s' • m)) = lN (u₀ (s • m')) := by
      simp only [key, map_zsmul]
      rw [← hm, ← hm']
      simp only [map_zsmul, e]
      exact smul_comm s' s _
    have e2 : lN (u₀ (s' • m) - u₀ (s • m')) = 0 := by rw [map_sub, e1, sub_self]
    obtain ⟨t, htS, ht⟩ := hlN.1 _ e2
    have e3 : u₀ (t • s' • m) = u₀ (t • s • m') := by
      have : u₀ (t • s' • m) - u₀ (t • s • m') = t • (u₀ (s' • m) - u₀ (s • m')) := by
        simp only [smul_sub, map_zsmul]
      exact sub_eq_zero.1 (this.trans ht)
    obtain ⟨k, hk'⟩ := hk _ _ e3
    have e4 := congrArg lM hk'
    simp only [pow_comm hφ, map_zsmul] at e4
    rw [← hm, ← hm'] at e4
    simp only [map_zsmul, smul_smul] at e4
    refine ⟨k, (hMl _ (S.mul_mem (S.mul_mem htS hs'S) hsS)).1 ?_⟩
    change (t * s' * s) • (φ ^ k) x = (t * s' * s) • (φ ^ k) x'
    rw [mul_comm s s'] at e4
    rw [mul_assoc]
    exact e4

end Alg

/-- **The Γ-fold action is natural in Γ-maps of special Γ-spaces.** -/
theorem actH_natural {A B : GammaSpace.{0}} (hA : A.IsSpecial) (hB : B.IsSpecial) (φ : A ⟶ B)
    (v : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌) (q : ℕ) :
    actH A hA v q ≫ SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) Zc q =
      SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) Zc q ≫
        actH B hB ((PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v) q := by
  have iA := isIso_homologyMap_of_weak (A.segalMap 2) (hA 2) q
  have iB := isIso_homologyMap_of_weak (B.segalMap 2) (hB 2) q
  have hseg := GammaSpace.segalMap_naturality φ.hom 2
  have hfold : foldB A ≫ PtSSet.toSSet.map (φ.hom.app (FinPt.of 1)) =
      PtSSet.toSSet.map (φ.hom.app (FinPt.of 2)) ≫ foldB B := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg PtSSet.toSSet.map (φ.hom.naturality (FinPt.fold 2))
  have hincl : inclV _ v ≫ StableAdams.GammaSpaceHomotopyTheory.powMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) 2 =
      PtSSet.toSSet.map (φ.hom.app (FinPt.of 1)) ≫
        inclV _ ((PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v) := by
    ext k x
    funext i
    fin_cases i
    · exact NatTrans.naturality_apply (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1)))
        (SimplexCategory.const k.unop ⦋0⦌ 0).op v
    · rfl
  have hinv : inv (SSet.homologyMap (A.segalMap 2) Zc q) ≫
      SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 2))) Zc q =
      SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.powMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) 2) Zc q ≫
        inv (SSet.homologyMap (B.segalMap 2) Zc q) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← SSet.homologyMap_comp, hseg, SSet.homologyMap_comp,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  simp only [actH, Category.assoc]
  rw [← SSet.homologyMap_comp, hfold, SSet.homologyMap_comp, reassoc_of% hinv, ← SSet.homologyMap_comp_assoc, hincl,
    SSet.homologyMap_comp_assoc]

end StableAdams.AlgebraicPermutativeCategories.RankLocal
