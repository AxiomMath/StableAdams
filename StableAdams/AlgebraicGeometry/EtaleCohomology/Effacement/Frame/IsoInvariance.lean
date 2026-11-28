/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.StratifiedLocalSystem
public import StableAdams.Topology.Sheaves.ExtensionByZero.Germ
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `FrameLocSys` and `ConsLoc` are invariant under isomorphisms

* `frameLocSys_of_iso`: germ bijectivity passes along an isomorphism (`germ_bijective_of_iso`), and
  finiteness and `p`-torsion of stalks pass along the stalk isomorphisms;
* `npPushIso`: `npPush δ T` preserves isomorphisms;
* **`consLoc_of_iso`**: `ConsLoc p m F` and `F ≅ F'` give `ConsLoc p m F'`, by induction on `m`.
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.EtaleHomotopyType.FiniteAnalytic MvPolynomial StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **`FrameLocSys` is invariant under isomorphisms of sheaves.** -/
theorem frameLocSys_of_iso {m : ℕ} {p : ℕ} {δ : MvPolynomial (Fin m) ℂ} {F F' : OSh (TopCat.of (Fin m → ℂ))}
    (e : F ≅ F') (h : FrameLocSys p δ F) : FrameLocSys p δ F' := by
  obtain ⟨Bs, hBs, hbasis, hbij, hfin, htor⟩ := h
  refine ⟨Bs, hBs, hbasis, fun U hU y hy => germ_bijective_of_iso U e.symm y hy (hbij U hU y hy), ?_, ?_⟩
  · intro y hy
    have := hfin y hy
    exact Finite.of_equiv _ ((stalkG y).mapIso e).addCommGroupIsoToAddEquiv.toEquiv
  · intro y hy t
    let φ := ((stalkG y).mapIso e).addCommGroupIsoToAddEquiv
    apply φ.symm.injective
    rw [map_nsmul, map_zero]
    exact htor y hy _

set_option synthInstance.maxHeartbeats 400000 in
/-- `npPush` preserves isomorphisms. -/
def npPushIso {m' : ℕ} (δ : MvPolynomial (Fin (m' + 1)) ℂ)
    (T : MvPolynomial (Fin (m' + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ)
    {F F' : OSh (TopCat.of (Fin (m' + 1) → ℂ))} (e : F ≅ F') : npPush δ T F ≅ npPush δ T F' := by
  unfold npPush
  exact (oPull _).mapIso ((oPush _).mapIso ((oPull _).mapIso ((oPull _).mapIso ((oPull _).mapIso e))))

/-- **`ConsLoc` is invariant under isomorphisms of sheaves.** -/
theorem consLoc_of_iso (p : ℕ) :
    ∀ (m : ℕ) {F F' : OSh (TopCat.of (Fin m → ℂ))}, (F ≅ F') → ConsLoc p m F → ConsLoc p m F'
  | 0, _, _, e, ⟨δ, hδ, hF⟩ => ⟨δ, hδ, frameLocSys_of_iso e hF⟩
  | m' + 1, _, _, e, ⟨δ, hδ, hF, T, hT, hC⟩ =>
    ⟨δ, hδ, frameLocSys_of_iso e hF, T, hT, consLoc_of_iso p m' (npPushIso δ T e) hC⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
