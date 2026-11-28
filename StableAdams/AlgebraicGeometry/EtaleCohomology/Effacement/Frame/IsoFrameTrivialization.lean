/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.LocalSystem.IsoFrames
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The covering of group-isomorphism frames

The covering `q : Tot(isoFrames G) → O` of group isomorphisms `G ≃+ F_v` is a covering map
(`LocSys.isCoveringMap_proj`); if the stalks are finite it has finite fibres (**`finite_isoFrames_F`**), and if every
stalk is isomorphic to `G` it is surjective (**`isoFrames_proj_surjective`**).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
 StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section generic

variable {Y : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} Y) (O : Opens Y) (Bs : Set (Opens Y))
  (hBs : ∀ U ∈ Bs, U ≤ O ∧ (U : Set Y).Nonempty)
  (hbasis : ∀ y ∈ O, ∀ W : Opens Y, y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W)
  (S : Opens Y → Type) [∀ U, AddCommGroup (S U)] (φ : ∀ U, S U → F.1.obj (op U))
  (res : ∀ {U U' : Opens Y}, U' ≤ U → S U → S U')
  (hnat : ∀ (U U' : Opens Y) (h : U' ≤ U) (s : S U), φ U' (res h s) = F.1.map (homOfLE h).op (φ U s))
  (hbij : ∀ U ∈ Bs, ∀ (y : Y) (hy : y ∈ U), Function.Bijective (fun s => F.presheaf.germ U y hy (φ U s)))
  (hadd : ∀ U (a b : S U), φ U (a + b) = φ U a + φ U b)
  (G : Type) [AddCommGroup G]

/-- **Isomorphism frames of finite stalks are finite.** -/
lemma finite_isoFrames_F [Finite G] (hfin : ∀ v : O, Finite (F.presheaf.stalk v.1)) (v : O) :
    Finite ((isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).F v) := by
  have := hfin v
  have h : Finite (G ≃+ F.presheaf.stalk v.1) :=
    Finite.of_injective (fun e : G ≃+ F.presheaf.stalk v.1 => (e : G → F.presheaf.stalk v.1))
      DFunLike.coe_injective
  exact h

/-- **The isomorphism-frame covering is surjective** when every stalk is isomorphic to `G`. -/
lemma isoFrames_proj_surjective (hG : ∀ v : O, Nonempty (G ≃+ F.presheaf.stalk v.1)) :
    Function.Surjective (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).proj :=
  (isoFrames F O Bs hBs hbasis S φ res hnat hbij hadd G).proj_surjective hG

end generic

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
