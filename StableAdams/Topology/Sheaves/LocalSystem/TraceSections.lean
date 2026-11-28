/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.LocalSystem
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The locally constant family of a sheaf with additive sheet maps

Let `F` be a sheaf of abelian groups on `Y` and `O ⊆ Y` an open with a basis `Bs`, with abelian groups of
sections `S U` mapping to `F(U)` such that the germ maps are bijective over the basis. Then `locSysF` is the
locally constant family `presheafLocSys` of these data on `O`. Its stalks and its sections are abelian
groups, and when the maps `S U → F(U)` are additive, so are the sheet maps (`rho_add`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section trace

variable {Y : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} Y) (O : Opens Y) (Bs : Set (Opens Y))
  (hBs : ∀ U ∈ Bs, U ≤ O ∧ (U : Set Y).Nonempty)
  (hbasis : ∀ y ∈ O, ∀ W : Opens Y, y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W)
  (S : Opens Y → Type) [∀ U, AddCommGroup (S U)] (φ : ∀ U, S U → F.1.obj (op U))
  (res : ∀ {U U' : Opens Y}, U' ≤ U → S U → S U')
  (hnat : ∀ (U U' : Opens Y) (h : U' ≤ U) (s : S U), φ U' (res h s) = F.1.map (homOfLE h).op (φ U s))
  (hbij : ∀ U ∈ Bs, ∀ (y : Y) (hy : y ∈ U), Function.Bijective (fun s => F.presheaf.germ U y hy (φ U s)))
  (hadd : ∀ U (a b : S U), φ U (a + b) = φ U a + φ U b)

/-- Shorthand for the locally constant family. -/
abbrev locSysF := presheafLocSys F.1 O Bs hBs hbasis S φ res hnat hbij

instance addCommGroup_locSysF_F (v : O) : AddCommGroup ((locSysF F O Bs hBs hbasis S φ res hnat hbij).F v) :=
  inferInstanceAs (AddCommGroup (F.presheaf.stalk v.1))

instance addCommGroup_locSysF_S (N : (locSysF F O Bs hBs hbasis S φ res hnat hbij).B) :
    AddCommGroup ((locSysF F O Bs hBs hbasis S φ res hnat hbij).S N) :=
  inferInstanceAs (AddCommGroup (S (preOpen O Bs N)))

include hadd in
/-- The sheet maps are additive. -/
lemma rho_add (N : (locSysF F O Bs hBs hbasis S φ res hnat hbij).B) (v : O)
    (hv : v ∈ N.1) (a b : (locSysF F O Bs hBs hbasis S φ res hnat hbij).S N) :
    (locSysF F O Bs hBs hbasis S φ res hnat hbij).ρ N v hv (a + b) =
      (locSysF F O Bs hBs hbasis S φ res hnat hbij).ρ N v hv a +
        (locSysF F O Bs hBs hbasis S φ res hnat hbij).ρ N v hv b := by
  exact (congrArg (F.presheaf.germ _ v.1 (mem_preOpen O Bs hv)) (hadd (preOpen O Bs N) a b)).trans (map_add _ _ _)

variable (d : ℕ) (U : Set O) (f : ((locSysF F O Bs hBs hbasis S φ res hnat hbij).frames d).proj ⁻¹' U → ℤ)
  (i : Fin d)

end trace

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
