/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.LocalSystem.TraceMorphism
public import Mathlib.Topology.Sheaves.LocallySurjective

@[expose] public section

/-!
# The restriction of a sheaf to an open subspace

For a sheaf `F` of abelian groups on `Y` and an open `O ⊆ Y`, `traceTgt F O` is the restriction `F|_O`, a
sheaf of abelian groups on `O`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {Y : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} Y) (O : Opens Y) (Bs : Set (Opens Y))
  (hBs : ∀ U ∈ Bs, U ≤ O ∧ (U : Set Y).Nonempty)
  (hbasis : ∀ y ∈ O, ∀ W : Opens Y, y ∈ W → ∃ U ∈ Bs, y ∈ U ∧ U ≤ W)
  (S : Opens Y → Type) [∀ U, AddCommGroup (S U)] (φ : ∀ U, S U → F.1.obj (op U))
  (res : ∀ {U U' : Opens Y}, U' ≤ U → S U → S U')
  (hnat : ∀ (U U' : Opens Y) (h : U' ≤ U) (s : S U), φ U' (res h s) = F.1.map (homOfLE h).op (φ U s))
  (hbij : ∀ U ∈ Bs, ∀ (y : Y) (hy : y ∈ U), Function.Bijective (fun s => F.presheaf.germ U y hy (φ U s)))
  (hadd : ∀ U (a b : S U), φ U (a + b) = φ U a + φ U b)
  (hfin : ∀ v, Finite ((locSysF F O Bs hBs hbasis S φ res hnat hbij).F v)) (d : ℕ)

/-- The target sheaf `F|_O`. -/
def traceTgt : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of O) :=
  ⟨_, TopCat.Presheaf.isSheaf_of_isOpenEmbedding O.isOpenEmbedding F.2⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
