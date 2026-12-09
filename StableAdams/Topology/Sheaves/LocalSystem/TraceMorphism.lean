/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.LocalSystem.TraceSections
public import StableAdams.Topology.Sheaves.ConstantSheaf.ContinuousMapInt

@[expose] public section

/-!
# Opens of an open subspace as opens of the ambient space

For an open `O ⊆ Y` and an open `V` of `O`, `upOpen O V` is the image of `V` in `Y`, an open of `Y`; it
contains the points of `V` (`mem_upOpen`).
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

/-- The open of `Y` underlying an open of `O`. -/
abbrev upOpen (V : Opens (TopCat.of O)) : Opens Y := O.isOpenEmbedding.isOpenMap.functor.obj V

lemma mem_upOpen (V : Opens (TopCat.of O)) {w : O} (h : w ∈ V) : w.1 ∈ upOpen O V := ⟨w, h, rfl⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
