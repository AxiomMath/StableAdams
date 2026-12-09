/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.LocalSystem.TraceEpi
public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberCohomology
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of a sheaf to an open of the base

For an open `O ⊆ Y` with inclusion `openIncl O : O ⟶ Y`, the pullback of an abelian sheaf `G` on `Y` along
the inclusion is the restriction `traceTgt G O`, via Mathlib's `IsOpenEmbedding.sheafPullbackIso`
(`restrIso`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.SheafComparison.CoResolution

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {Y : TopCat.{0}} (O : Opens Y)

/-- The inclusion of an open. -/
def openIncl : TopCat.of O ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- **The pullback to an open is the restriction** (Mathlib `IsOpenEmbedding.sheafPullbackIso`). -/
def restrIso (G : OSh Y) : (oPull (openIncl O)).obj G ≅ traceTgt G O :=
  (Topology.IsOpenEmbedding.sheafPullbackIso (f := openIncl O) AddCommGrpCat.{0} O.isOpenEmbedding).app G

variable {X : TopCat.{0}} (σ : X ⟶ Y) (F : OSh X)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
