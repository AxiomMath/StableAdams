module

public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.TruncatedHomotopy
public import StableAdams.AlgebraicTopology.Postnikov.Coskeleton.LocalObject
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coskeleta of truncated simplicial sets are coskeletal

For an `n`-truncated simplicial set `V`, the coskeleton `(coskT n).obj V` is `n`-coskeletal
(`isCoskeletal_coskT`), by the local-object criterion `isCoskeletal_iff_local`.
-/

noncomputable section

universe u w₁ w₂

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

namespace StableAdams.EtaleHomotopyType

namespace PointedTower

open CoskTest

instance isCoskeletal_coskT (n : ℕ) (V : SSet.Truncated.{u} n) :
    SimplicialObject.IsCoskeletal ((coskT n).obj V) n :=
  (isCoskeletal_iff_local _).2 (isLocalN_cosk V)

variable {m n : ℕ}

end PointedTower

open PointedTower

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} [IsLocallyNoetherian X]

end StableAdams.EtaleHomotopyType
