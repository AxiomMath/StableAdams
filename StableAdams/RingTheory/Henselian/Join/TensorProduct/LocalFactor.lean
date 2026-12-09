module

public import StableAdams.RingTheory.Etale.ComponentRing.QuasiAcyclicLocalFactor
import StableAdams.RingTheory.Henselian.Join.TensorProduct.ArbitraryBase
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `supplied_local_joins`

Hübner–Schmidt 6.4 for henselian local ind-étale factors over an
arbitrary base (`StableAdams.EtaleHomotopyType.HS64Local`), proved by `StableAdams.HenselianJoin.hs64LocalStmt_holds`
(whose statement is the definition body of `HS64Local`, verbatim with qualified names).
-/

universe u

theorem supplied_local_joins : StableAdams.EtaleHomotopyType.HS64Local.{u} :=
  StableAdams.HenselianJoin.hs64LocalStmt_holds
