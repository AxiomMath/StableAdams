module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.ComponentAction
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeTransition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy commutativity of the direct sum on `M`

* `swapMC : M → M`, the coordinate swap `swapG` rankwise; **`swapMC_homotopy`**: a global homotopy `id ≃ swapMC`
  (rotation homotopies `rotHomotopy`, glued over ranks);
* `sumMSig_comm`: `q ⊕ p = swapMC (p ⊕ q)` on points (`reGfun_sumGinf`).
-/

open CategoryTheory MonoidalCategory Limits Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- The coordinate swap, rankwise on `M`. -/
noncomputable def swapMC : C(MSig, MSig) :=
  ⟨fun p => ⟨p.1, swapG p.1 p.2⟩, continuous_sigma fun n => continuous_sigmaMk.comp (swapGC n).continuous⟩

/-- **`id ≃ swapMC` globally on `M`.** -/
noncomputable def swapMC_homotopy : (ContinuousMap.id MSig).Homotopy swapMC :=
  glueSigmaHomotopy fun n =>
    (ContinuousMap.Homotopy.refl (⟨Sigma.mk n, continuous_sigmaMk⟩ : C(Ginf n, MSig))).comp (rotHomotopy n)

theorem sumMSig_comm (p q : MSig) : sumMSig q p = swapMC (sumMSig p q) := by
  obtain ⟨n, P⟩ := p
  obtain ⟨m, Q⟩ := q
  exact (sigma_reGfun (Nat.add_comm m n) (sumGinf Q P)).trans (congrArg (Sigma.mk (n + m)) (reGfun_sumGinf P Q))

end StableAdams.ConnectiveComplexKTheory.KGeom
