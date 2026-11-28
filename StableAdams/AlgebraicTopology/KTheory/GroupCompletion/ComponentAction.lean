module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.LineStabilization
public import StableAdams.AlgebraicTopology.KTheory.Telescope.SingularColimit
import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.FrameActionToBar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The direct sum on `M` and its distinguished points

On `M = Σ n, G∞(n)`:

* `sumMSig`: the geometric direct sum `M × M → M` (`sumGinf` on the summands, adding the ranks);
* `lineM`, `zeroM`: the trivial line and the zero point of `M`;
* `sigma_reGfun`: reindexing along an equality of ranks gives the same point of `M`;
* `ginf_prod_I_ucg`: `G∞(n) × I` is compactly generated.
-/

open CategoryTheory Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **The geometric direct sum** on `M`. -/
def sumMSig (v p : MSig) : MSig := ⟨v.1 + p.1, sumGinf v.2 p.2⟩

/-- The trivial line, as a point of `M`. -/
abbrev lineM : MSig := ⟨1, lineG⟩
/-- The zero point of `M`. -/
abbrev zeroM : MSig := ⟨0, zeroG⟩

theorem sigma_reGfun {a b : ℕ} (h : a = b) (P : Ginf a) : (⟨a, P⟩ : MSig) = ⟨b, reGfun h P⟩ := by
  subst h; rfl

instance ginf_prod_I_ucg (n : ℕ) : UCompactlyGeneratedSpace.{0} (Ginf n × unitInterval) :=
  uCompactlyGenerated_Un_prod _ _

end StableAdams.ConnectiveComplexKTheory.KGeom
