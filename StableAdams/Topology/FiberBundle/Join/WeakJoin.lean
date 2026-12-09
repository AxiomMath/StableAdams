module

public import StableAdams.Topology.FiberBundle.Join.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The weak join `E^J G`, its action, `B^J G` and the bar levels

* `EJ G = Join univ G`: the quotient of `∐_{F ⊂ ℕ finite nonempty} G^F × Δ^F` by the same
  deletion relation.
* the right action `e · h = (t_i, h⁻¹ g_i)` as a `Gᵐᵒᵖ`-action (`op_smul_mk`), continuous for a
  locally compact topological group (`continuous_rightAct`);
* `BJ G`: the ordinary orbit quotient;
* `barLevel E H X n = k(E × Hⁿ × X)`, the `n`-th level of the bar construction.

No freeness, contractibility or bar-comparison assertion is made here.
-/

open Set Topology unitInterval StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.TopJoin

variable {G : Type u}

/-! ### The weak join `E^J G` -/

variable (G) in
/-- `E^J G = ⋃_N J_N(G)`, as the join over all finite nonempty `F ⊂ ℕ`. -/
abbrev EJ : Type u := Join (univ : Set ℕ) G

variable [TopologicalSpace G]

/-! ### The right action `e · h = (t_i, h⁻¹ g_i)` -/

section Action

variable [Group G] {S : Set ℕ}

/-- Relabelling `g_i ↦ h⁻¹ g_i`. -/
def smulRep (h : G) (p : Rep S G) : Rep S G := ⟨p.1, (fun i => h⁻¹ * p.2.1 i, p.2.2)⟩

theorem del_smulRep (h : G) {p q : Rep S G} (hpq : Del p q) : Del (smulRep h p) (smulRep h q) := by
  obtain ⟨hsub, hz, hv⟩ := hpq
  exact ⟨hsub, hz, fun i hi => ⟨(hv i hi).1, congrArg (h⁻¹ * ·) (hv i hi).2⟩⟩

instance : SMul Gᵐᵒᵖ (Join S G) :=
  ⟨fun h => Quot.map (smulRep h.unop) fun _ _ => del_smulRep h.unop⟩

/-- The record's formula `e · h = (t_i, h⁻¹ g_i)`. -/
theorem op_smul_mk (h : G) (p : Rep S G) : op h • mk p = mk (smulRep h p) := rfl

instance : MulAction Gᵐᵒᵖ (Join S G) where
  one_smul z := by
    obtain ⟨p, rfl⟩ := mk_surjective z
    exact mk_eq_mk_iff.2 ⟨rfl, fun i _ _ _ => by simp [smulRep]⟩
  mul_smul x y z := by
    obtain ⟨p, rfl⟩ := mk_surjective z
    exact mk_eq_mk_iff.2 ⟨rfl, fun i _ _ _ => by simp [smulRep, mul_assoc]⟩

/-- The right action `e · h`. -/
def rightAct (z : Join S G) (h : G) : Join S G := op h • z

theorem rightAct_mk (p : Rep S G) (h : G) : rightAct (mk p) h = mk (smulRep h p) := rfl

theorem rightAct_mul (z : Join S G) (h k : G) :
    rightAct z (h * k) = rightAct (rightAct z h) k := by
  unfold rightAct; rw [op_mul, mul_smul]

theorem wt_smulRep (h : G) (p : Rep S G) : wt (smulRep h p) = wt p := rfl

variable [IsTopologicalGroup G]

/-- Each `· h` is continuous. -/
theorem continuous_rightAct_const (h : G) : Continuous fun z : Join S G => rightAct z h := by
  refine continuous_iff_pieces.2 fun F => (continuous_mk_piece F).comp
    (f := fun x : Piece G F.1 => ((fun i => h⁻¹ * x.1 i), x.2)) ?_
  exact Continuous.prodMk (by fun_prop) (by fun_prop)

/-- **Joint continuity** of the action for a locally compact topological group. -/
theorem continuous_rightAct [LocallyCompactSpace G] :
    Continuous fun x : Join S G × G => rightAct x.1 x.2 := by
  refine continuous_of_prodMap_id isQuotientMap_mk _ (continuous_sigma_prod fun F => ?_)
  refine (continuous_mk_piece F).comp
    (f := fun x : Piece G F.1 × G => ((fun i => x.2⁻¹ * x.1.1 i), x.1.2)) ?_
  exact Continuous.prodMk (by fun_prop) (by fun_prop)

end Action

/-! ### The orbit quotient `B^J G` -/

variable (G) in
/-- `B^J G`: the ordinary orbit quotient of `E^J G`. -/
abbrev BJ [Group G] : Type u := Quotient (MulAction.orbitRel Gᵐᵒᵖ (EJ G))

/-- The projection `E^J G → B^J G`. -/
def projBJ [Group G] : EJ G → BJ G := Quotient.mk _

theorem isQuotientMap_projBJ [Group G] : IsQuotientMap (projBJ : EJ G → BJ G) :=
  isQuotientMap_quotient_mk'

theorem projBJ_rightAct [Group G] (z : EJ G) (h : G) : projBJ (rightAct z h) = projBJ z :=
  Quotient.sound ⟨op h, rfl⟩

end StableAdams.ArithmeticFractureSquare.TopJoin

/-! ### Bar levels -/

namespace StableAdams.ArithmeticFractureSquare.TopJoin

variable {E H X : Type u} [Group H] [TopologicalSpace H] [TopologicalSpace E] [TopologicalSpace X]
  [MulAction Hᵐᵒᵖ E] [MulAction H X]

variable (E H X) in
/-- The bar level `B(E, H, X)_n = E ×ₖ Hⁿ ×ₖ X`. -/
abbrev barLevel (n : ℕ) : Type u := kify.{u} (E × (Fin n → H) × X)

end StableAdams.ArithmeticFractureSquare.TopJoin

