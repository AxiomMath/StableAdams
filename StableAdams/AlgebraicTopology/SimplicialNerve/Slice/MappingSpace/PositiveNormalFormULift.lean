module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.ConeMapTriangle
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.ULiftWeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.PositiveNormalForm
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULiftRightHomKan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Suffix commas in mixed universes

Objects in `Type u`, hom simplicial sets in `SSet.{v}` (so `Cat_∞ = N_hc(QCatObj.{u})`, objects in
`Type (u + 1)` and homs in `SSet.{u}`, is a case). `H^±(u, v)`, `H^J(u, v)` live in `SSet.{v}` and
`Map^R_{Q_d}(u, v)` in `SSet.{max u v}`; the comparison inserts the universe lift
`UL = SSet.uliftFunctor.{u, v}`:

* `rsUL`: `R_{S₊} H ≅ UL (R_{S₊} H)` (the universe-`max u v` right-Hom object is the lift of the
  universe-`v` one);
* `psiMapW : UL H⁺(u, v) ⟶ Map^R_{Q_d}(u, v)`, `x ↦ (Sⁿ₊ →ψ Δ[n] →x H⁺)` under the normal form
  (through `psiV : H ⟶ R_{S₊} H`), sending the constant path at a strict equality to the strict
  triangle (`psiMapW_const`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes OrdJoin MappingSpace ULiftW

/-- **`R_{S₊} H` in `SSet.{max u v}` is the universe lift of `R_{S₊} H` in `SSet.{v}`.** -/
def rsUL (H : SSet.{v}) : RS.{v, u} H ≅ UL.{v, u}.obj (RS.{v, v} H) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun g => ULift.up (ULift.up g.down)
      invFun := fun g => ULift.up g.down.down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fun _ => rfl)

/-- `ψ^* : H → R_{S₊} H` in `SSet.{v}` (universe-generic flags). -/
noncomputable def psiV (H : SSet.{v}) : H ⟶ RS.{v, v} H :=
  Univ.PinchedKanU.psiStarU H ≫ (Univ.CoherentMapResU.RSIsoU H).inv

section Mixed

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}

variable (uA : (G K d A) _⦋0⦌) (vP : (G K d P) _⦋0⦌)

/-- **The map induced by `ψ_n : Sⁿ₊ → Δ[n]` in mixed universes**: `UL H⁺(u, v) → Map^R_{Q_d}(u, v)`,
`x ↦ (Sⁿ₊ →ψ Δ[n] →x H⁺(u, v))` under the positive normal form. -/
noncomputable def psiMapW : UL.{v, u}.obj (Hplus K d A P uA vP) ⟶ RM uA vP :=
  UL.{v, u}.map (psiV _) ≫ (rsUL.{v, u} _).inv ≫ (rmIso uA vP).inv

variable {uA vP}

/-- **`ψ` sends the constant path at a strict equality `v ∘ f = u` to the strict cone-map triangle.** -/
theorem psiMapW_const (f : (EnrichedCategory.Hom (V := SSet.{v}) A P) _⦋0⦌) (hf : (bMap K d A P vP).app _ f = uA) :
    (psiMapW uA vP).app _ (ULift.up (yonedaEquiv (ctPlus f hf))) = triσ f hf := by
  change Ψσ (n := 0) ((Univ.CoherentMapResU.spIsoL 0).hom ≫ Univ.PinchedU.psiL 0 ≫
    SSet.yonedaEquiv.symm (yonedaEquiv (ctPlus f hf))) = Ψσ (triH f hf)
  congr 1
  rw [Equiv.symm_apply_apply, triH, ← Category.assoc]
  congr 1
  exact ProductCone.toPt_ext _ _

variable (hKan : ∀ a b : O, KanComplex (EnrichedCategory.Hom (V := SSet.{v}) a b))
include hKan

end Mixed

end SufComma

end StableAdams.SectionedFibrationClassification
