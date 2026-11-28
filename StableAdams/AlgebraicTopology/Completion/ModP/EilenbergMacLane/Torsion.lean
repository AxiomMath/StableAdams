module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.UnitLadder
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `p`-torsion simplicial modules and surjections of simplicial modules

* `restrictFp G hG`: a simplicial `S`-module `G` with `p • x = 0` everywhere, viewed as a simplicial
  `𝔽_p`-module with the same underlying simplicial set;
* **`isWeakEquivalence_unit_of_torsion`**: for such `G`, the completion unit
  `U G ⟶ Tot (C^•_{A_{𝔽_p}} (U G))` is a weak equivalence (`U G` is `𝔽_p`-complete);
* `surjAct g`: for a map `g : G ⟶ H` of simplicial modules, `U g` is principal with fibre
  `U (ker g)`: `(ω, x) ↦ x + ω`, `(x, x') ↦ x - x'`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine SSet
  SSet.modelCategoryQuillen

/-! ### Restriction to `𝔽_p` -/

section Restrict

variable (p : ℕ) [hp : Fact p.Prime] {S : Type u} [CommRing S]
  (G : SimplicialObject (ModuleCat.{u} S)) (hG : ∀ n (x : G.obj n), p • x = 0)

instance : NeZero p := ⟨hp.out.ne_zero⟩

/-- The `ZMod p`-module structure of a `p`-torsion module. -/
abbrev zmodInst (n : SimplexCategoryᵒᵖ) : Module (ZMod p) (G.obj n) :=
  AddCommGroup.zmodModule (hG n)

/-- The `𝔽_p`-module structure of a `p`-torsion module. -/
abbrev fpInst (n : SimplexCategoryᵒᵖ) : Module (Fp.{u} p) (G.obj n) :=
  letI := zmodInst p G hG n
  Module.compHom (G.obj n) (ULift.ringEquiv.toRingHom : Fp.{u} p →+* ZMod p)

/-- **A `p`-torsion simplicial module as a simplicial `𝔽_p`-module.** -/
def restrictFp : SimplicialObject (ModuleCat.{u} (Fp.{u} p)) where
  obj n := @ModuleCat.of (Fp.{u} p) _ (G.obj n) _ (fpInst p G hG n)
  map {m n} θ :=
    letI := fpInst p G hG m
    letI := fpInst p G hG n
    letI := zmodInst p G hG m
    letI := zmodInst p G hG n
    ModuleCat.ofHom
      { toFun := (G.map θ).hom
        map_add' := map_add _
        map_smul' := fun c x => ZMod.map_smul (G.map θ).hom.toAddMonoidHom c.down x }
  map_id n := by
    ext x
    change (G.map (𝟙 n)).hom x = x
    rw [G.map_id]
    rfl
  map_comp θ θ' := by
    ext x
    change (G.map (θ ≫ θ')).hom x = (G.map θ').hom ((G.map θ).hom x)
    rw [G.map_comp]
    rfl

include hG in
/-- **`p`-torsion simplicial modules are `𝔽_p`-complete.** -/
theorem isWeakEquivalence_unit_of_torsion :
    SSetW.IsWeakEquivalence (unitAff (Fp.{u} p) (SimplicialModel.U G)) :=
  module_unit_isWeakEquivalence (restrictFp p G hG)

end Restrict

/-! ### Surjections of simplicial modules are principal -/

section Surj

variable {S : Type u} [CommRing S] {G H : SimplicialObject (ModuleCat.{u} S)} (g : G ⟶ H)

lemma ker_mem {n : SimplexCategoryᵒᵖ} (ω : (kerObj g).obj n) : (g.app n).hom ω.1 = 0 := ω.2

/-- The action `(ω, x) ↦ x + ω`. -/
def surjActMap : SimplicialModel.U (kerObj g) ⊗ SimplicialModel.U G ⟶ SimplicialModel.U G where
  app n := TypeCat.ofHom fun z => (z.2 : G.obj n) + (z.1 : (kerObj g).obj n).1
  naturality n n' θ := by
    ext z
    change (G.map θ).hom (z.2 : G.obj n) + (G.map θ).hom (z.1 : (kerObj g).obj n).1 =
      (G.map θ).hom ((z.2 : G.obj n) + (z.1 : (kerObj g).obj n).1)
    rw [map_add]

lemma fp_eq {n : SimplexCategoryᵒᵖ} (z : (FP (Umap g) (Umap g)).obj n) :
    (g.app n).hom z.1.1 = (g.app n).hom z.1.2 := z.2

/-- The difference `(x, x') ↦ x - x'`. -/
def surjDif : FP (Umap g) (Umap g) ⟶ SimplicialModel.U (kerObj g) where
  app n := TypeCat.ofHom fun z => ⟨(z.1.1 : G.obj n) - (z.1.2 : G.obj n), by
    rw [LinearMap.mem_ker, map_sub, fp_eq g z, sub_self]⟩
  naturality n n' θ := by
    ext z
    apply Subtype.ext
    change (G.map θ).hom (z.1.1 : G.obj n) - (G.map θ).hom (z.1.2 : G.obj n) =
      (G.map θ).hom ((z.1.1 : G.obj n) - (z.1.2 : G.obj n))
    rw [map_sub]

/-- **`U g` is principal with fibre `U (ker g)`.** -/
def surjAct : PrincipalAct (Umap g) (zeroV G) (SimplicialModel.U (kerObj g)) (zeroV (kerObj g)) where
  act := surjActMap g
  act_q := by
    ext n z
    change (g.app n).hom ((z.2 : G.obj n) + (z.1 : (kerObj g).obj n).1) = (g.app n).hom z.2
    rw [map_add, ker_mem g z.1, add_zero]
  dif := surjDif g
  dif_act := by
    ext n z
    apply Subtype.ext
    change ((z.2 : G.obj n) + (z.1 : (kerObj g).obj n).1) - (z.2 : G.obj n) =
      (z.1 : (kerObj g).obj n).1
    rw [add_sub_cancel_left]
  act_dif := by
    ext n z
    change (z.1.2 : G.obj n) + ((z.1.1 : G.obj n) - (z.1.2 : G.obj n)) = (z.1.1 : G.obj n)
    rw [add_sub_cancel]
  dif_pt := by
    apply Subtype.ext
    change (0 : G _⦋0⦌) - 0 = 0
    rw [sub_self]

end Surj

end StableAdams.ArithmeticFractureSquare.ModP
