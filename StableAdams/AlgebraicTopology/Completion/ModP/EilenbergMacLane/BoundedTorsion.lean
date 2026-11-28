module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import StableAdams.AlgebraicTopology.Completion.StableRange.Basic
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.AffineResolution
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.TotFibration
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Additivity of Dold–Kan and the image of multiplication by `p`

* `normalizedMooreComplex_additive`: the normalized Moore complex functor is additive; it is the
  functor of the Dold–Kan equivalence (`doldKan_functor_additive`);
* `pImage p G`: the image of multiplication by `p` on a simplicial module `G`, with levels the
  submodules `pSub p G n` of multiples of `p`;
* `subsingleton_π₀_U_of_zero`: if `G_0 = 0` then `π₀(U G)` is a subsingleton;
* `kanComplex_tot_U`: the totalization of the `𝔽_p`-resolution of `U G` is a Kan complex.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution SSet
 SSet.modelCategoryQuillen

/-! ### Additivity of Dold–Kan -/

instance normalizedMooreComplex_additive {S : Type u} [CommRing S] :
    (normalizedMooreComplex (ModuleCat.{u} S)).Additive where
  map_add {X Y f g} := by
    ext n : 1
    rw [← cancel_mono ((inclusionOfMooreComplexMap Y).f n)]
    simp only [HomologicalComplex.add_f_apply, Preadditive.add_comp]
    simp
    erw [Subobject.factorThru_arrow, Subobject.factorThru_arrow, Subobject.factorThru_arrow]
    rfl

instance doldKan_functor_additive {S : Type u} [CommRing S] :
    (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} S)).functor.Additive :=
  normalizedMooreComplex_additive

/-! ### Multiplication by `p` -/

section PMap

variable (p : ℕ) {S : Type u} [CommRing S]
  (G : SimplicialObject (ModuleCat.{u} S))

/-- The submodules `p G_n`. -/
def pSub (n : SimplexCategoryᵒᵖ) : Submodule S (G.obj n) :=
  LinearMap.range ((p : S) • LinearMap.id)

lemma mem_pSub {n : SimplexCategoryᵒᵖ} (y : G.obj n) : y ∈ pSub p G n ↔ ∃ x, p • x = y := by
  simp only [pSub, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply,
    Nat.cast_smul_eq_nsmul]

lemma pSub_stable {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (y : G.obj m) (hy : y ∈ pSub p G m) :
    (G.map θ).hom y ∈ pSub p G n := by
  obtain ⟨x, rfl⟩ := (mem_pSub p G y).1 hy
  exact (mem_pSub p G _).2 ⟨(G.map θ).hom x, (map_nsmul _ _ _).symm⟩

/-- The image of multiplication by `p`. -/
abbrev pImage : SimplicialObject (ModuleCat.{u} S) := subObj G (pSub p G) (pSub_stable p G)

end PMap

/-! ### The completion of `U G` -/

section Bounded

variable (p : ℕ) [hp : Fact p.Prime] {S : Type u} [CommRing S]

lemma subsingleton_π₀_U_of_zero (G : SimplicialObject (ModuleCat.{u} S))
    (h0 : ∀ x : G _⦋0⦌, x = 0) : Subsingleton (SimplicialModel.U G).π₀ := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  have hx : x = y := (h0 x).trans (h0 y).symm
  rw [hx]

omit hp in
lemma kanComplex_tot_U (G : SimplicialObject (ModuleCat.{u} S)) :
    KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) (SimplicialModel.U G))) :=
  PtLin.kanComplex_tot (resPt (R := Fp.{u} p) (SimplicialModel.U G) (zeroV G))

end Bounded

end StableAdams.ArithmeticFractureSquare.ModP
