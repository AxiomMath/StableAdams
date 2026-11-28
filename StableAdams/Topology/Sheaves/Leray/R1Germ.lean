module

public import StableAdams.Topology.Sheaves.Leray.R1ClassMap
public import StableAdams.Tactic.Extensions
public import StableAdams.Topology.Sheaves.Leray.R1Singular
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.ProperBaseChange

@[expose] public section

/-!
# The class map to `R¹` commutes with restriction

For a complex `P^•` of abelian sheaves on `Y` and a map `η : F ⟶ P⁰` with `η ≫ d = 0`, the class map
`classToR : H¹(P^•(W)) ⟶ R¹(W)` to the sections of `rOne P η wη` commutes with restriction along `V ⟶ W`
(`classToR_natural`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.AlgebraicPermutativeCategories.SheafComparison.TwoRow StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

section generic

universe u

variable {Y : TopCat.{u}} (P : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℕ)
  {F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}} (η : F ⟶ P.X 0) (wη : η ≫ P.d 0 1 = 0)

/-- **`classToR` commutes with restriction.** -/
theorem classToR_natural {V W : Opens Y} (h : V ⟶ W) (c : secH P W 1) :
    classToR P η wη V (secHRes P h 0 c) = (rOne P η wη).obj.map h.op (classToR P η wη W c) := by
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    change (cokernel.π (bToZ P η wη)).hom.app (op V) (liftK P V (secCocycRes P h 1 z)) =
      (rOne P η wη).obj.map h.op ((cokernel.π (bToZ P η wη)).hom.app (op W) (liftK P W z))
    rw [← liftK_unique P V (secCocycRes P h 1 z) ((kernel (P.d 1 2)).obj.map h.op (liftK P W z)) (by
      change ((kernel (P.d 1 2)).obj.map h.op ≫ (kernel.ι (P.d 1 2)).hom.app (op V)) (liftK P W z) = _
      rw [NatTrans.naturality, ConcreteCategory.comp_apply, liftK_spec]
      rfl)]
    change ((kernel (P.d 1 2)).obj.map h.op ≫ (cokernel.π (bToZ P η wη)).hom.app (op V)) (liftK P W z) = _
    rw [NatTrans.naturality]
    rfl

end generic

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (k : Type) [Field k] (hX : OpensParaNormal X)

variable (hbij : ∀ v : Y, Function.Bijective (fibreStalkMap f k 1 v))

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
