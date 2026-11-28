module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.Cofiber
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.AnodynePullbackClosure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pointed simplicial cofiber of a singular inclusion

The retractive simplicial sets over `Δ[0]` of `StableAdams.ArithmeticFractureSquare.RetBar` are bound to the retained pointed model
`PointedSSet = Under Δ[0]` by `ptOf R = Under.mk R.s` and `ptMap f = Under.homMk f.f f.hs`. For `T`, `A ⊆ T`,
`p ∈ A`:

* `sA = Sing A`, `sT = Sing T`, `sQ = Sing (T/A)` (pointed at `p`, `p`, the collapsed point), the actual singular
  inclusion `iP : sA ⟶ sT`, the actual quotient map `quotP : sT ⟶ sQ` (`Sing` of `T ⟶ T/A`);
* `cofP = Sing T ⊔_{Sing A} Δ[0]` with `leftP`, `baseP`;
* **`isPushout_cofP`**: the square `iP, sA ⟶ ∗, leftP, baseP` is an actual pushout in `PointedSSet`, with
  `∗ = Under.mk (𝟙 Δ[0])` the zero object (**`isZero_zP`**);
* **`cofSingP`**: the pointed comparison `cofP ⟶ sQ` (the adjoint of `nativeStrictCounit`), with
  **`leftP_cofSingP : leftP ≫ cofSingP = quotP`** and **`cofSingP_weak`** under `IsClosedHEP A`.
-/

open CategoryTheory Limits Simplicial Topology Set
open StableAdams.ArithmeticFractureSquare.RetBar StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

/-- A retractive simplicial set over `Δ[0]` as a pointed simplicial set. -/
abbrev ptOf (R : Ret (Δ[0] : SSet.{0})) : PointedSSet.{0} := Under.mk R.s

/-- A map of retractive simplicial sets over `Δ[0]` as a pointed map. -/
def ptMap {R R' : Ret (Δ[0] : SSet.{0})} (f : R ⟶ R') : ptOf R ⟶ ptOf R' := Under.homMk f.f f.hs

@[simp] theorem ptMap_right {R R' : Ret (Δ[0] : SSet.{0})} (f : R ⟶ R') : (ptMap f).right = f.f := rfl

/-- The zero pointed simplicial set `Δ[0]`. -/
abbrev zP : PointedSSet.{0} := Under.mk (𝟙 (Δ[0] : SSet.{0}))

theorem isZero_zP : IsZero zP := by
  refine ⟨fun Y => ⟨⟨Under.mkIdInitial.to Y⟩, fun f => Under.mkIdInitial.hom_ext _ _⟩,
    fun Y => ⟨⟨Under.homMk (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩,
      fun f => ?_⟩⟩
  apply Under.UnderMorphism.ext
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable (T : TopCat.{0}) (A : Set T) (p : T) (hp : p ∈ A)

/-- `Sing A`, pointed at `p`. -/
abbrev sA : PointedSSet.{0} := ptOf (pointSing (TopCat.of A) ⟨p, hp⟩)

/-- `Sing T`, pointed at `p`. -/
abbrev sT : PointedSSet.{0} := ptOf (pointSing T p)

/-- `Sing (T/A)`, pointed at the collapsed point. -/
abbrev sQ : PointedSSet.{0} := ptOf (pointSing (quot T A) (quotPt T A))

/-- The pointed simplicial cofiber `Sing T ⊔_{Sing A} Δ[0]`. -/
abbrev cofP : PointedSSet.{0} := ptOf (strictPushout (singularInclusion T A p hp))

/-- The actual singular inclusion. -/
def iP : sA T A p hp ⟶ sT T p := ptMap (singularInclusion T A p hp)

/-- The first map into the cofiber. -/
def leftP : sT T p ⟶ cofP T A p hp := ptMap (strictLeft (singularInclusion T A p hp))

/-- The base of the cofiber. -/
def baseP : zP ⟶ cofP T A p hp := Under.homMk (strictBase (singularInclusion T A p hp)).f
  ((Category.id_comp _).trans (strictBase (singularInclusion T A p hp)).hs)

/-- The map to the zero object. -/
def toZ : sA T A p hp ⟶ zP := Under.homMk (SSet.stdSimplex.isTerminalObj₀.from _)
  (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem toZ_right : (toZ T A p hp).right = (pointSing (TopCat.of A) ⟨p, hp⟩).p :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem cofP_condition : iP T A p hp ≫ leftP T A p hp = toZ T A p hp ≫ baseP T A p hp := by
  apply Under.UnderMorphism.ext
  change (singularInclusion T A p hp).f ≫ pushout.inl _ _ = (toZ T A p hp).right ≫ pushout.inr _ _
  rw [toZ_right]
  exact pushout.condition

/-- **The actual pointed cofiber square is a pushout in `PointedSSet`.** -/
theorem isPushout_cofP : IsPushout (iP T A p hp) (toZ T A p hp) (leftP T A p hp) (baseP T A p hp) := by
  refine ⟨⟨cofP_condition T A p hp⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => Under.homMk
    (pushout.desc (f := (singularInclusion T A p hp).f) (g := (pointSing (TopCat.of A) ⟨p, hp⟩).p)
      s.inl.right s.inr.right ?_) ?_) ?_ ?_ ?_⟩⟩
  · have h := congrArg CommaMorphism.right s.condition
    simp only [Under.comp_right] at h
    rw [← toZ_right]
    exact h
  · change pushout.inr _ _ ≫ pushout.desc _ _ _ = s.pt.hom
    rw [pushout.inr_desc]
    have h := Under.w s.inr
    simpa using h
  · intro s
    apply Under.UnderMorphism.ext
    exact pushout.inl_desc _ _ _
  · intro s
    apply Under.UnderMorphism.ext
    exact pushout.inr_desc _ _ _
  · intro s m h1 h2
    apply Under.UnderMorphism.ext
    apply pushout.hom_ext
    · exact (congrArg CommaMorphism.right h1).trans (pushout.inl_desc _ _ _).symm
    · exact (congrArg CommaMorphism.right h2).trans (pushout.inr_desc _ _ _).symm

/-- **The pointed comparison** `cofP ⟶ Sing(T/A)`. -/
def cofSingP : cofP T A p hp ⟶ sQ T A := Under.homMk (cofSing T A p hp) (cofSing_section T A p hp)

theorem cofSingP_weak (hA : IsClosedHEP.{0} A) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (cofSingP T A p hp).right :=
  cofSing_weak T A p hp hA

end StableAdams.ConnectiveComplexKTheory.CWTransport
