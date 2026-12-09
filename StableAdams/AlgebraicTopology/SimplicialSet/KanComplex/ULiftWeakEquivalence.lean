module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.FiberwiseHomotopyEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.FiberwiseWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Universe lifts of Kan complexes; Whitehead's theorem for Kan complexes

For `SSet.uliftFunctor.{w, v} : SSet.{v} ⥤ SSet.{max v w}` (`UL`):

* `kan_UL`: if `X` is a Kan complex, so is `UL X` (horn fillers are transported through the
  bijection `(Δ[n] ⟶ UL X) ≃ (Δ[n] ⟶ X)`, natural in the simplex category).
* `kan_whitehead`: a weak equivalence between Kan complexes has a simplicial homotopy inverse
  (the case `B = Discrete PUnit` of `fiberwise_weak_left_fibrations_mapping_equivalence`).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification.ULiftW

universe v w

open SSet StableAdams.GammaSpaceHomotopyTheory

/-- The universe lift `SSet.{v} ⥤ SSet.{max v w}`. -/
abbrev UL : SSet.{v} ⥤ SSet.{max v w} := SSet.uliftFunctor.{w, v}

/-! ### Simplices across universes -/

section Yoneda

variable {X : SSet.{v}} {n : SimplexCategory}

/-- A simplex `Δ[n] ⟶ UL X` as a simplex of `X`. -/
noncomputable def dnS (g : stdSimplex.{max v w}.obj n ⟶ UL.{v, w}.obj X) : stdSimplex.{v}.obj n ⟶ X :=
  yonedaEquiv.symm (yonedaEquiv g).down

/-- A simplex `Δ[n] ⟶ X` as a simplex of `UL X`. -/
noncomputable def upS (g : stdSimplex.{v}.obj n ⟶ X) : stdSimplex.{max v w}.obj n ⟶ UL.{v, w}.obj X :=
  yonedaEquiv.symm (show (UL.{v, w}.obj X).obj (op n) from ULift.up (yonedaEquiv g))

lemma dnS_upS (g : stdSimplex.{v}.obj n ⟶ X) : dnS (upS.{v, w} g) = g := by
  unfold dnS upS
  rw [Equiv.apply_symm_apply]
  exact yonedaEquiv.symm_apply_apply g

lemma upS_dnS (g : stdSimplex.{max v w}.obj n ⟶ UL.{v, w}.obj X) : upS (dnS g) = g := by
  unfold dnS upS
  rw [Equiv.apply_symm_apply]
  exact yonedaEquiv.symm_apply_apply g

lemma dnS_map {m : SimplexCategory} (α : m ⟶ n) (g : stdSimplex.{max v w}.obj n ⟶ UL.{v, w}.obj X) :
    dnS (SSet.stdSimplex.map α ≫ g) = SSet.stdSimplex.map α ≫ dnS g := by
  unfold dnS
  rw [yonedaEquiv_symm_naturality_left, ← yonedaEquiv_naturality]
  rfl

lemma dnS_injective : Function.Injective (dnS (X := X) (n := n) : _ → _) := fun a b h => by
  rw [← upS_dnS a, h, upS_dnS]

end Yoneda

/-! ### Kan complexes -/

/-- **The universe lift of a Kan complex is a Kan complex.** -/
theorem kan_UL (X : SSet.{v}) [KanComplex X] : KanComplex (UL.{v, w}.obj X) := by
  rw [KanComplex.iff]
  intro n i f hf
  have hf' : horn.IsCompatible (i := i) (fun j hj => dnS (f j hj)) := by
    cases n
    case zero => trivial
    case succ n =>
      intro j k hj hk hjk
      exact (dnS_map _ _).symm.trans ((congrArg dnS (hf j k hj hk hjk)).trans (dnS_map _ _))
  obtain ⟨φ, hφ⟩ := hf'.exists_lift_of_kanComplex
  refine ⟨upS φ, fun j hj => dnS_injective ?_⟩
  change dnS (SSet.stdSimplex.map _ ≫ upS φ) = _
  rw [dnS_map, dnS_upS]
  exact hφ j hj

/-! ### Simplices of `X` as simplices of `UL X` -/

section Homotopy

variable {X Y : SSet.{v}}

/-- A simplex of `X` as a simplex of `UL X`. -/
abbrev upE {U : SimplexCategoryᵒᵖ} (x : X.obj U) : (UL.{v, w}.obj X).obj U := ULift.up x

end Homotopy

/-! ### Whitehead for Kan complexes -/

section Whitehead

/-- The terminal small category in `Type v`. -/
abbrev PtCat : Type v := Discrete PUnit.{v + 1}

instance subsingleton_nerve_obj (U : SimplexCategoryᵒᵖ) : Subsingleton ((nerve PtCat.{v}).obj U) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)⟩

lemma nerve_hom_ext {X : SSet.{v}} (a b : X ⟶ nerve PtCat.{v}) : a = b := by
  ext U x

/-- The point of `N(pt)`. -/
noncomputable def ptN {X : SSet.{v}} : X ⟶ nerve PtCat.{v} := SSet.const (ComposableArrows.mk₀ (⟨PUnit.unit⟩ : PtCat.{v}))

lemma lf_of_kan (K : SSet.{v}) [KanComplex K] (p : K ⟶ nerve PtCat.{v}) : leftFibrations p := by
  intro A B i hi
  cases hi
  constructor
  intro t b sq
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling t
  exact ⟨⟨{ l := σ, fac_left := hσ.symm, fac_right := nerve_hom_ext _ _ }⟩⟩

lemma fib_eq_top {E : SSet.{v}} (p : E ⟶ nerve PtCat.{v}) (b : (nerve PtCat.{v}) _⦋0⦌) :
    ContrFiber.fib p b = ⊤ := by
  ext U x
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  exact ⟨stdSimplex.objEquiv.symm (U.unop.const _ 0), Subsingleton.elim _ _⟩

/-- **Whitehead for Kan complexes**: a weak equivalence between Kan complexes has a simplicial homotopy
inverse. -/
theorem kan_whitehead {K L : SSet.{v}} [KanComplex K] [KanComplex L] (f : K ⟶ L)
    (hf : SSetW.IsWeakEquivalence f) :
    ∃ g : L ⟶ K, Nonempty (SSet.Homotopy (f ≫ g) (𝟙 K)) ∧ Nonempty (SSet.Homotopy (g ≫ f) (𝟙 L)) := by
  let q : L ⟶ nerve PtCat.{v} := ptN
  let p : K ⟶ nerve PtCat.{v} := f ≫ q
  have hw : ∀ b : (nerve PtCat.{v}) _⦋0⦌, SSetW.IsWeakEquivalence (FibWeak.fibMap p q f rfl b) := by
    intro b
    have := FibWeak.isIso_ι_of_eq_top (fib_eq_top p b)
    have := FibWeak.isIso_ι_of_eq_top (fib_eq_top q b)
    refine SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso (ContrFiber.fib q b).ι) ?_
    rw [FibWeak.fibMap_ι]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp hf
  obtain ⟨-, g, -, H₁, H₂, -, -, h10, h11, h20, h21⟩ :=
    fiberwise_weak_left_fibrations_mapping_equivalence p q (lf_of_kan K p) (lf_of_kan L q) f rfl hw
  exact ⟨g, ⟨⟨H₁, h10, h11, bot_tensor_ext _ _⟩⟩, ⟨⟨H₂, h20, h21, bot_tensor_ext _ _⟩⟩⟩

end Whitehead

end StableAdams.SectionedFibrationClassification.ULiftW
