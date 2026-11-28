module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Basic
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.AffineResolution.HomologyDetection
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.LiftingProperty
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The affine resolution levels: empty inputs, the point, and weak equivalences

For a commutative ring `R` and the affine monad `T = A_R` on simplicial sets:

* `isEmpty_pw_obj`: if `X` has no vertices then (for `R` nontrivial) every `T^n X`, `n ≥ 1`, is
  empty in every degree (an affine combination has coefficient sum `1`), and `Tot` of the
  resolution is empty (`isEmpty_tot_resolution`);
* `kanComplex_of_isEmpty`: a simplicial set with no simplices is Kan;
* `subsingleton_A`, `uniquePwObj`: the affine monad on a one-point type is a point, hence `T^n` of
  a simplicial set with one simplex in each degree has one simplex in each degree; so does `Tot` of
  a levelwise point (`uniqueTotObj`);
* `isWeakEquivalence_pwMap`: for a weak equivalence `f : X ⟶ Y` and a vertex of `X`, every
  `T^n f` is a weak equivalence (homology detection for one affine stage, iterated, with the
  iterated unit basepoints);
* `isEmpty_of_isWeakEquivalence`: a weak equivalence out of a simplicial set with no vertices has
  target with no vertices.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCoefficient

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

/-! ### Empty simplicial sets -/

/-- No vertices means no simplices at all. -/
lemma isEmpty_obj_of_isEmpty_zero (X : SSet.{u}) (h : IsEmpty (X _⦋0⦌)) (k : SimplexCategoryᵒᵖ) :
    IsEmpty (X.obj k) :=
  ⟨fun x => h.false (X.map (SimplexCategory.const ⦋0⦌ k.unop 0).op x)⟩

/-- **A simplicial set with no simplices is a Kan complex.** -/
theorem kanComplex_of_isEmpty (X : SSet.{u}) (h : ∀ k, IsEmpty (X.obj k)) : KanComplex X :=
  kanComplex_of_hornFilling X fun _ k => ⟨fun {u _} _ =>
    ((h _).false (u.app _ (horn.face k (k.succAbove 0) (Fin.succAbove_ne k 0)))).elim⟩

/-- A map between simplicial sets with no simplices is an isomorphism. -/
lemma isIso_of_isEmpty {X Y : SSet.{u}} (f : X ⟶ Y) (hX : ∀ k, IsEmpty (X.obj k))
    (hY : ∀ k, IsEmpty (Y.obj k)) : IsIso f := by
  have : ∀ k, IsIso (f.app k) := fun k => (isIso_iff_bijective _).2
    ⟨fun a => ((hX k).false a).elim, fun b => ((hY k).false b).elim⟩
  exact NatIso.isIso_of_isIso_app f

variable (R : Type u) [CommRing R]

/-- The affine monad on an empty type is empty. -/
lemma isEmpty_A [Nontrivial R] (S : Type u) [IsEmpty S] : IsEmpty (A R S) :=
  ⟨fun a => by
    have h0 : a.1 = 0 := Subsingleton.elim _ _
    have := a.2
    rw [h0] at this
    simp [aug] at this⟩

end StableAdams.ArithmeticFractureSquare.BKCoefficient

namespace StableAdams.ArithmeticFractureSquare.BKCoefficient

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

variable (R : Type u) [CommRing R]

/-- `T^n X` has no simplices for `n ≥ 1` when `X` has none... (and for `n = 0` trivially). -/
lemma isEmpty_pw_obj [Nontrivial R] (X : SSet.{u}) (hX : ∀ k, IsEmpty (X.obj k)) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : IsEmpty ((pw (simplicialMonad R) n X).obj k) := by
  induction n with
  | zero => exact hX k
  | succ n ih =>
    have := ih
    exact isEmpty_A R ((pw (simplicialMonad R) n X).obj k)

/-- `Tot Z` is empty when `Z⁰` is. -/
lemma isEmpty_tot_of_isEmpty_zero (Z : CosimplicialObject SSet.{u})
    (hZ : ∀ k, IsEmpty ((Z.obj ⦋0⦌).obj k)) (r : SimplexCategoryᵒᵖ) :
    IsEmpty ((Tot.obj Z).obj r) :=
  ⟨fun z => (hZ (op ⦋0⦌)).false (((z : cyl.obj r.unop ⟶ Z).app ⦋0⦌).app (op ⦋0⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
      SSet.stdSimplex.objEquiv.symm (𝟙 _)))⟩

/-- **`Tot` of the affine resolution of a simplicial set with no vertices is empty.** -/
theorem isEmpty_tot_resolution [Nontrivial R] (X : SSet.{u}) (hX : IsEmpty (X _⦋0⦌))
    (r : SimplexCategoryᵒᵖ) :
    IsEmpty ((Tot.obj (resolution (simplicialMonad R) X)).obj r) :=
  isEmpty_tot_of_isEmpty_zero _ (fun k =>
    isEmpty_pw_obj R X (isEmpty_obj_of_isEmpty_zero X hX) 1 k) r

/-! ### The point -/

/-- An affine combination of points of a one-point type is the point. -/
lemma A_val_eq_single (S : Type u) [Unique S] (a : A R S) : a.1 = Finsupp.single default 1 := by
  have h := a.2
  rw [Finsupp.unique_single a.1, aug_single] at h
  rw [Finsupp.unique_single a.1, h]

lemma subsingleton_A (S : Type u) [Unique S] : Subsingleton (A R S) :=
  ⟨fun a b => Subtype.ext ((A_val_eq_single R S a).trans (A_val_eq_single R S b).symm)⟩

/-- The affine monad on a one-point type is a point. -/
@[instance_reducible]
def uniqueA (S : Type u) [Unique S] : Unique (A R S) :=
  haveI := subsingleton_A R S
  uniqueOfSubsingleton (unit default)

/-- `T^n` of a simplicial set with one simplex in each degree has one simplex in each degree. -/
@[instance_reducible]
def uniquePwObj (X : SSet.{u}) (hX : ∀ k, Unique (X.obj k)) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Unique ((pw (simplicialMonad R) n X).obj k) :=
  match n with
  | 0 => hX k
  | n + 1 =>
    letI := uniquePwObj X hX n k
    uniqueA R ((pw (simplicialMonad R) n X).obj k)

/-- A totalization of a levelwise point has exactly one simplex in each degree. -/
@[instance_reducible]
def uniqueTotObj (Z : CosimplicialObject SSet.{u}) [hZ : ∀ n k, Unique ((Z.obj n).obj k)]
    (r : SimplexCategoryᵒᵖ) : Unique ((Tot.obj Z).obj r) where
  default := ({
    app n := {
      app k := TypeCat.ofHom fun _ => default
      naturality _ _ _ := by ext; exact Subsingleton.elim _ _ }
    naturality _ _ _ := by ext; exact Subsingleton.elim _ _ } :
      cyl.obj r.unop ⟶ Z)
  uniq z := by
    refine NatTrans.ext (funext fun n => ?_)
    ext k x
    exact Subsingleton.elim _ _

/-- The terminal simplicial set has one simplex in each degree. -/
@[instance_reducible]
def uniqueUnitObj (k : SimplexCategoryᵒᵖ) : Unique ((𝟙_ SSet.{u}).obj k) :=
  letI : Unique (SSet.stdSimplex.obj k.unop ⟶ 𝟙_ SSet.{u}) :=
    ⟨⟨toUnit _⟩, fun _ => toUnit_unique _ _⟩
  Equiv.unique SSet.yonedaEquiv.symm

/-- `toUnit` of a simplicial set with one simplex in each degree is an isomorphism. -/
lemma isIso_toUnit_of_unique (X : SSet.{u}) (hX : ∀ k, Unique (X.obj k)) : IsIso (toUnit X) := by
  have : ∀ k, IsIso ((toUnit X).app k) := fun k => by
    have := uniqueUnitObj.{u} k
    exact (isIso_iff_bijective _).2
      ⟨fun a b _ => (hX k).uniq a ▸ ((hX k).uniq b).symm, fun b => ⟨(hX k).default,
        Subsingleton.elim _ _⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-! ### Weak equivalences -/

/-- The iterated unit basepoints `η(⋯η(x₀))` of `T^n X`. -/
def ptIter {X : SSet.{u}} (x₀ : X _⦋0⦌) : ∀ n : ℕ, (pw (simplicialMonad R) n X) _⦋0⦌
  | 0 => x₀
  | n + 1 => (eta (simplicialMonad R) (pw (simplicialMonad R) n X)).app _ (ptIter x₀ n)

lemma pwMap_ptIter {X Y : SSet.{u}} (f : X ⟶ Y) (x₀ : X _⦋0⦌) (n : ℕ) :
    (pwMap (simplicialMonad R) n f).app _ (ptIter R x₀ n) = ptIter R (f.app _ x₀) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((simplicialMonad R).map (pwMap (simplicialMonad R) n f)).app _
        ((eta (simplicialMonad R) _).app _ (ptIter R x₀ n)) =
      (eta (simplicialMonad R) _).app _ (ptIter R (f.app _ x₀) n)
    rw [← ih]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (eta_naturality (simplicialMonad R) (pwMap (simplicialMonad R) n f)) _) _).symm

/-- **Every iterate `T^n f` of a weak equivalence with a vertex in its source is a weak
equivalence.** -/
theorem isWeakEquivalence_pwMap {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) (x₀ : X _⦋0⦌) (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pwMap (simplicialMonad R) n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have hq := StableAdams.ArithmeticFractureSquare.SimplicialModel.simplicial_weak_equivalences_induce_homology_isomorphisms
      R _ ih
    exact (StableAdams.ArithmeticFractureSquare.SimplicialModel.affine_free_module_homology_detection R
      (pwMap (simplicialMonad R) n f) (ptIter R x₀ n) (ptIter R (f.app _ x₀) n)
      (pwMap_ptIter R f x₀ n)
      (fun m => (quasiIsoAt_iff_isIso_homologyMap _ m).1 (hq.quasiIsoAt m))).2.2

/-- A weak equivalence out of a simplicial set with no vertices has target with no vertices. -/
lemma isEmpty_of_isWeakEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) (hX : IsEmpty (X _⦋0⦌)) : IsEmpty (Y _⦋0⦌) :=
  ⟨fun y => by
    obtain ⟨a, -⟩ := hf.bijective_mapπ₀.2 (π₀.mk y)
    obtain ⟨x, -⟩ := π₀.mk_surjective a
    exact hX.false x⟩

end StableAdams.ArithmeticFractureSquare.BKCoefficient
