module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.ZeroGrade
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.DiagonalNerveMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.UnnormalizedDiagram
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Maps of rigid nerves induced by functors, and `Ét_C` on the locally-finite-type domain

* `homL hP hQ F J S : rigL P hP J S ⟶ rigL Q hQ J S`: the map of rigid diagonal nerves induced by a
  functor `F : P ⟶ Q` of graded permutative categories over `Spec ℂ` (`homDiag F J S`), in the
  domain `LFTSimp`;
* `etE0L Ω C = toDom ⋙ etE0 Ω C : LFTSimp ⥤ SSet.{1}`: `Ét_C` on simplicial complex schemes locally
  of finite type; at the terminal object it is `Map(K, K)` (`etE0L_term`).
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.GammaSpaceHomotopyTheory Opposite

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat StrictPermCat

/-! ### Maps of rigid nerves induced by functors -/

variable {P Q : GradedPermCat (Over specC)} (hP : GoodFactors P) (hQ : GoodFactors Q) (F : GradedPermCat.Hom P Q)

/-- The induced map of rigid diagonal nerves, in the domain. -/
noncomputable def homL {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : rigL P hP J S ⟶ rigL Q hQ J S :=
  ObjectProperty.homMk (homDiag F J S)

lemma homDiag_eqToHom {n : ℕ} {J J' : Fin n → ℕ} (h : J = J') :
    homDiag F J Finset.univ ≫ eqToHom (congrArg (diagN Q) h) = eqToHom (congrArg (diagN P) h) ≫ homDiag F J' Finset.univ := by
  subst h; simp

variable (E : LFTSimp ⥤ SSet.{v})

variable (hpP : P.BasepointFixed) (hpQ : Q.BasepointFixed)

/-! ### `Ét_C` on the domain -/

section systems

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

/-- `Ét_C` on the domain, through the `ℂ`-linear inclusion. -/
noncomputable abbrev etE0L : LFTSimp ⥤ SSet.{1} := toDom ⋙ etE0 Ω C

lemma etE0L_term : (etE0L Ω C).obj termL = (CategoryTheory.ihom (Kt Ω C)).obj (Kt Ω C) := rfl

end systems

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
