module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.StraightenedMapArrowChain
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rows of the paper's comparison

The paper replaces the étale row of its glued zigzag by the interpolating singular étale row and
then by the topological row (`Ét_p ←α̃ SÉt_p →β Map(K, (Sing X^top)^_p)` evaluated at the canonical
geometric point).

* `rowS E e`, `rowEN E e`, `glDiskRigidSections E e`: for a functor `E : LFTSimp ⥤ SSet` and a
  vertex `e`, the Γ-spaces with rigid sections of the three sphere systems `𝒮`, `𝒟¹`, `GL(𝒟)`;
* `tS θ`, `tEN θ`, `tGL θ`: the maps induced on them by a transformation `θ : E ⟶ E'`; they commute
  with `z = rigZ` and `τ̃ = rigTau` (`z_square`, `tau_square`, from `zRigHom_natural`);
* `isEquiv_left_of_square`, `isEquiv_right_of_square`: two-out-of-three for equivalences of Γ-spaces
  with rigid sections in a commutative square;
* `isEquiv_zSet`, `isEquiv_zTop`: the backward legs `z` of the singular étale and topological rows
  are equivalences, **derived** from `z` on `Ét_p` and the `α̃` input `AlphaWeak` by
  two-out-of-three, and then from the unconditional weakness of `β`.
-/

open CategoryTheory Limits Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### Two-out-of-three for equivalences of Γ-spaces with rigid sections -/

theorem isEquiv_left_of_square {A B C D : RigSObj.{1}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D}
    (sq : a ≫ b = c ≫ d) (ha : RigSObj.IsEquiv a) (hb : RigSObj.IsEquiv b) (hd : RigSObj.IsEquiv d) :
    RigSObj.IsEquiv c := fun n I S => by
  have h := congrArg (fun h => (show RigSHom _ _ from h).φ n I S) sq
  refine SSetW.IsWeakEquivalence.of_comp_left (hd n I S) ?_
  change SSetW.IsWeakEquivalence ((show RigSHom _ _ from c ≫ d).φ n I S)
  rw [← h]
  exact (ha n I S).comp (hb n I S)

theorem isEquiv_right_of_square {A B C D : RigSObj.{1}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D}
    (sq : a ≫ b = c ≫ d) (ha : RigSObj.IsEquiv a) (hc : RigSObj.IsEquiv c) (hd : RigSObj.IsEquiv d) :
    RigSObj.IsEquiv b := fun n I S => by
  have h := congrArg (fun h => (show RigSHom _ _ from h).φ n I S) sq
  refine SSetW.IsWeakEquivalence.of_comp_right (ha n I S) ?_
  change SSetW.IsWeakEquivalence ((show RigSHom _ _ from a ≫ b).φ n I S)
  rw [h]
  exact (hc n I S).comp (hd n I S)

variable (p : ℕ) [Fact p.Prime]

/-! ### The rows and the maps between them -/

/-- An object of a row: a sphere system with a functor and a vertex. -/
abbrev rowS (E : LFTSimp ⥤ SSet.{1}) (e : Vtx E) :=
  etRigObj _ goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) E e

abbrev rowEN (E : LFTSimp ⥤ SSet.{1}) (e : Vtx E) :=
  etRigObj _ goodFactors_EN (basepointFixed_EN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_EN specC) E e

abbrev glDiskRigidSections (E : LFTSimp ⥤ SSet.{1}) (e : Vtx E) :=
  etRigObj _ goodFactors_DGL (basepointFixed_DGL specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_DGL specC) E e

/-- A transformation on the three systems. -/
abbrev tS {E E' : LFTSimp ⥤ SSet.{1}} (θ : E ⟶ E') (e : Vtx E) (e' : Vtx E') : rowS E e ⟶ rowS E' e' :=
  etRigHom goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) θ e e'

abbrev tEN {E E' : LFTSimp ⥤ SSet.{1}} (θ : E ⟶ E') (e : Vtx E) (e' : Vtx E') : rowEN E e ⟶ rowEN E' e' :=
  etRigHom goodFactors_EN (basepointFixed_EN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_EN specC) θ e e'

abbrev tGL {E E' : LFTSimp ⥤ SSet.{1}} (θ : E ⟶ E') (e : Vtx E) (e' : Vtx E') : glDiskRigidSections E e ⟶ glDiskRigidSections E' e' :=
  etRigHom goodFactors_DGL (basepointFixed_DGL specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_DGL specC) θ e e'

theorem z_square {E E' : LFTSimp ⥤ SSet.{1}} (θ : E ⟶ E') (e₁ e : Vtx E) (f₁ f : Vtx E') :
    tEN θ e₁ f₁ ≫ rigZ E' f₁ f = rigZ E e₁ e ≫ tS θ e f :=
  zRigHom_natural goodFactors_EN goodFactors_SN (sphereZHom specC) (basepointFixed_EN specC)
    (basepointFixed_SN specC) E e₁ (StableAdams.AlgebraicPermutativeCategories.constSymm_EN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) θ e f₁ f

theorem tau_square {E E' : LFTSimp ⥤ SSet.{1}} (θ : E ⟶ E') (e₁ e₃ : Vtx E) (f₁ f₃ : Vtx E') :
    tEN θ e₁ f₁ ≫ rigTau E' f₁ f₃ = rigTau E e₁ e₃ ≫ tGL θ e₃ f₃ :=
  zRigHom_natural goodFactors_EN goodFactors_DGL (sphereTauHom (B := specC)) (basepointFixed_EN specC)
    (basepointFixed_DGL specC) E e₁ (StableAdams.AlgebraicPermutativeCategories.constSymm_EN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_DGL specC) θ e₃ f₁ f₃

/-! ### The backward legs are equivalences -/

section Legs

variable (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)

include hz hαS hαE in
/-- **`z` on the singular étale row is an equivalence.** -/
theorem isEquiv_zSet (eS₁ eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) (e₁ eE : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) :
    RigSObj.IsEquiv (rigZ (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))) eS₁ eS) :=
  isEquiv_left_of_square (z_square (alphaTildeN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eS₁ eS e₁ eE)
    (weq_rowAlpha p goodFactors_EN _ _ hαE eS₁ e₁) (isEquiv_rigZ hz e₁ eE)
    (weq_rowAlpha p goodFactors_SN _ _ hαS eS eE)

include hz hαS hαE in
/-- **`z` on the topological row is an equivalence.** -/
theorem isEquiv_zTop (v : 𝟙_ SSet.{1} ⟶ (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))) (eS₁ eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
    (e₁ eE : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) (eH₁ eH : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) :
    RigSObj.IsEquiv (rigZ (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eH₁ eH) :=
  isEquiv_right_of_square (z_square (betaEN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) v) eS₁ eS eH₁ eH)
    (weq_rowBetaE p goodFactors_EN _ _ v eS₁ eH₁) (isEquiv_zSet p hz hαS hαE eS₁ eS e₁ eE)
    (weq_rowBetaE p goodFactors_SN _ _ v eS eH)

end Legs

end StableAdams.ArithmeticFractureSquare.ModP.Et
