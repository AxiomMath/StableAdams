module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Integral.BisimplicialDiagonal
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.AcyclicFiber.HomotopyGroupBijective
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.FiberwiseCriterion
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FilteredColimit
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Simplicial HomotopicalAlgebra StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open scoped unitInterval

namespace StableAdams.McDuffSegalGroupCompletion.Hofib

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.McDuffSegalGroupCompletion.IntegralBar
/-! ### Transposing ordinary squares -/

section Ord

variable {X B X' B' : Type 1} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace X']
  [TopologicalSpace B']

/-- Reversal of paths. -/
def rev (γ : C(I, B')) : C(I, B') := γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

lemma rev_apply (γ : C(I, B')) (t : I) : rev γ t = γ (unitInterval.symm t) := rfl

lemma rev_rev (γ : C(I, B')) : rev (rev γ) = γ := by
  ext t
  simp [rev_apply]

lemma continuous_rev : Continuous (rev : C(I, B') → C(I, B')) :=
  ContinuousMap.continuous_precomp _

variable (f : C(B, B')) (q : C(X', B'))

/-- The transposition of ordinary homotopy pullbacks, `(b, x', γ) ↦ (x', b, γ⁻¹)`. -/
def tr : C(hPb f q, hPb q f) where
  toFun z := ⟨(z.1.2.1.1, ⟨(z.1.1, rev z.1.2.1.2), by
      change z.1.2.1.2 (unitInterval.symm 0) = f z.1.1
      rw [unitInterval.symm_zero]
      exact z.2.symm⟩), by
      change q z.1.2.1.1 = z.1.2.1.2 (unitInterval.symm 1)
      rw [unitInterval.symm_one]
      exact z.1.2.2.symm⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)) _
    · exact continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_rev.comp
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))

lemma tr_tr (z : hPb f q) : tr q f (tr f q z) = z := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_)))
  exact rev_rev _

/-- **The transposition homeomorphism** of ordinary homotopy pullbacks. -/
def trHomeo : hPb f q ≃ₜ hPb q f where
  toFun := tr f q
  invFun := tr q f
  left_inv := tr_tr f q
  right_inv := tr_tr q f
  continuous_toFun := (tr f q).continuous
  continuous_invFun := (tr q f).continuous

variable (p : C(X, B)) (a : C(X, X'))

lemma tr_comp_ordComparison (w : q.comp a = f.comp p) :
    (tr f q).comp (ordComparison p q a f w) = ordComparison a f p q w.symm := by
  ext x
  · rfl
  · rfl
  · change q (a x) = f (p x)
    exact congrArg (fun φ : C(X, B') => φ x) w

/-- **Ordinary homotopy cartesian squares are symmetric.** -/
theorem isOrdHC_transpose (w : q.comp a = f.comp p) :
    IsOrdHomotopyCartesian p q a f w ↔ IsOrdHomotopyCartesian a f p q w.symm := by
  unfold IsOrdHomotopyCartesian
  rw [← tr_comp_ordComparison f q p a w]
  exact (IsWeakHomotopyEquivalence.comp_iff_left (IsWeakHomotopyEquivalence.of_homeomorph (trHomeo f q))).symm

end Ord

/-! ### Transposing simplicial squares -/

attribute [local instance] KanQuillen.modelCategory

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback in
/-- **Homotopy cartesian squares of simplicial sets are symmetric.** -/
theorem hc_transpose {X B X' B' : SSet.{1}} (p : X ⟶ B) (q : X' ⟶ B') (α : X ⟶ X') (f : B ⟶ B')
    (w : p ≫ f = α ≫ q) :
    IsHomotopyCartesian sSetFact f q p α w ↔ IsHomotopyCartesian sSetFact q f α p w.symm := by
  rw [isHomotopyCartesian_iff_realized p q α f w, isHomotopyCartesian_iff_realized α f p q w.symm]
  exact isOrdHC_transpose (rz f) (rz q) (rz p) (rz α) _

/-! ### Integral acyclicity of spaces -/

/-- **Integral acyclicity of a space**: `singH (ULift.{1} ℤ) Y m = 0` for `m > 0`. -/
def TAcyclic (Y : TopCat.{1}) : Prop := ∀ m, 0 < m → Subsingleton (singH (ULift.{1} ℤ) Y m)

theorem tAcyclic_iff_mathlibH (Y : TopCat.{1}) :
    TAcyclic Y ↔ ∀ m, 0 < m → Subsingleton (mathlibH (ULift.{1} ℤ) Y m) :=
  forall_congr' fun m => imp_congr_right fun _ => (abutmentEquiv (ULift.{1} ℤ) Y m).toEquiv.subsingleton_congr

/-- **Weak homotopy equivalences preserve and reflect integral acyclicity.** -/
theorem tAcyclic_iff_of_weak {Y Z : TopCat.{1}} (g : Y ⟶ Z) (hg : IsWeakHomotopyEquivalence g.hom) :
    TAcyclic Y ↔ TAcyclic Z := by
  have hW : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (TopCat.toSSet.map g) :=
    (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.kanW_iff_isWeakEquivalence _).1 ((kanW_sing_iff g).2 hg)
  rw [tAcyclic_iff_mathlibH, tAcyclic_iff_mathlibH]
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  have := StableAdams.McDuffSegalGroupCompletion.isIso_homologyMap_of_weak (ULift.{1} ℤ) (TopCat.toSSet.map g) hW m
  exact (asIso (SSet.homologyMap (TopCat.toSSet.map g) liftedIntegerCoefficient m)).toLinearEquiv.toEquiv.subsingleton_congr

lemma subsingleton_toTop_pt : Subsingleton (SSet.toTop.obj (Δ[0] : SSet.{1})) :=
  (RealizationPiZero.stdSimplexHomeo 0).symm.injective.subsingleton

lemma subsingleton_pt_obj (n : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{1}).obj n) :=
  ⟨fun a b => SSet.stdSimplex.objEquiv.injective (by
    rw [SimplexCategory.eq_const_to_zero (SSet.stdSimplex.objEquiv a),
      SimplexCategory.eq_const_to_zero (SSet.stdSimplex.objEquiv b)])⟩

/-- The point has no positive integral homology. -/
theorem subsingleton_homology_pt (m : ℕ) (hm : 0 < m) :
    Subsingleton (SSet.homology (Δ[0] : SSet.{1}) liftedIntegerCoefficient m : ModuleCat.{1} (ULift.{1} ℤ)) := by
  have := subsingleton_toTop_pt
  have : TotallyDisconnectedSpace (SSet.toTop.obj (Δ[0] : SSet.{1})) :=
    ⟨fun t _ _ => Set.subsingleton_of_subsingleton⟩
  have h0 := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{1} (ULift.{1} ℤ)) m liftedIntegerCoefficient (SSet.toTop.obj (Δ[0] : SSet.{1})) (by omega)
  have hZ : Subsingleton (SSet.homology (TopCat.toSSet.obj (SSet.toTop.obj (Δ[0] : SSet.{1})))
      liftedIntegerCoefficient m : ModuleCat.{1} (ULift.{1} ℤ)) := (ModuleCat.isZero_iff_subsingleton).1 h0
  have u := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit (ULift.{1} ℤ) (Δ[0] : SSet.{1}) m
  have e1 := asIso (SSet.homologyMap (sSetTopAdj.unit.app (Δ[0] : SSet.{1})) liftedIntegerCoefficient m)
  exact e1.toLinearEquiv.toEquiv.subsingleton_congr.2 hZ

/-- **The realization of an integrally acyclic simplicial set is integrally acyclic.** -/
theorem tAcyclic_toTop {K : SSet.{1}} (hK : Acyclic K) : TAcyclic (SSet.toTop.obj K) := by
  rw [tAcyclic_iff_mathlibH]
  intro m hm
  have u := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit (ULift.{1} ℤ) K m
  have e1 := asIso (SSet.homologyMap (sSetTopAdj.unit.app K) liftedIntegerCoefficient m)
  have : IsIso (SSet.homologyMap (SignedWordHammockDiagram.ThmA.toPt K) liftedIntegerCoefficient m) :=
    (quasiIsoAt_iff_isIso_homologyMap _ m).1 ((quasiIso_iff _).1 hK m)
  have e2 := asIso (SSet.homologyMap (SignedWordHammockDiagram.ThmA.toPt K) liftedIntegerCoefficient m)
  have h := subsingleton_homology_pt m hm
  exact e1.symm.toLinearEquiv.toEquiv.subsingleton_congr.2 (e2.toLinearEquiv.toEquiv.subsingleton_congr.2 h)

/-! ### Homotopy fibres of maps to a weakly contractible simplicial set -/

section Contr

variable {X X' : SSet.{1}} (α : X ⟶ X')

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion in
/-- The square `X = X` over `X' → Δ⁰` is homotopy cartesian when `X'` is weakly contractible. -/
theorem hc_toPt (hX' : SignedWordHammockDiagram.ThmA.WContr X') :
    IsHomotopyCartesian sSetFact (pt X') (pt X) α (𝟙 X) (pt_ext _ _) := by
  have hA : SSetW.IsWeakEquivalence (pt X') := by
    have e : pt X' = SignedWordHammockDiagram.ThmA.toPt X' := pt_ext _ _
    rw [e]; exact hX'
  refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ (𝟙 _) (pt X) (pt X) (𝟙 X)
    (pt_ext _ _) (pt X') (𝟙 X) (𝟙 _) (𝟙 X) (pt_ext _ _) (pt_ext _ _) (pt_ext _ _) rfl hA
    (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_id _)).2
    (hc_point_of_weak (𝟙 X) (SSetW.isWeakEquivalence_id _))

open StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion in
/-- **The homotopy fibres of `|α|` are those of `|X| → |Δ⁰|`.** -/
theorem weak_dfm_of_wcontr (hX' : SignedWordHammockDiagram.ThmA.WContr X') (x' : SSet.toTop.obj X') :
    IsWeakHomotopyEquivalence (ordDerivedFibreMap (rz α) (rz (pt X)) (rz (𝟙 X)) (rz (pt X'))
      (rz_w α (pt X) (𝟙 X) (pt X') (pt_ext _ _)) x') :=
  (isOrdHomotopyCartesian_iff _ _ _ _ _).1
    ((isHomotopyCartesian_iff_realized α (pt X) (𝟙 X) (pt X') (pt_ext _ _)).1 (hc_toPt α hX')) x'

variable (X)

/-- `|X|` into the homotopy fibre of `|X| → |Δ⁰|`. -/
def toHofibPt (y : SSet.toTop.obj (Δ[0] : SSet.{1})) :
    C(SSet.toTop.obj X, hofib (rz (StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion.pt X)) y) :=
  ⟨fun x => ⟨mappingPathConst _ x, subsingleton_toTop_pt.elim _ _⟩,
    (mappingPathConst _).continuous.subtype_mk _⟩

/-- The homotopy fibre of `|X| → |Δ⁰|` is the whole mapping path space. -/
def hofibPtHomeo (y : SSet.toTop.obj (Δ[0] : SSet.{1})) :
    hofib (rz (StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion.pt X)) y ≃ₜ mappingPath (rz (StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion.pt X)) where
  toFun := Subtype.val
  invFun m := ⟨m, subsingleton_toTop_pt.elim _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

theorem weak_toHofibPt (y : SSet.toTop.obj (Δ[0] : SSet.{1})) :
    IsWeakHomotopyEquivalence (toHofibPt X y) := by
  have h : ((hofibPtHomeo X y : C(_, _))).comp (toHofibPt X y) = mappingPathConst (rz (StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion.pt X)) :=
    ContinuousMap.ext fun _ => rfl
  have h2 := isWeakHomotopyEquivalence_mappingPathConst (rz (StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion.pt X))
  rw [← h] at h2
  exact (IsWeakHomotopyEquivalence.comp_iff_left (IsWeakHomotopyEquivalence.of_homeomorph _)).1 h2

variable {X}

/-- **The homotopy fibres of a map to a weakly contractible simplicial set are acyclic when the source is.** -/
theorem tAcyclic_hofib_of_wcontr (hX : Acyclic X) (hX' : SignedWordHammockDiagram.ThmA.WContr X') (x' : SSet.toTop.obj X') :
    TAcyclic (TopCat.of (hofib (rz α) x')) := by
  have h1 := (tAcyclic_iff_of_weak (TopCat.ofHom (toHofibPt X (rz (StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion.pt X') x')))
    (weak_toHofibPt X _)).1 (tAcyclic_toTop hX)
  exact (tAcyclic_iff_of_weak (TopCat.ofHom _) (weak_dfm_of_wcontr α hX' x')).2 h1

end Contr

/-! ### Homotopy fibres of the base map -/

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback in
/-- **The homotopy fibres of the base map of a homotopy cartesian square with acyclic source and weakly contractible
target corner are integrally acyclic.** -/
theorem tAcyclic_hofib_of_hc {X B X' B' : SSet.{1}} (p : X ⟶ B) (q : X' ⟶ B') (α : X ⟶ X') (f : B ⟶ B')
    (w : p ≫ f = α ≫ q) (hS : IsHomotopyCartesian sSetFact f q p α w) (hX : Acyclic X)
    (hX' : SignedWordHammockDiagram.ThmA.WContr X') (hp : Function.Surjective (rz p)) (b : SSet.toTop.obj B) :
    TAcyclic (fiberTop (FibreAcyclic.endpointTop (rz f)) (rz f b)) := by
  obtain ⟨x, rfl⟩ := hp b
  have hT := (hc_transpose p q α f w).1 hS
  have hR := (isOrdHomotopyCartesian_iff _ _ _ _ _).1
    ((isHomotopyCartesian_iff_realized α f p q w.symm).1 hT) (rz α x)
  have h2 := (tAcyclic_iff_of_weak (TopCat.ofHom _) hR).1 (tAcyclic_hofib_of_wcontr α hX hX' (rz α x))
  have e : rz q (rz α x) = rz f (rz p x) := by
    rw [rz_comp_apply, rz_comp_apply, w]
  rw [← e]
  exact h2

end StableAdams.McDuffSegalGroupCompletion.Hofib
