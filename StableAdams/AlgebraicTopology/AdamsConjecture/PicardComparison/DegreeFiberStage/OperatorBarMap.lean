module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.FiberPowerOperator
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.BarSubdivision
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.PicardMapRestriction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.FiberLaws
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Grothendieck arrow of the native May bar on the rank-`k` family simplices

The singular nerve of the one-object continuous category of the rank-`k` monoid `SM X k`
maps *simplicially* into `mayOperatorBar X`:

`selfEqRankBarMap X k = (selfEqRankMonoidInversePairFunctor X k).singNerveMap ≫ OpRec.ιF _ (pt 1)`.

On the simplices in its image we compute tag, grade and fibre label family, and deduce the fibre
of `mayOperatorBarGrothArrowAt` as the explicit power operator of the continuous family of
self-equivalences which the singular simplex consists of.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection StableAdams.RankOneFiberDegree
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1}) (k : ℕ)

/-- The singular nerve of the one-object continuous category of the rank-`k` monoid. -/
abbrev selfEqRankSing : SSet.{1} := (selfEqRankMonoidAction X k).actionCat.singNerve

/-- **The simplicial map** from the rank-`k` one-object singular nerve to the native May bar:
the inverse-pair unary embedding followed by the inclusion of the unary vertex fibre of the
operator bar (constant strings at the tag `pt 1` with identity operators). -/
def selfEqRankBarMap : selfEqRankSing X k ⟶ mayOperatorBar X :=
  (selfEqRankMonoidInversePairFunctor X k).singNerveMap ≫
    OpRec.ιF (OpRec.ofFunctor (rectifiedTotalDiagram (inversePairLabelMay X))) (CoCart.pt 1)

/-- The bar simplex of `mayOperatorBar X` of a singular simplex of the rank-`k` monoid category. -/
abbrev selfEqRankBarSimplex {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌) : (mayOperatorBar X) _⦋q⦌ :=
  (selfEqRankBarMap X k).app (op ⦋q⦌) s

/-- The continuous family of composable strings which a singular simplex consists of. -/
def selfEqRankParamChain {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌) :
    C(simplexParameter q, (selfEqRankMonoidAction X k).actionCat.Level q) :=
  TopCat.toSSetObjEquivSet ((selfEqRankMonoidAction X k).actionCat.internalNerve.obj (op ⦋q⦌))
    (op ⦋q⦌) s

/-- **The continuous family of self-equivalences of a singular simplex at the vertex `i`**:
at the parameter `t`, the monoid element of the arrow `0 ⟶ i` of the composable string at `t`
(the composite of the first `i` entries of the string). -/
def selfEqRankFamily {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌) (i : Fin (q + 1)) :
    C(simplexParameter q, SM X k) :=
  ⟨fun t ↦ (show PUnit.{2} × SM X k from
      KArrowCat.arr (selfEqRankParamChain X k s t) 0 i (Fin.zero_le i)).2,
    continuous_snd.comp (continuous_kspace_val.comp
      ((KArrowCat.continuous_arr ((i : ℕ) - (0 : Fin (q + 1))) 0 i (Fin.zero_le i) (by simp)).comp
        (selfEqRankParamChain X k s).continuous))⟩

/-! ### Tag -/

theorem selfEqRankBarSimplex_tagAt {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌) (i : Fin (q + 1)) :
    mayOperatorBarTagAt X (selfEqRankBarSimplex X k s) i = CoCart.pt 1 := rfl

theorem selfEqRankBarSimplex_firstTag {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌) :
    mayOperatorBarFirstTag X (selfEqRankBarSimplex X k s) = CoCart.pt 1 := rfl

theorem selfEqRankBarSimplex_skip {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌) (i : Fin (q + 1)) :
    mayOperatorBarSkip X (selfEqRankBarSimplex X k s) i = 𝟙 (CoCart.pt.{1} 1) := rfl

theorem selfEqRankBarSimplex_skip_arrow {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌)
    (i : Fin (q + 1)) :
    Arrow.mk (mayOperatorBarSkip X (selfEqRankBarSimplex X k s) i) =
      Arrow.mk (𝟙 (CoCart.pt.{1} 1)) := rfl

/-! ### Grade -/

private theorem chart_val' (K : SimplexCategoryᵒᵖ) (s : (selfEqRankSing X k).obj K) :
    ((sigOne (selfEqDiscreteFixedSmash X).toKPermCat).singNerveMap.app K
      ((selfEqRankMonoidInclusion X k).singNerveMap.app K s)) =
    ((mayZeroSectionGammaRankMonoidBarIso X k).hom.app K s).val := rfl

private theorem eval_square' {A B C D : SSet.{1}} (f : A ⟶ B) (g : B ⟶ D) (v : A ⟶ C) (w : C ⟶ D)
    (e : f ≫ g = v ≫ w) (K : SimplexCategoryᵒᵖ) (s : A.obj K) :
    g.app K (f.app K s) = w.app K (v.app K s) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e K) s

private theorem forget_val' (K : SimplexCategoryᵒᵖ) (s : (selfEqRankSing X k).obj K) :
    (WMay (selfEqDiscreteFixedSmash X).toKPermCat (Fin 2) 0).singNerveMap.app K
      ((selfEqRankMonoidInversePairFunctor X k).singNerveMap.app K s) =
    ((mayZeroSectionGammaRankMonoidBarIso X k).hom.app K s).val :=
  (eval_square' _ _ _ _ (selfEqRankMonoidInversePairFunctor_sing X k) K s).trans
    (chart_val' X k K s)

/-- The grade of the inverse-pair unary label of a rank-`k` singular simplex is `k`. -/
theorem selfEqRankInversePair_grade (K : SimplexCategoryᵒᵖ) (s : (selfEqRankSing X k).obj K) :
    ((mayGradedE (selfEqDiscreteFixedSmash X)).grade 1 K
      ((selfEqRankMonoidInversePairFunctor X k).singNerveMap.app K s)).val 1 = k := by
  have h := ((mayZeroSectionGammaRankMonoidBarIso X k).hom.app K s).property
  exact congrArg (fun v : Vec 1 => v.val 1)
    (((gradedW (selfEqDiscreteFixedSmash X)).grade_f 1 K
        ((selfEqRankMonoidInversePairFunctor X k).singNerveMap.app K s)).symm.trans
      ((congrArg ((BGX X).G.grade 1 K) (forget_val' X k K s)).trans h))

theorem selfEqRankBarSimplex_gradeAt {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌) (i : Fin (q + 1))
    (l : Fin 1) :
    (mayOperatorBarGradeAt X (selfEqRankBarSimplex X k s) i).1 l.succ = k := by
  obtain rfl : l = 0 := Subsingleton.elim _ _
  exact selfEqRankInversePair_grade X k (op ⦋q⦌) s

/-- **Grade**: the single block of the bar simplex has rank `k`. -/
theorem selfEqRankBarSimplex_grade {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌)
    (l : Fin (ULift.down (mayOperatorBarFirstTag X (selfEqRankBarSimplex X k s))).n) :
    (mayOperatorBarGrade X (selfEqRankBarSimplex X k s)).1 l.succ = k :=
  selfEqRankBarSimplex_gradeAt X k s 0 l

/-! ### Fibre label family -/

theorem labelAt_heq (P : FixedSmashData.{1}) (m : P.Mor) {a : ℕ} (e : P.morGrade m = a)
    {b : ℕ} {x : P.V b} {g : P.M b}
    (hm : P.morEquiv m = ⟨b, show StableAdams.SectionedFibrationClassification.KSpace (P.V b × P.M b) from (x, g)⟩) :
    HEq (P.labelAt m e) g := by
  have hab : a = b := e.symm.trans (congrArg Sigma.fst hm)
  subst hab
  exact heq_of_eq (P.labelAt_eq m hm e)

theorem selfEqRankBarSimplex_fiberLabel_apply {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌)
    (i : Fin (q + 1))
    (j : Fin (ULift.down (mayOperatorBarTagAt X (selfEqRankBarSimplex X k s) i)).n)
    (t : simplexParameter q) :
    HEq (mayOperatorBarFiberLabel X (selfEqRankBarSimplex X k s) i j t)
      (selfEqRankFamily X k s i t) := by
  rw [mayOperatorBarFiberLabel_unary X (selfEqRankBarSimplex X k s) rfl i j t]
  refine labelAt_heq (selfEqDiscreteFixedSmash X) _ _ (x := PUnit.unit) ?_
  have h := congrFun (StableAdams.ConnectiveComplexKTheory.MayGamma.restriction_section_morMap
    (P := (selfEqDiscreteFixedSmash X).toKPermCat) (A := Fin 2) (a₀ := 0)
    ((constFam (selfEqDiscreteFixedSmash X).toKPermCat).morMap
      ((selfEqRankMonoidInclusion X k).morMap
        (KArrowCat.arr (selfEqRankParamChain X k s t) 0 i (Fin.zero_le i)))))
    ⟨Fin.succ (show Fin 1 from j), Fin.succ_ne_zero _⟩
  exact h

theorem contMap_heq_of_apply {T : Type} [TopologicalSpace T] {a b : ℕ} (e : a = b)
    (f : C(T, SM X a)) (g : C(T, SM X b)) (h : ∀ t, HEq (f t) (g t)) : HEq f g := by
  subst e
  exact heq_of_eq (ContinuousMap.ext fun t ↦ eq_of_heq (h t))

theorem selfEqRankBarSimplex_labelRank {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌)
    (i : Fin (q + 1))
    (j : Fin (ULift.down (mayOperatorBarTagAt X (selfEqRankBarSimplex X k s) i)).n) :
    mu (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG (mayOperatorBarGradeAt X (selfEqRankBarSimplex X k s) i))
      (mayOperatorBarFiberTarget X (selfEqRankBarSimplex X k s) i j) = k :=
  (mu_single' ⟨j.succ, Fin.succ_ne_zero j⟩).trans (selfEqRankBarSimplex_gradeAt X k s i j)

/-- **Fibre label family**: the label family of the bar simplex at the vertex `i` is the family
of self-equivalences `selfEqRankFamily X k s i`. -/
theorem selfEqRankBarSimplex_fiberLabel {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌)
    (i : Fin (q + 1))
    (j : Fin (ULift.down (mayOperatorBarTagAt X (selfEqRankBarSimplex X k s) i)).n) :
    HEq (selfEqRankFamily X k s i) (mayOperatorBarFiberLabel X (selfEqRankBarSimplex X k s) i j) :=
  contMap_heq_of_apply X (selfEqRankBarSimplex_labelRank X k s i j).symm _ _
    (fun t ↦ (selfEqRankBarSimplex_fiberLabel_apply X k s i j t).symm)

/-! ### Naturality and the family along the string -/

theorem selfEqRankBarSimplex_map {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (selfEqRankSing X k) _⦋q⦌) :
    (mayOperatorBar X).map θ.op (selfEqRankBarSimplex X k s) =
      selfEqRankBarSimplex X k ((selfEqRankSing X k).map θ.op s) :=
  by
  have h := (selfEqRankBarMap X k).naturality θ.op
  have h2 := congrArg (fun f ↦ (ConcreteCategory.hom f) s) h
  exact h2.symm

/-- At the initial vertex the family is constant at the identity. -/
theorem selfEqRankFamily_zero {q : ℕ} (s : (selfEqRankSing X k) _⦋q⦌) (t : simplexParameter q) :
    selfEqRankFamily X k s 0 t = 1 := by
  have h : homOfLE (Fin.zero_le (0 : Fin (q + 1))) = 𝟙 (0 : Fin (q + 1)) := Subsingleton.elim _ _
  change (show PUnit.{2} × SM X k from
    KArrowCat.arr (selfEqRankParamChain X k s t) 0 0 (Fin.zero_le 0)).2 = 1
  unfold KArrowCat.arr
  rw [h, (selfEqRankParamChain X k s t).map_id]
  rfl

/-! ### The Grothendieck arrow -/

variable [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

/-- **Any rank.** The fibre arrow of the bar simplex of `s` along `θ` is the power operator of
the single block `[k]` and the family of self-equivalences of `s` at the vertex `θ 0`. -/
theorem selfEqRankBarSimplex_fiberArrow {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (selfEqRankSing X k) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X (selfEqRankBarSimplex X k s) (θ.toOrderHom 0))).n) :
    HEq (mayOperatorBarFiberArrow X θ (selfEqRankBarSimplex X k s) j)
      (maySingularPowerOperatorOfSimplex X θ [k] (selfEqRankFamily X k s (θ.toOrderHom 0))) := by
  obtain ⟨l, hl⟩ := fibL_of_arrow_id
    (mayOperatorBarSkip X (selfEqRankBarSimplex X k s) (θ.toOrderHom 0))
    (selfEqRankBarSimplex_skip_arrow X k s (θ.toOrderHom 0)) j
  exact mayOperatorBarFiberArrow_singleBlock X θ (selfEqRankBarSimplex X k s) j l k hl
    (selfEqRankBarSimplex_grade X k s l) _
    (selfEqRankBarSimplex_fiberLabel X k s (θ.toOrderHom 0) j)

/-- **Positive rank `k = m + 1`, through the target chart.** The fibre of the Grothendieck arrow
of the bar simplex of `s` along `θ` is (as an arrow) the power operator of `[m + 1]` and the
family of self-equivalences of `s` at the vertex `θ 0`. -/
theorem selfEqRankGrothArrowAt_fiber {m r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (selfEqRankSing X (m + 1)) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X (selfEqRankBarSimplex X (m + 1) s)
      (θ.toOrderHom 0))).n) :
    Arrow.mk ((mayOperatorBarGrothArrowAt X θ (selfEqRankBarSimplex X (m + 1) s)).fiber j ≫
        (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map θ.op
          (selfEqRankBarSimplex X (m + 1) s))).X j).hom ≫
        (powerSlotSpectrumCotensorIso X r
          ((mayOperatorBarGrade X ((mayOperatorBar X).map θ.op
            (selfEqRankBarSimplex X (m + 1) s))).1 j.succ)).hom) =
      Arrow.mk (maySingularPowerOperatorOfSimplex X θ [m + 1]
        (selfEqRankFamily X (m + 1) s (θ.toOrderHom 0))) :=
  mayOperatorBarGrothArrowAt_fiber_unary X θ (selfEqRankBarSimplex X (m + 1) s)
    (selfEqRankBarSimplex_skip_arrow X (m + 1) s (θ.toOrderHom 0)) j m
    (selfEqRankBarSimplex_grade X (m + 1) s) _
    (selfEqRankBarSimplex_fiberLabel X (m + 1) s (θ.toOrderHom 0) j)

/-! ### Chains: the subdivision of the rank-`k` singular nerve -/

/-- The chain of the subdivision category of `mayOperatorBar X` of a chain of singular simplices of
the rank-`k` monoid category: the image under the functor induced by `selfEqRankBarMap`. -/
abbrev selfEqRankBarChain {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n) :
    ComposableArrows (simplexCategoryOf (mayOperatorBar X)) n :=
  c ⋙ simplexCategoryMap (selfEqRankBarMap X k)

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)] in
theorem selfEqRankBarChain_simplex {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n) (i : Fin (n + 1)) :
    nativeMayChainSimplex X (selfEqRankBarChain X k c) i =
      selfEqRankBarSimplex X k (q := (c.obj i).objDown.1.unop.len) (c.obj i).objDown.2 := rfl

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)] in
theorem selfEqRankBarChain_operator {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n) {i j : Fin (n + 1)}
    (f : i ⟶ j) :
    nativeMayChainOperator X (selfEqRankBarChain X k c) f = (c.map f).down.hom.unop := rfl

private theorem comp3_const {A B C D E : SSet.{1}} (f : A ⟶ B) (g : B ⟶ C) (i : C ⟶ D)
    (q : D ⟶ E) (b : E _⦋0⦌) (h : i ≫ q = SSet.const b) : (f ≫ g ≫ i) ≫ q = SSet.const b := by
  rw [Category.assoc, Category.assoc, h, SSet.comp_const, SSet.comp_const]

/-- The simplicial map on subdivisions: the nerve of the functor of simplex categories induced by
the inverse-pair embedding, followed by the peers' `nativeMaySubdivisionFibre` into the strict
fibre of the first projection over `pt 1`, and the inclusion of that fibre. -/
def selfEqRankBarSubdivisionChain :
    nerve (simplexCategoryOf (selfEqRankSing X k)) ⟶ nerve (simplexCategoryOf (mayOperatorBar X)) :=
  nerveMap (simplexCategoryMap (selfEqRankMonoidInversePairFunctor X k).singNerveMap) ≫
    nativeMaySubdivisionFibre X 1 ≫
      (CommaRect.Eb (mayOperatorBarFirstProjection X) (CoCart.pt 1)).ι

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)] in
theorem selfEqRankBarSubdivisionChain_app {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n) :
    (selfEqRankBarSubdivisionChain X k).app (op ⦋n⦌) c = selfEqRankBarChain X k c := rfl

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)] in
theorem selfEqRankBarSubdivisionChain_over :
    selfEqRankBarSubdivisionChain X k ≫ mayOperatorBarFirstProjection X =
      SSet.const (CommaRect.bv (CoCart.pt 1)) :=
  comp3_const _ _ _ _ _
    (ContrFiber.fib_ι_q (mayOperatorBarFirstProjection X) (CommaRect.bv (CoCart.pt 1)))

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)] in
/-- **Tag of the chain**: constant at the unary tag `pt 1`. -/
theorem selfEqRankBarChain_constantTag {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n) :
    selfEqRankBarChain X k c ⋙ firstTag (mayOperatorBarTag X) =
      (Functor.const _).obj (CoCart.pt 1) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (selfEqRankBarSubdivisionChain_over X k) (op ⦋n⦌)) c
  exact h.trans (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    change 𝟙 (CoCart.pt 1) = 𝟙 _ ≫ 𝟙 _
    exact (Category.comp_id _).symm))

/-- **Edges of the fibre chain of the family chain, positive rank `k = m + 1`.** For a chain `c`
of singular simplices of the rank-`(m + 1)` monoid category, the image under `fib1` of the edge
`i ⟶ j` of the fibre chain of its image chain in the native May bar is (as an arrow) the power
operator, along the simplicial operator of the edge, of `[m + 1]` and the family of
self-equivalences of the simplex `c_i`, followed by the inverse target chart. -/
theorem selfEqRankFibreChain_map (h : MayOperatorBarGrothLaws X) {m n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) n)
    (hb : selfEqRankBarChain X (m + 1) c ⋙ firstTag (mayOperatorBarTag X) =
      (Functor.const _).obj (CoCart.pt 1))
    {i j : Fin (n + 1)} (f : i ⟶ j)
    (l : Fin (ULift.down (mayOperatorBarTagAt X
      (selfEqRankBarSimplex X (m + 1) (q := (c.obj i).objDown.1.unop.len) (c.obj i).objDown.2)
      ((SimplexCategory.Hom.toOrderHom (a := ⦋(c.obj j).objDown.1.unop.len⦌)
        (b := ⦋(c.obj i).objDown.1.unop.len⦌) (c.map f).down.hom.unop) 0))).n) :
    HEq (Arrow.mk ((fib1 (C := CofSp)).map
        ((nativeMayFibreChain X h (selfEqRankBarChain X (m + 1) c) hb).map f)))
      (Arrow.mk (maySingularPowerOperatorOfSimplex X
          (r := (c.obj j).objDown.1.unop.len) (q := (c.obj i).objDown.1.unop.len)
          (c.map f).down.hom.unop [m + 1]
          (selfEqRankFamily X (m + 1) (q := (c.obj i).objDown.1.unop.len) (c.obj i).objDown.2
            ((SimplexCategory.Hom.toOrderHom (a := ⦋(c.obj j).objDown.1.unop.len⦌)
              (b := ⦋(c.obj i).objDown.1.unop.len⦌) (c.map f).down.hom.unop) 0)) ≫
        eqToHom (congrArg (fun n ↦ asCofSpectrum
          (ptCotensor (Δ[(c.obj j).objDown.1.unop.len] : SSet.{0})
            (maySingularPower (smallPointed X) n)))
          (mayOperatorBarFaceGrade_unary X
            (nativeMayChainOperator X (selfEqRankBarChain X (m + 1) c) f)
            (nativeMayChainSimplex X (selfEqRankBarChain X (m + 1) c) i)
            (mayOperatorBarSkip_of_constantTag X (selfEqRankBarChain X (m + 1) c) hb f) l (m + 1)
            (selfEqRankBarSimplex_grade X (m + 1) (q := (c.obj i).objDown.1.unop.len)
              (c.obj i).objDown.2))) ≫
        (powerSlotSpectrumCotensorIso X (c.obj j).objDown.1.unop.len
          ((mayOperatorBarGrade X ((mayOperatorBar X).map
            (nativeMayChainOperator X (selfEqRankBarChain X (m + 1) c) f).op
            (nativeMayChainSimplex X (selfEqRankBarChain X (m + 1) c) i))).1 l.succ)).inv ≫
        (sgl (mayOperatorBarTuple X ((mayOperatorBar X).map
            (nativeMayChainOperator X (selfEqRankBarChain X (m + 1) c) f).op
            (nativeMayChainSimplex X (selfEqRankBarChain X (m + 1) c) i))).X l).inv)) :=
  nativeMayFibreChain_map_unaryOperator X h (selfEqRankBarChain X (m + 1) c) hb f l m
    (selfEqRankBarSimplex_grade X (m + 1) (q := (c.obj i).objDown.1.unop.len)
      (c.obj i).objDown.2) _
    (selfEqRankBarSimplex_fiberLabel X (m + 1) (q := (c.obj i).objDown.1.unop.len)
      (c.obj i).objDown.2 _ l)

/-- **Edges of the fibre chain of the family chain, any rank (also `k = 0`).** The component is
the fibre of the Grothendieck arrow at the bar simplex of `c_i`, whose fibre arrow is the power
operator of `[k]` and the family of self-equivalences of `c_i`. -/
theorem selfEqRankFibreChain_map_anyRank (h : MayOperatorBarGrothLaws X) {n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n)
    (hb : selfEqRankBarChain X k c ⋙ firstTag (mayOperatorBarTag X) =
      (Functor.const _).obj (CoCart.pt 1))
    {i j : Fin (n + 1)} (f : i ⟶ j)
    (l : Fin (ULift.down (mayOperatorBarTagAt X
      (selfEqRankBarSimplex X k (q := (c.obj i).objDown.1.unop.len) (c.obj i).objDown.2)
      ((SimplexCategory.Hom.toOrderHom (a := ⦋(c.obj j).objDown.1.unop.len⦌)
        (b := ⦋(c.obj i).objDown.1.unop.len⦌) (c.map f).down.hom.unop) 0))).n) :
    HEq (Arrow.mk ((fib1 (C := CofSp)).map
        ((nativeMayFibreChain X h (selfEqRankBarChain X k c) hb).map f)))
      (Arrow.mk ((mayOperatorBarGrothArrowAt X
        (r := (c.obj j).objDown.1.unop.len) (q := (c.obj i).objDown.1.unop.len)
        (c.map f).down.hom.unop
        (selfEqRankBarSimplex X k (q := (c.obj i).objDown.1.unop.len)
          (c.obj i).objDown.2)).fiber l)) ∧
    HEq (mayOperatorBarFiberArrow X
        (r := (c.obj j).objDown.1.unop.len) (q := (c.obj i).objDown.1.unop.len)
        (c.map f).down.hom.unop
        (selfEqRankBarSimplex X k (q := (c.obj i).objDown.1.unop.len) (c.obj i).objDown.2) l)
      (maySingularPowerOperatorOfSimplex X
        (r := (c.obj j).objDown.1.unop.len) (q := (c.obj i).objDown.1.unop.len)
        (c.map f).down.hom.unop [k]
        (selfEqRankFamily X k (q := (c.obj i).objDown.1.unop.len) (c.obj i).objDown.2
          ((SimplexCategory.Hom.toOrderHom (a := ⦋(c.obj j).objDown.1.unop.len⦌)
            (b := ⦋(c.obj i).objDown.1.unop.len⦌) (c.map f).down.hom.unop) 0))) :=
  ⟨nativeMayFibreChain_map_component X h (selfEqRankBarChain X k c) hb f l,
    selfEqRankBarSimplex_fiberArrow X k (r := (c.obj j).objDown.1.unop.len)
      (q := (c.obj i).objDown.1.unop.len) (c.map f).down.hom.unop (c.obj i).objDown.2 l⟩

/-! ### The peers' simplices and chains (`X = singularLocalTwoSphere p`) -/

section Peers

variable (p : ℕ) [Fact p.Prime]

/-- The peers' rank-`k` embedding `selfEqRankMonoidInversePairGrade p k` has, as underlying
simplex of the unary inverse-pair labels, the simplex whose image under the unary vertex-fibre
inclusion `OpRec.ιF _ (pt 1)` is `selfEqRankBarSimplex`. -/
theorem selfEqRankMonoidInversePairGrade_barSimplex (K : SimplexCategoryᵒᵖ)
    (s : (selfEqRankSing (singularLocalTwoSphere p) k).obj K) :
    (OpRec.ιF (OpRec.ofFunctor (rectifiedTotalDiagram
        (inversePairLabelMay (singularLocalTwoSphere p)))) (CoCart.pt 1)).app K
      ((selfEqRankMonoidInversePairGrade p k).app K s).val =
    (selfEqRankBarMap (singularLocalTwoSphere p) k).app K s := rfl

/-- The peers' exact source chain: `originalMaySubdivisionGradeChain p k` on the image of
`selfEqRankBarSubdivisionInclude p k` is the image chain `selfEqRankBarChain`. -/
theorem originalMaySubdivisionGradeChain_selfEqRank {n : ℕ}
    (c : (selfEqRankBarSubdivision p k) _⦋n⦌) :
    (originalMaySubdivisionGradeChain p k).app (op ⦋n⦌)
        ((selfEqRankBarSubdivisionInclude p k).app (op ⦋n⦌) c) =
      selfEqRankBarChain (singularLocalTwoSphere p) k c := rfl

theorem selfEqRankBarSubdivisionInclude_gradeChain :
    selfEqRankBarSubdivisionInclude p k ≫ originalMaySubdivisionGradeChain p k =
      selfEqRankBarSubdivisionChain (singularLocalTwoSphere p) k := rfl

end Peers

end StableAdams.EvenPicardSpectrum.MayRectification
