module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.BaseChange
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.FiberComparison
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibrewise detection of weak equivalences and homotopy cartesian squares

* `isWeakEquivalence_fibreMap` / `isWeakEquivalence_of_fibreMap`: a map `φ` over `B` between
  Kan fibrations is a weak equivalence iff its map of fibres over every vertex of `B` is (empty
  fibres included);
* `isHomotopyCartesian_iff_fibres`: a strict square, viewed as a map of vertical arrows
  `(X → B) ⟶ (X' → B')`, is homotopy cartesian (convention `ProperModelDerivedPullback.sSetFact`) iff the induced map
  of derived fibres `hofib_b(X → B) ⟶ hofib_{f b}(X' → B')` (the convention's own
  `hPullbackMap` of derived fibres `ProperModelDerivedPullback.sSetHFiber`) is a weak equivalence for every vertex `b`
  of the source base.
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial MorphismProperty

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open SSet SSet.modelCategoryQuillen KanQuillen

variable {E E' B : SSet.{u}}

/-- The fibre over a vertex is a pullback along the vertex. -/
lemma isPullback_fibre (p : E ⟶ B) (y : B _⦋0⦌) :
    IsPullback (fibre p y).ι (stdSimplex.isTerminalObj₀.from _) p (SSet.const y) := by
  have w : (fibre p y).ι ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const y := by
    rw [fibre_ι_comp, comp_const]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => liftFibre y s.fst (by rw [s.condition, comp_const])) (fun s => liftFibre_ι _ _ _)
    (fun s => stdSimplex.isTerminalObj₀.hom_ext _ _) (fun s m hm _ => ?_)⟩⟩
  rw [← cancel_mono (fibre p y).ι, liftFibre_ι]
  exact hm

/-- The map of fibres over `y` induced by a map `φ` over `B`. -/
def fibreMap {p : E ⟶ B} {p' : E' ⟶ B} (φ : E ⟶ E') (hφ : φ ≫ p' = p) (y : B _⦋0⦌) :
    (fibre p y : SSet.{u}) ⟶ (fibre p' y : SSet.{u}) :=
  liftFibre y ((fibre p y).ι ≫ φ) (by rw [Category.assoc, hφ, fibre_ι_comp])

@[reassoc (attr := simp)]
lemma fibreMap_ι {p : E ⟶ B} {p' : E' ⟶ B} (φ : E ⟶ E') (hφ : φ ≫ p' = p) (y : B _⦋0⦌) :
    fibreMap φ hφ y ≫ (fibre p' y).ι = (fibre p y).ι ≫ φ := rfl

/-- Lifting properties of a map over `B` pass to its fibre maps. -/
lemma hasLiftingProperty_fibreMap {p : E ⟶ B} {p' : E' ⟶ B} (φ : E ⟶ E')
    (hφ : φ ≫ p' = p) (y : B _⦋0⦌) {A A' : SSet.{u}} (j : A ⟶ A') [HasLiftingProperty j φ] :
    HasLiftingProperty j (fibreMap φ hφ y) := by
  refine ⟨fun {t b} sq => ?_⟩
  have sq' : CommSq (t ≫ (fibre p y).ι) j φ (b ≫ (fibre p' y).ι) :=
    ⟨by rw [Category.assoc, ← fibreMap_ι φ hφ y, ← Category.assoc, sq.w, Category.assoc]⟩
  have hl' : sq'.lift ≫ φ ≫ p' = SSet.const y := by
    rw [← Category.assoc, sq'.fac_right, Category.assoc, fibre_ι_comp, comp_const]
  have hl : sq'.lift ≫ p = SSet.const y := (congrArg (sq'.lift ≫ ·) hφ).symm.trans hl'
  exact ⟨⟨{ l := liftFibre y sq'.lift hl
            fac_left := by
              rw [← cancel_mono (fibre p y).ι, Category.assoc, liftFibre_ι, sq'.fac_left]
            fac_right := by
              rw [← cancel_mono (fibre p' y).ι, Category.assoc, fibreMap_ι, ← Category.assoc,
                liftFibre_ι, sq'.fac_right] }⟩⟩

/-- **Fibres of a weak map over `B` between Kan fibrations are weakly equivalent.** -/
theorem isWeakEquivalence_fibreMap {p : E ⟶ B} {p' : E' ⟶ B} [Fibration p] [Fibration p']
    (φ : E ⟶ E') (hφ : φ ≫ p' = p) (hw : SSetW.IsWeakEquivalence φ) (y : B _⦋0⦌) :
    SSetW.IsWeakEquivalence (fibreMap φ hφ y) := by
  have sq' := isPullback_fibre p' y
  rw [← Category.comp_id (SSet.const y)] at sq'
  exact isWeakEquivalence_of_fibre_squares p p' φ (𝟙 B) (by rw [hφ, Category.comp_id]) hw
    (SSetW.isWeakEquivalence_id B) (SSet.const y) (isPullback_fibre p y) sq' (fibreMap φ hφ y)
    (fibreMap_ι φ hφ y) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- **A map over `B` between Kan fibrations which is a weak equivalence on the fibre over every
vertex is a weak equivalence.** -/
theorem isWeakEquivalence_of_fibreMap {p : E ⟶ B} {p' : E' ⟶ B} [Fibration p] [Fibration p']
    (φ : E ⟶ E') (hφ : φ ≫ p' = p) (h : ∀ y, SSetW.IsWeakEquivalence (fibreMap φ hφ y)) :
    SSetW.IsWeakEquivalence φ := by
  let F := (functorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u})).factorizationData φ
  have : Fibration F.p := (modelCategoryQuillen.fibration_iff _).2 F.hp
  have hiw : SSetW.IsWeakEquivalence F.i := anodyneExtensions_le_weakEquivalences _ F.hi
  have : Fibration (F.p ≫ p') := inferInstance
  have hi : F.i ≫ (F.p ≫ p') = p := by rw [← Category.assoc, F.fac, hφ]
  have hq : F.p ≫ p' = F.p ≫ p' := rfl
  have hqI : I.rlp F.p := by
    refine rlp_I_of_fibres F.p fun n t e ht => ?_
    let y := p'.app _ e
    have ht' : t ≫ (F.p ≫ p') = SSet.const y := by
      rw [← Category.assoc, ht, const_comp]
    have hy : (SSet.const y : E' ⟶ B).app _ e = y := by
      change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
      rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌), op_id, CategoryTheory.Functor.map_id_apply]
    have he : e ∈ (fibre p' y).obj _ := by rw [mem_fibre_iff, hy]
    let e₀ : (fibre p' y : SSet.{u}) _⦋0⦌ := ⟨e, he⟩
    have hyw : SSetW.IsWeakEquivalence (fibreMap F.p hq y) := by
      have hcomp : fibreMap F.i hi y ≫ fibreMap F.p hq y = fibreMap φ hφ y := by
        rw [← cancel_mono (fibre p' y).ι, Category.assoc, fibreMap_ι, fibreMap_ι_assoc,
          fibreMap_ι, F.fac]
      exact SSetW.IsWeakEquivalence.of_comp_right (isWeakEquivalence_fibreMap F.i hi hiw y)
        (hcomp ▸ h y)
    have hyJ : J.rlp (fibreMap F.p hq y) := by
      intro _ _ j hj
      have : HasLiftingProperty j F.p := (modelCategoryQuillen.fibration_iff F.p).1 inferInstance _ hj
      exact hasLiftingProperty_fibreMap F.p hq y j
    have hyI : I.rlp (fibreMap F.p hq y) := rlp_I_of_rlp_J _ hyJ hyw
    have := hyI _ (boundary_ι_mem_I n)
    have sq : CommSq (liftFibre y t ht') (∂Δ[n]).ι (fibreMap F.p hq y) (SSet.const e₀) :=
      ⟨by rw [← cancel_mono (fibre p' y).ι, Category.assoc, fibreMap_ι, liftFibre_ι_assoc, ht,
        Category.assoc, const_comp, comp_const]; rfl⟩
    refine ⟨sq.lift ≫ (fibre (F.p ≫ p') y).ι, ?_, ?_⟩
    · rw [sq.fac_left_assoc, liftFibre_ι]
    · rw [Category.assoc, ← fibreMap_ι F.p hq y, ← Category.assoc, sq.fac_right, const_comp]
      rfl
  rw [← F.fac]
  exact hiw.comp (rlp_I_le_weakEquivalences _ hqI)

/-! ### Homotopy cartesian squares are detected on derived fibres -/

section HC

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

attribute [local instance] KanQuillen.modelCategory

variable {X X' B' : SSet.{u}} (p : X ⟶ B) (q : X' ⟶ B') (α : X ⟶ X') (f : B ⟶ B')
  (w : p ≫ f = α ≫ q)

lemma const_comp_eq (b : B _⦋0⦌) :
    (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B) ≫ f = 𝟙 _ ≫ SSet.const (f.app _ b) := by
  rw [const_comp, Category.id_comp]

/-- **The induced map of derived fibres** `hofib_b(X → B) ⟶ hofib_{f b}(X' → B')`, the
convention's map of homotopy pullbacks of `Δ[0] → B ← X` and `Δ[0] → B' ← X'`. -/
noncomputable def derivedFibreMap (b : B _⦋0⦌) :
    sSetHFiber p (SSet.const b) ⟶ sSetHFiber q (SSet.const (f.app _ b)) :=
  hPullbackMap sSetFact (SSet.const b) p (SSet.const (f.app _ b)) q (𝟙 _) α f
    (const_comp_eq f b) w

lemma fibration_fibRepP {Y Z : SSet.{u}} (g : Y ⟶ Z) : Fibration (fibRepP sSetFact g) :=
  (HomotopicalAlgebra.fibration_iff _).2 (ProperModelDerivedPullback.fibration_fibRepP sSetFact g)

lemma isWeakEquivalence_fibRepI {Y Z : SSet.{u}} (g : Y ⟶ Z) :
    SSetW.IsWeakEquivalence (fibRepI sSetFact g) :=
  (trivialCofibration_fibRepI sSetFact g).2

/-- **Derived-fibre criterion**. A strict square, viewed as a map of vertical
arrows `(p : X → B) ⟶ (q : X' → B')` over `f : B → B'`, is homotopy cartesian iff the induced
map of derived fibres is a weak equivalence over every vertex `b` of the source base. -/
theorem isHomotopyCartesian_iff_fibres :
    IsHomotopyCartesian sSetFact f q p α w ↔
      ∀ b : B _⦋0⦌, SSetW.IsWeakEquivalence (derivedFibreMap p q α f w b) := by
  have := fibration_fibRepP p
  have := fibration_fibRepP q
  let φB : CategoryTheory.Arrow.mk p ⟶ CategoryTheory.Arrow.mk q :=
    CategoryTheory.Arrow.homMk α f w.symm
  let mZ := sSetFact.mapZ φB
  have hi : fibRepI sSetFact p ≫ mZ = α ≫ fibRepI sSetFact q := sSetFact.i_mapZ φB
  have hp : mZ ≫ fibRepP sSetFact q = fibRepP sSetFact p ≫ f := sSetFact.mapZ_p φB
  let L : fibRep sSetFact p ⟶ pullback f (fibRepP sSetFact q) :=
    pullback.lift (fibRepP sSetFact p) mZ hp.symm
  have hL : L ≫ pullback.fst _ _ = fibRepP sSetFact p := pullback.lift_fst _ _ _
  have hfst : Fibration (pullback.fst f (fibRepP sSetFact q)) :=
    (modelCategoryQuillen.fibration_iff _).2 (J.rlp.pullback_fst _ _
      ((modelCategoryQuillen.fibration_iff _).1 inferInstance))
  have hcomp : comparison sSetFact f q p α w = fibRepI sSetFact p ≫ L := by
    apply pullback.hom_ext
    · rw [comparison_fst, Category.assoc, hL, fibRep_fac]
    · rw [comparison_snd, Category.assoc, pullback.lift_snd, hi]
  have key : ∀ b : B _⦋0⦌, SSetW.IsWeakEquivalence (fibreMap L hL b) ↔
      SSetW.IsWeakEquivalence (derivedFibreMap p q α f w b) := by
    intro b
    have A := isPullback_fibre (pullback.fst f (fibRepP sSetFact q)) b
    have big := IsPullback.paste_horiz A (IsPullback.of_hasPullback f (fibRepP sSetFact q)).flip
    rw [const_comp] at big
    let e₁ := (isPullback_fibre (fibRepP sSetFact p) b).flip.isoPullback
    let e₂ := big.flip.isoPullback
    have he : fibreMap L hL b ≫ e₂.hom = e₁.hom ≫ derivedFibreMap p q α f w b := by
      apply pullback.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, IsPullback.isoPullback_hom_snd, fibreMap_ι_assoc, pullback.lift_snd]
        rw [Category.assoc, derivedFibreMap, hPullbackMap_snd, ← Category.assoc,
          IsPullback.isoPullback_hom_snd]
    constructor
    · intro h
      have h2 : SSetW.IsWeakEquivalence (e₁.hom ≫ derivedFibreMap p q α f w b) := by
        rw [← he]; exact h.comp (SSetW.isWeakEquivalence_of_isIso _)
      have : derivedFibreMap p q α f w b = e₁.inv ≫ (e₁.hom ≫ derivedFibreMap p q α f w b) := by
        simp
      rw [this]
      exact (SSetW.isWeakEquivalence_of_isIso _).comp h2
    · intro h
      have h2 : SSetW.IsWeakEquivalence (fibreMap L hL b ≫ e₂.hom) := by
        rw [he]; exact (SSetW.isWeakEquivalence_of_isIso _).comp h
      have : fibreMap L hL b = (fibreMap L hL b ≫ e₂.hom) ≫ e₂.inv := by simp
      rw [this]
      exact h2.comp (SSetW.isWeakEquivalence_of_isIso _)
  rw [sSetIsHomotopyCartesian_iff]
  change SSetW.IsWeakEquivalence (comparison sSetFact f q p α w) ↔ _
  rw [hcomp]
  constructor
  · intro h b
    have hLw : SSetW.IsWeakEquivalence L :=
      SSetW.IsWeakEquivalence.of_comp_right (isWeakEquivalence_fibRepI p) h
    exact (key b).1 (isWeakEquivalence_fibreMap L hL hLw b)
  · intro h
    exact (isWeakEquivalence_fibRepI p).comp
      (isWeakEquivalence_of_fibreMap L hL fun b => (key b).2 (h b))

end HC

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
