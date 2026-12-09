module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The calculus of sharp maps of simplicial sets

For sharp maps `StrictSequentialSpectrumModel.IsSharp`
and homotopy cartesian squares
`ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact`:

* `IsSharp.of_isPullback`: sharp maps are stable under arbitrary base change;
* `isSharp_of_kanFibration`: every Kan fibration is sharp;
* `isHomotopyCartesian_of_isPullback_of_isSharp`: every strict base-change square (any
  `IsPullback` square) of a sharp map is homotopy cartesian;
* `weak_baseChange_of_isSharp`: a weak equivalence `X → X'` over `B` between sharp maps has all
  base changes weak;
* `IsSharp.whiskerRight`: `p × 1_K` is sharp;
* `isHomotopyCartesian_iff_of_isSharp`: for a square whose right vertical map is sharp,
  homotopy-cartesianness is equivalent to weakness of its actual comparison to the strict
  pullback.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel SSet.modelCategoryQuillen

attribute [local instance] KanQuillen.modelCategory

lemma W_of_iso_arrow {A B A' B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'} (eA : A ≅ A')
    (eB : B ≅ B') (h : f ≫ eB.hom = eA.hom ≫ g) :
    weakEquivalences SSet.{u} f ↔ weakEquivalences SSet.{u} g :=
  (weakEquivalences SSet.{u}).arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk eA eB h.symm)

lemma fib_snd {X B A : SSet.{u}} (q : X ⟶ B) (a : A ⟶ B) (hq : fibrations SSet.{u} q) :
    fibrations SSet.{u} (pullback.snd q a) :=
  (fibrations SSet.{u}).of_isPullback (IsPullback.of_hasPullback q a) hq

lemma fib_fst {X B A : SSet.{u}} (q : X ⟶ B) (a : A ⟶ B) (ha : fibrations SSet.{u} a) :
    fibrations SSet.{u} (pullback.fst q a) :=
  (fibrations SSet.{u}).of_isPullback (IsPullback.of_hasPullback q a).flip ha

/-- The square `X ×_B A → X ×_B A'` over `u : A → A'` is a pullback. -/
lemma isPullback_sharpMap {X B A A' : SSet.{u}} (p : X ⟶ B) (a : A ⟶ B) (a' : A' ⟶ B)
    (u : A ⟶ A') (hu : u ≫ a' = a) :
    IsPullback (sharpMap p a a' u hu) (pullback.snd p a) (pullback.snd p a') u := by
  have outer : IsPullback (sharpMap p a a' u hu ≫ pullback.fst p a') (pullback.snd p a) p
      (u ≫ a') := by
    rw [sharpMap_fst, hu]; exact IsPullback.of_hasPullback p a
  exact IsPullback.of_right outer (sharpMap_snd p a a' u hu) (IsPullback.of_hasPullback p a')

/-- **Every Kan fibration is sharp** (right properness). -/
theorem isSharp_of_kanFibration {X B : SSet.{u}} (p : X ⟶ B) (hp : J.{u}.rlp p) : IsSharp p := by
  intro A A' a a' u hu hw
  have : Fibration (pullback.snd p a') := (HomotopicalAlgebra.fibration_iff _).2
    (fib_snd p a' (by rw [fibrations_eq]; exact hp))
  have : WeakEquivalence u := (HomotopicalAlgebra.weakEquivalence_iff u).2 hw
  exact (HomotopicalAlgebra.weakEquivalence_iff _).1
    (ProperModelDerivedPullback.IsRightProper.weakEquivalence_of_isPullback (isPullback_sharpMap p a a' u hu).flip)

/-- **Sharp maps are stable under arbitrary base change**: in a pullback square
`P → X`, `p' : P → B'`, `p : X → B`, `b : B' → B`, if `p` is sharp so is `p'`. -/
theorem IsSharp.of_isPullback {P X B' B : SSet.{u}} {t : P ⟶ X} {p' : P ⟶ B'} {p : X ⟶ B}
    {b : B' ⟶ B} (h : IsPullback t p' p b) (hp : IsSharp p) : IsSharp p' := by
  intro A A' a a' u hu hw
  have hA : IsPullback (pullback.fst p' a ≫ t) (pullback.snd p' a) p (a ≫ b) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback p' a) h
  have hA' : IsPullback (pullback.fst p' a' ≫ t) (pullback.snd p' a') p (a' ≫ b) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback p' a') h
  have hu' : u ≫ a' ≫ b = a ≫ b := by rw [← Category.assoc, hu]
  refine (W_of_iso_arrow hA.isoPullback hA'.isoPullback ?_).2 (hp _ _ u hu' hw)
  apply pullback.hom_ext
  · simp only [sharpMap, pullback.map, Category.assoc, Category.comp_id]
    erw [IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      IsPullback.isoPullback_hom_fst]
  · simp only [sharpMap, pullback.map, Category.assoc, Category.comp_id]
    erw [IsPullback.isoPullback_hom_snd, pullback.lift_snd, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd_assoc]

/-- The comparison `X ×_B A → F ×_B A` along `j : X → F`, for `p = j ≫ q`. -/
noncomputable def cmp {X F B A : SSet.{u}} (j : X ⟶ F) (q : F ⟶ B) (p : X ⟶ B)
    (hp : j ≫ q = p) (a : A ⟶ B) : pullback p a ⟶ pullback q a :=
  pullback.map p a q a j (𝟙 A) (𝟙 B) (by simp [hp]) (by simp)

@[reassoc (attr := simp)]
lemma cmp_fst {X F B A : SSet.{u}} (j : X ⟶ F) (q : F ⟶ B) (p : X ⟶ B) (hp : j ≫ q = p)
    (a : A ⟶ B) : cmp j q p hp a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma cmp_snd {X F B A : SSet.{u}} (j : X ⟶ F) (q : F ⟶ B) (p : X ⟶ B) (hp : j ≫ q = p)
    (a : A ⟶ B) : cmp j q p hp a ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [cmp, pullback.lift_snd, Category.comp_id]

/-- `cmp` is the base change of `j` along `F ×_B A → F`. -/
lemma isPullback_cmp {X F B A : SSet.{u}} (j : X ⟶ F) (q : F ⟶ B) (p : X ⟶ B)
    (hp : j ≫ q = p) (a : A ⟶ B) :
    IsPullback (pullback.fst p a) (cmp j q p hp a) j (pullback.fst q a) := by
  have outer : IsPullback (cmp j q p hp a ≫ pullback.snd q a) (pullback.fst p a) a (j ≫ q) := by
    rw [cmp_snd, hp]; exact (IsPullback.of_hasPullback p a).flip
  exact (IsPullback.of_right outer (cmp_fst j q p hp a) (IsPullback.of_hasPullback q a).flip).flip

lemma cmp_weak_of_fib {X F B A : SSet.{u}} (j : X ⟶ F) (q : F ⟶ B) (p : X ⟶ B)
    (hp : j ≫ q = p) (a : A ⟶ B) (hj : weakEquivalences SSet.{u} j)
    (ha : fibrations SSet.{u} a) : weakEquivalences SSet.{u} (cmp j q p hp a) := by
  have : Fibration (pullback.fst q a) := (HomotopicalAlgebra.fibration_iff _).2 (fib_fst q a ha)
  have : WeakEquivalence j := (HomotopicalAlgebra.weakEquivalence_iff j).2 hj
  exact (HomotopicalAlgebra.weakEquivalence_iff _).1
    (ProperModelDerivedPullback.IsRightProper.weakEquivalence_of_isPullback (isPullback_cmp j q p hp a))

lemma cmp_sharpMap {X F B A A' : SSet.{u}} (j : X ⟶ F) (q : F ⟶ B) (p : X ⟶ B)
    (hp : j ≫ q = p) (a : A ⟶ B) (a' : A' ⟶ B) (u : A ⟶ A') (hu : u ≫ a' = a) :
    cmp j q p hp a ≫ sharpMap q a a' u hu = sharpMap p a a' u hu ≫ cmp j q p hp a' := by
  apply pullback.hom_ext <;> simp

/-- For a sharp `p = j ≫ q` with `j` weak and `q` a Kan fibration, every `cmp` is weak. -/
lemma cmp_weak_of_isSharp {X F B A : SSet.{u}} (j : X ⟶ F) (q : F ⟶ B) (p : X ⟶ B)
    (hp : j ≫ q = p) (hj : weakEquivalences SSet.{u} j) (hq : J.{u}.rlp q) (hs : IsSharp p)
    (a : A ⟶ B) : weakEquivalences SSet.{u} (cmp j q p hp a) := by
  have hi : weakEquivalences SSet.{u} (fibRepI sSetFact a) :=
    (trivialCofibration_fibRepI sSetFact a).2
  have ha₂ : fibrations SSet.{u} (fibRepP sSetFact a) := fibration_fibRepP sSetFact a
  have hia := fibRep_fac sSetFact a
  have h1 := hs a _ _ hia hi
  have h2 := isSharp_of_kanFibration q hq a _ _ hia hi
  have h3 := cmp_weak_of_fib j q p hp _ hj ha₂
  have h4 : weakEquivalences SSet.{u} (cmp j q p hp a ≫ sharpMap q a _ _ hia) := by
    rw [cmp_sharpMap]; exact (weakEquivalences SSet.{u}).comp_mem _ _ h1 h3
  exact (weakEquivalences SSet.{u}).of_postcomp _ _ h2 h4

/-! ### Homotopy cartesian squares -/

lemma fibRepP_rlp {X B : SSet.{u}} (p : X ⟶ B) : J.{u}.rlp (fibRepP sSetFact p) := by
  have := fibration_fibRepP sSetFact p
  rwa [fibrations_eq] at this

lemma fibRepI_weak {X B : SSet.{u}} (p : X ⟶ B) : weakEquivalences SSet.{u} (fibRepI sSetFact p) :=
  (trivialCofibration_fibRepI sSetFact p).2

/-- The homotopy-cartesian comparison of a square, factored through the strict pullback. -/
lemma comparison_eq {P A X B : SSet.{u}} (a : A ⟶ B) (p : X ⟶ B) (pa : P ⟶ A) (pb : P ⟶ X)
    (w : pa ≫ a = pb ≫ p) :
    comparison sSetFact a p pa pb w =
      pullback.lift pb pa w.symm ≫
        cmp (fibRepI sSetFact p) (fibRepP sSetFact p) p (fibRep_fac sSetFact p) a ≫
          (pullbackSymmetry (fibRepP sSetFact p) a).hom := by
  apply pullback.hom_ext
  · simp only [comparison_fst, Category.assoc, pullbackSymmetry_hom_comp_fst, cmp_snd]
    erw [pullback.lift_snd]
  · simp only [comparison_snd, Category.assoc, pullbackSymmetry_hom_comp_snd, cmp_fst]
    erw [pullback.lift_fst_assoc]

/-- **Homotopy-cartesianness against a sharp map is weakness of the actual comparison to the
strict pullback.** For any commutative square `pb : P → X`, `pa : P → A` over `a : A → B`,
`p : X → B` with `p` sharp, the square is homotopy cartesian iff `P → X ×_B A` is weak. -/
theorem isHomotopyCartesian_iff_of_isSharp {P A X B : SSet.{u}} (a : A ⟶ B) (p : X ⟶ B)
    (pa : P ⟶ A) (pb : P ⟶ X) (w : pa ≫ a = pb ≫ p) (hp : IsSharp p) :
    IsHomotopyCartesian sSetFact a p pa pb w ↔
      weakEquivalences SSet.{u} (pullback.lift pb pa w.symm) := by
  have hc := cmp_weak_of_isSharp _ _ p (fibRep_fac sSetFact p) (fibRepI_weak p) (fibRepP_rlp p)
    hp a
  have hrest : weakEquivalences SSet.{u}
      (cmp (fibRepI sSetFact p) (fibRepP sSetFact p) p (fibRep_fac sSetFact p) a ≫
        (pullbackSymmetry (fibRepP sSetFact p) a).hom) :=
    (weakEquivalences SSet.{u}).comp_mem _ _ hc ((weakEquivalences SSet.{u}).of_isIso _)
  unfold IsHomotopyCartesian
  rw [comparison_eq]
  constructor
  · intro h; exact (weakEquivalences SSet.{u}).of_postcomp _ _ hrest h
  · intro h; exact (weakEquivalences SSet.{u}).comp_mem _ _ h hrest

/-- Every strict base-change square (any `IsPullback` square) of a sharp map is homotopy
cartesian. -/
theorem isHomotopyCartesian_of_isPullback_of_isSharp {P A X B : SSet.{u}} {a : A ⟶ B}
    {p : X ⟶ B} {pa : P ⟶ A} {pb : P ⟶ X} (h : IsPullback pb pa p a) (hp : IsSharp p) :
    IsHomotopyCartesian sSetFact a p pa pb h.w.symm := by
  rw [isHomotopyCartesian_iff_of_isSharp a p pa pb _ hp]
  have : pullback.lift pb pa h.w.symm.symm = h.isoPullback.hom := by
    apply pullback.hom_ext
    · erw [pullback.lift_fst]
    · erw [pullback.lift_snd]
  rw [this]; exact (weakEquivalences SSet.{u}).of_isIso _

/-- **A weak map between sharp maps over `B` has all base changes weak.** -/
theorem weak_baseChange_of_isSharp {X X' B A : SSet.{u}} (p : X ⟶ B) (p' : X' ⟶ B) (w : X ⟶ X')
    (hw : w ≫ p' = p) (hW : weakEquivalences SSet.{u} w) (hp : IsSharp p) (hp' : IsSharp p')
    (a : A ⟶ B) :
    weakEquivalences SSet.{u} (pullback.map p a p' a w (𝟙 A) (𝟙 B) (by simp [hw]) (by simp)) := by
  have hjq := fibRep_fac sSetFact p'
  have hp1 : (w ≫ fibRepI sSetFact p') ≫ fibRepP sSetFact p' = p := by
    rw [Category.assoc, hjq, hw]
  have c1 := cmp_weak_of_isSharp _ _ p' hjq (fibRepI_weak p') (fibRepP_rlp p') hp' a
  have c2 := cmp_weak_of_isSharp _ _ p hp1
    ((weakEquivalences SSet.{u}).comp_mem _ _ hW (fibRepI_weak p')) (fibRepP_rlp p') hp a
  have e : cmp _ _ p hp1 a = pullback.map p a p' a w (𝟙 A) (𝟙 B) (by simp [hw]) (by simp) ≫
      cmp _ _ p' hjq a := by
    apply pullback.hom_ext
    · simp only [cmp_fst, Category.assoc]
      erw [pullback.lift_fst_assoc]
      simp
    · simp only [cmp_snd, Category.assoc]
      erw [pullback.lift_snd]
      simp
  rw [e] at c2
  exact (weakEquivalences SSet.{u}).of_postcomp _ _ c1 c2

/-- **Products of a sharp map with an identity are sharp.** -/
theorem IsSharp.whiskerRight {X B : SSet.{u}} {p : X ⟶ B} (hp : IsSharp p) (K : SSet.{u}) :
    IsSharp (p ▷ K) :=
  IsSharp.of_isPullback (PointedSimplicialSetModel.isPullback_whiskerRight_fst p K).flip hp

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp
