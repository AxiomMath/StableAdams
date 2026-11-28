module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.FiniteProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Specialness of the componentwise `p`-localization and its transfer

* `fullSeg`, `fullSeg_emb`, `weq_fiberSegal_iff`: the fiber Segal maps of a Γ-space with rigid sections are weak iff
  the full-section Segal maps `E_I^𝐧(𝐧) → ∏ᵢ E_{pᵢ I}^𝟏(𝟏)` of its rigid diagram are;
* `weq_SR_map`, `weq_SR_pair`, `weq_SR_piCmp`: `Sing |·|` preserves weak equivalences and finite products;
* **`weq_fiberSegal_componentwisePLocalization`**, `segalWeak_componentwisePLocalization`: if a
  Γ-space with rigid sections satisfies the Segal condition, so does its componentwise
  `p`-localization `componentwisePLocalization` (`weq_pUPair`, `weq_pU_piCmp`, `weq_pU_map`);
* `SegalWeak`, **`segalWeak_transfer`**: the Segal condition is invariant under weak equivalence
  of Γ-spaces with rigid sections; `isSpecial_of_segalWeak`: it makes the underlying Γ-space
  special.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.GammaSpaceHomotopyTheory

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

theorem piExt {A : SSet.{u}} {ι : Type} {F : ι → SSet.{u}} {f g : A ⟶ piSSet F}
    (h : ∀ i, f ≫ piSSetπ F i = g ≫ piSSetπ F i) : f = g :=
  NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ K) : _ → _)) (h i)) x)

theorem piLift_map (G : SSet.{u} ⥤ SSet.{u}) {A : SSet.{u}} {n : ℕ} {Y : Fin n → SSet.{u}} (g : ∀ i, A ⟶ Y i) :
    (piSSetLift fun i => G.map (g i)) = G.map (piSSetLift g) ≫ piCmp G Y :=
  piExt fun i => by
    change G.map (g i) = (G.map (piSSetLift g) ≫ piSSetLift fun i => G.map (piSSetπ Y i)) ≫ piSSetπ _ i
    rw [Category.assoc]
    change G.map (g i) = G.map (piSSetLift g) ≫ G.map (piSSetπ Y i)
    rw [← Functor.map_comp]; rfl

/-! ### The full-section Segal maps of a Γ-space with rigid sections -/

section Seg

variable (X : RigSObj.{u})

/-- The Segal maps on full sections, `E_I^𝐧(𝐧) → ∏ᵢ E_{pᵢ I}^𝟏(𝟏)`, through the rigid diagram. -/
def fullSeg (n : ℕ) (I : Vec n) :
    (X.X.sec n I).obj (fullRS n) ⟶ piSSet fun i : Fin n => (X.X.sec 1 (vcoord I i)).obj (fullRS 1) :=
  piSSetLift fun i => (Psi X).map (actC (FinPt.proj n i) I)

theorem actC_emb {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    ((Psi X).map (actC d I) : (X.X.sec m I).obj (fullRS m) ⟶ _) ≫ X.X.emb n (MonoidGamma.push d I) (fullRS n) =
      X.X.emb m I (fullRS m) ≫ X.G.fiberAct d I := by
  have h := Psi_actC X d I
  rw [← fiberAct_fibVal, ← Category.assoc] at h
  exact Mono.right_cancellation (f := fibVal X.G n (MonoidGamma.push d I)) _ _ ((Category.assoc _ _ _).trans h)

theorem fullSeg_emb (n : ℕ) (I : Vec n) :
    fullSeg X n I ≫ piSSetMap (fun i : Fin n => X.X.emb 1 (vcoord I i) (fullRS 1)) =
      X.X.emb n I (fullRS n) ≫ fiberSegal X.G n I :=
  piExt fun i => by
    change ((Psi X).map (actC (FinPt.proj n i) I) : (X.X.sec n I).obj (fullRS n) ⟶ _) ≫ X.X.emb 1 _ (fullRS 1) =
      X.X.emb n I (fullRS n) ≫ X.G.fiberAct (FinPt.proj n i) I
    exact actC_emb X _ I

/-- **The fiber Segal map is a weak equivalence iff the full-section one is.** -/
theorem weq_fiberSegal_iff (n : ℕ) (I : Vec n) :
    SSetW.IsWeakEquivalence (fiberSegal X.G n I) ↔ SSetW.IsWeakEquivalence (fullSeg X n I) := by
  have hP : SSetW.IsWeakEquivalence (piSSetMap (fun i : Fin n => X.X.emb 1 (vcoord I i) (fullRS 1))) :=
    weq_piSSetMap _ fun i => SSetW.isWeakEquivalence_of_isIso _
  have hE : SSetW.IsWeakEquivalence (X.X.emb n I (fullRS n)) := SSetW.isWeakEquivalence_of_isIso _
  constructor
  · intro h
    refine SSetW.IsWeakEquivalence.of_comp_left hP ?_
    rw [fullSeg_emb]; exact hE.comp h
  · intro h
    refine SSetW.IsWeakEquivalence.of_comp_right hE ?_
    rw [← fullSeg_emb]; exact h.comp hP

end Seg

/-! ### `Sing |·|` preserves weak equivalences and finite products -/

section SingReal

open StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS

/-- `Sing |·|`. -/
abbrev SR : SSet.{u} ⥤ SSet.{u} := SSet.toTop ⋙ TopCat.toSSet

theorem weq_SR_map {X Y : SSet.{u}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (SR.map f) :=
  StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakEquivalence_toSSet_map (SSet.toTop.map f) hf

theorem weq_SR_pair (X Y : SSet.{u}) : SSetW.IsWeakEquivalence (lift (SR.map (fst X Y)) (SR.map (snd X Y))) := by
  show SSetW.IsWeakEquivalence (lift (TopCat.toSSet.map (SSet.toTop.map (fst X Y)))
    (TopCat.toSSet.map (SSet.toTop.map (snd X Y))))
  have e : lift (TopCat.toSSet.map (SSet.toTop.map (fst X Y))) (TopCat.toSSet.map (SSet.toTop.map (snd X Y))) =
      TopCat.toSSet.map (lift (SSet.toTop.map (fst X Y)) (SSet.toTop.map (snd X Y))) ≫
        prodComparison TopCat.toSSet (SSet.toTop.obj X) (SSet.toTop.obj Y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, prodComparison_fst, ← Functor.map_comp, lift_fst]
    · rw [lift_snd, Category.assoc, prodComparison_snd, ← Functor.map_comp, lift_snd]
  rw [e]
  exact (StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakEquivalence_toSSet_map _
    (StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.isCTHomeo_coord X Y).isWeakHomotopyEquivalence).comp
    (SSetW.isWeakEquivalence_of_isIso _)

theorem weq_SR_piCmp (n : ℕ) (X : Fin n → SSet.{u}) : SSetW.IsWeakEquivalence (piCmp SR X) := by
  refine weq_piCmp SR weq_SR_pair (fun X => ?_) n X
  have hK : LSub (piSSet X) := fun k => ⟨fun a b => funext fun i => Fin.elim0 i⟩
  have v : (piSSet X) _⦋0⦌ := fun i => Fin.elim0 i
  have : Subsingleton (SSet.toTop.obj (piSSet X)) := real_sub _ hK v
  have hY : ∀ k, Subsingleton ((piSSet fun i => SR.obj (X i)).obj k) :=
    fun k => ⟨fun a b => funext fun i => Fin.elim0 i⟩
  have := isIso_of_subsingleton (piCmp SR X) (sing_sub _) hY
    (fun k => ⟨(TopCat.toSSetObjEquiv _ k).symm (ContinuousMap.const _ (realPt _ hK v))⟩)
  exact SSetW.isWeakEquivalence_of_isIso _

end SingReal

/-! ### Specialness of the componentwise `p`-localization -/

section Special

variable (p : ℕ) [Fact p.Prime] (A : RigSObj.{u})

theorem componentwisePLocalization_actC {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    (Psi (componentwisePLocalization p A)).map (actC d I) = (pUFunctor p).map (SR.map ((Psi A).map (actC d I))) := by
  rw [actC, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  rfl

theorem fullSeg_componentwisePLocalization (n : ℕ) (I : Vec n) :
    fullSeg (componentwisePLocalization p A) n I = (pUFunctor p).map (SR.map (fullSeg A n I) ≫ piCmp SR _) ≫ piCmp (pUFunctor p) _ := by
  have h1 : fullSeg (componentwisePLocalization p A) n I =
      piSSetLift (fun i : Fin n => (pUFunctor p).map (SR.map ((Psi A).map (actC (FinPt.proj n i) I)))) :=
    piExt fun i => componentwisePLocalization_actC p A _ I
  rw [h1, piLift_map (pUFunctor p), piLift_map SR]
  rfl

/-- **The componentwise `p`-localization of a Γ-space with rigid sections has weak fiber Segal maps whenever the
Γ-space does**; in particular it is special. -/
theorem weq_fiberSegal_componentwisePLocalization (h : ∀ (n : ℕ) (I : Vec n), SSetW.IsWeakEquivalence (fiberSegal A.G n I))
    (n : ℕ) (I : Vec n) : SSetW.IsWeakEquivalence (fiberSegal (componentwisePLocalization p A).G n I) := by
  rw [weq_fiberSegal_iff, fullSeg_componentwisePLocalization]
  exact (weq_pU_map p _ ((weq_SR_map _ ((weq_fiberSegal_iff A n I).1 (h n I))).comp (weq_SR_piCmp n _))).comp
    (weq_pU_piCmp p n _)

end Special

/-! ### Invariance of the Segal condition under equivalences -/

section Invariance

/-- The Segal condition on fiber Segal maps. -/
def SegalWeak (X : RigSObj.{u}) : Prop := ∀ (n : ℕ) (I : Vec n), SSetW.IsWeakEquivalence (fiberSegal X.G n I)

theorem fullSeg_natural {X Y : RigSObj.{u}} (h : X ⟶ Y) (n : ℕ) (I : Vec n) :
    fullSeg X n I ≫ piSSetMap (fun i : Fin n => (show RigSHom X.X Y.X from h).φ 1 (vcoord I i) (fullRS 1)) =
      (show RigSHom X.X Y.X from h).φ n I (fullRS n) ≫ fullSeg Y n I :=
  piExt fun i => by
    refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ K) : _ → _))
      ((PsiMap h).naturality (actC (FinPt.proj n i) I))) x

theorem segalWeak_iff_of_isEquiv {X Y : RigSObj.{u}} (h : X ⟶ Y) (he : RigSObj.IsEquiv h) :
    SegalWeak X ↔ SegalWeak Y := by
  have key : ∀ n I, SSetW.IsWeakEquivalence (fullSeg X n I) ↔ SSetW.IsWeakEquivalence (fullSeg Y n I) := by
    intro n I
    have hP : SSetW.IsWeakEquivalence
        (piSSetMap (fun i : Fin n => (show RigSHom X.X Y.X from h).φ 1 (vcoord I i) (fullRS 1))) :=
      weq_piSSetMap _ fun i => he _ _ _
    constructor
    · intro hX
      refine SSetW.IsWeakEquivalence.of_comp_right (he n I (fullRS n)) ?_
      rw [← fullSeg_natural]; exact hX.comp hP
    · intro hY
      refine SSetW.IsWeakEquivalence.of_comp_left hP ?_
      rw [fullSeg_natural]; exact (he n I (fullRS n)).comp hY
  constructor
  · intro hX n I; exact (weq_fiberSegal_iff Y n I).2 ((key n I).1 ((weq_fiberSegal_iff X n I).1 (hX n I)))
  · intro hY n I; exact (weq_fiberSegal_iff X n I).2 ((key n I).2 ((weq_fiberSegal_iff Y n I).1 (hY n I)))

/-- **The Segal condition is invariant under weak equivalence of Γ-spaces with rigid sections.** -/
theorem segalWeak_transfer {A B : RigSObj.{u}} (hAB : RigSObj.WeaklyEquivalent A B) :
    SegalWeak A ↔ SegalWeak B := by
  induction hAB with
  | rel A B hr =>
    obtain ⟨h, he⟩ := hr
    exact segalWeak_iff_of_isEquiv h he
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem isSpecial_of_segalWeak {X : RigSObj.{u}} (h : SegalWeak X) : X.G.E.IsSpecial :=
  isSpecial_of_fiberSegal _ h

theorem segalWeak_componentwisePLocalization (p : ℕ) [Fact p.Prime] (A : RigSObj.{u}) (h : SegalWeak A) : SegalWeak (componentwisePLocalization p A) :=
  weq_fiberSegal_componentwisePLocalization p A h

end Invariance

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
