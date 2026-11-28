module

public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.OverBaseColimit
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.InitialVertexEvaluation
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.MatchingMap
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.FibrationLeg
import StableAdams.AlgebraicTopology.Quasicategory.Slice.ProductCone
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fiberwise weak maps of left fibrations are weak on all mapping complexes

Let `f : E → F` be a map of left fibrations over `N B` which is weak on every vertex fiber. For a single
base simplex `σ : Δ[n] → N B`, initial-vertex evaluation gives a square whose vertical maps are the
trivial Kan fibrations `Map_{NB}((Δ[n], σ), -) → (-)_{σ(0)}` and whose bottom map is the fiber map;
two-out-of-three makes postcomposition with `f` weak. For general `C`, induct over the skeleta
`sk_d C` (relative to `∅ ⊆ C`): `Map(sk_{d+1} C)` is the pullback of
`Map(sk_d C) → ∏ Map(∂Δ[d]) ← ∏ Map(Δ[d])`, with right leg a Kan fibration; the boundaries are
handled by the same induction since `sk_d ∂Δ[d] = ∂Δ[d]`. Finally `Map(C)` is the limit of the tower
of the `Map(sk_d C)` with Kan fibration bonding maps.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial CartesianMonoidalCategory Opposite
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace FibWeak

open SSet SSet.modelCategoryQuillen MapOver MapOverL StableAdams.GammaSpaceHomotopyTheory

/-! ### Over an arbitrary base -/

section General

variable {S : SSet.{u}} {E F : SSet.{u}} {p : E ⟶ S} {q : F ⟶ S} {f : E ⟶ F} (hf : f ≫ q = p)

lemma weak_post_congr {C : SSet.{u}} {c c' : C ⟶ S} (h : c = c')
    (hc : SSetW.IsWeakEquivalence (post p q f hf C c)) : SSetW.IsWeakEquivalence (post p q f hf C c') := by
  subst h
  exact hc

/-- Weakness of postcomposition transports along an isomorphism of sources. -/
lemma weak_post_of_iso {A C : SSet.{u}} (e : A ⟶ C) [IsIso e] (c : C ⟶ S)
    (h : SSetW.IsWeakEquivalence (post p q f hf A (e ≫ c))) :
    SSetW.IsWeakEquivalence (post p q f hf C c) := by
  have h1 : SSetW.IsWeakEquivalence (resE p e c (e ≫ c) rfl ≫ post p q f hf A (e ≫ c)) :=
    (KanLim.weak_iff_iso_comp _ _).2 h
  rw [resE_post] at h1
  exact (KanLim.weak_iff_comp_iso _ _).1 h1

section Empty

variable {X : SSet.{u}} (hX : ∀ U : SimplexCategoryᵒᵖ, IsEmpty (X.obj U))

include hX in
lemma tensor_empty_ext {K Y : SSet.{u}} (g g' : X ⊗ K ⟶ Y) : g = g' := by
  ext U x
  exact ((hX U).false x.1).elim

/-- The map out of `∅ × K`. -/
def fromEmpty (K Y : SSet.{u}) : X ⊗ K ⟶ Y where
  app U := ↾fun x => ((hX U).false x.1).elim
  naturality _ _ _ := by
    ext x
    exact ((hX _).false x.1).elim

/-- **`Map_S(∅, Z)` is a point.** -/
noncomputable def isTerminalOfEmpty {Z : SSet.{u}} (r : Z ⟶ S) (c : X ⟶ S) : IsTerminal (MapS r X c) :=
  IsTerminal.ofUniqueHom (fun K => (homEquiv r X c K).symm ⟨fromEmpty hX K Z, tensor_empty_ext hX _ _⟩)
    (fun _ _ => hom_ext (tensor_empty_ext hX _ _))

include hX in
lemma weak_post_empty (c : X ⟶ S) : SSetW.IsWeakEquivalence (post p q f hf X c) := by
  have := KanLim.isIso_of_isTerminal (isTerminalOfEmpty hX p c) (isTerminalOfEmpty hX q c) (post p q f hf X c)
  exact SSetW.isWeakEquivalence_of_isIso _

end Empty

variable (hKp : ∀ (C : SSet.{u}) (c : C ⟶ S), KanComplex (MapS p C c))
  (hKq : ∀ (C : SSet.{u}) (c : C ⟶ S), KanComplex (MapS q C c))

include hKp hKq in
/-- **Coproducts of sources.** -/
lemma weak_post_sigma {I : Type u} (X : I → SSet.{u}) (k : ∐ X ⟶ S)
    (h : ∀ i, SSetW.IsWeakEquivalence (post p q f hf (X i) (Sigma.ι X i ≫ k))) :
    SSetW.IsWeakEquivalence (post p q f hf (∐ X) k) := by
  let Pp := isLimitFan p (Sigma.ι X) (coproductIsCoproduct X) k
  let Pq := isLimitFan q (Sigma.ι X) (coproductIsCoproduct X) k
  let ep := Pp.conePointUniqueUpToIso (productIsProduct (fun i => MapS p (X i) (Sigma.ι X i ≫ k)))
  let eq := Pq.conePointUniqueUpToIso (productIsProduct (fun i => MapS q (X i) (Sigma.ι X i ≫ k)))
  have hsq : ep.hom ≫ Limits.Pi.map (fun i => post p q f hf (X i) (Sigma.ι X i ≫ k)) =
      post p q f hf (∐ X) k ≫ eq.hom := by
    apply Pi.hom_ext
    intro i
    have e1 : ep.hom ≫ Pi.π _ i = resE p (Sigma.ι X i) k _ rfl :=
      IsLimit.conePointUniqueUpToIso_hom_comp Pp (productIsProduct _) ⟨i⟩
    have e2 : eq.hom ≫ Pi.π _ i = resE q (Sigma.ι X i) k _ rfl :=
      IsLimit.conePointUniqueUpToIso_hom_comp Pq (productIsProduct _) ⟨i⟩
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, e1, Category.assoc, e2, resE_post]
  have : ∀ i, KanComplex (MapS p (X i) (Sigma.ι X i ≫ k)) := fun i => hKp _ _
  have : ∀ i, KanComplex (MapS q (X i) (Sigma.ι X i ≫ k)) := fun i => hKq _ _
  have hpi := KanLim.weak_pi_map _ h
  have h2 : SSetW.IsWeakEquivalence (ep.hom ≫ Limits.Pi.map (fun i => post p q f hf (X i) (Sigma.ι X i ≫ k))) :=
    (KanLim.weak_iff_iso_comp _ _).2 hpi
  rw [hsq] at h2
  exact (KanLim.weak_iff_comp_iso _ _).1 h2

variable (hFp : ∀ {A C : SSet.{u}} (j : A ⟶ C) [Mono j] (c : C ⟶ S) (a : A ⟶ S) (e : j ≫ c = a),
    Fibration (resE p j c a e))
  (hFq : ∀ {A C : SSet.{u}} (j : A ⟶ C) [Mono j] (c : C ⟶ S) (a : A ⟶ S) (e : j ≫ c = a),
    Fibration (resE q j c a e))

include hKp hKq hFp hFq in
/-- **Pushouts of sources along a monomorphism.** -/
lemma weak_post_pushout {K A L C : SSet.{u}} {t : K ⟶ A} {l : K ⟶ L} {r : A ⟶ C} {b : L ⟶ C} [Mono l]
    (sq : IsPushout t l r b) (c : C ⟶ S)
    (hA : SSetW.IsWeakEquivalence (post p q f hf A (r ≫ c)))
    (hK : SSetW.IsWeakEquivalence (post p q f hf K (t ≫ r ≫ c)))
    (hL : SSetW.IsWeakEquivalence (post p q f hf L (b ≫ c))) :
    SSetW.IsWeakEquivalence (post p q f hf C c) := by
  have ek' : l ≫ b ≫ c = t ≫ r ≫ c := by rw [← Category.assoc, ← sq.w, Category.assoc]
  have Pp := isPullback_of_isPushout p sq c (r ≫ c) (b ≫ c) (t ≫ r ≫ c) rfl rfl rfl ek'
  have Pq := isPullback_of_isPushout q sq c (r ≫ c) (b ≫ c) (t ≫ r ≫ c) rfl rfl rfl ek'
  have w₁ := resE_post hf t (r ≫ c) (t ≫ r ≫ c) rfl
  have w₂ := resE_post hf l (b ≫ c) (t ≫ r ≫ c) ek'
  have hm := KanLim.weak_pullback_map (hKp _ _) (hKq _ _) _ _ _ _
    ((modelCategoryQuillen.fibration_iff _).1 (hFp l (b ≫ c) (t ≫ r ≫ c) ek')) ((modelCategoryQuillen.fibration_iff _).1 (hFq l (b ≫ c) (t ≫ r ≫ c) ek'))
    _ _ _ w₁ w₂ hA hK hL
  have hsq : Pp.isoPullback.hom ≫ pullback.map _ _ _ _ _ _ _ w₁ w₂ = post p q f hf C c ≫ Pq.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst,
        Category.assoc, IsPullback.isoPullback_hom_fst, resE_post]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, IsPullback.isoPullback_hom_snd,
        Category.assoc, IsPullback.isoPullback_hom_snd, resE_post]
  have h2 := (KanLim.weak_iff_iso_comp Pp.isoPullback.hom _).2 hm
  rw [hsq] at h2
  exact (KanLim.weak_iff_comp_iso _ _).1 h2

end General

/-! ### Left fibrations over a nerve -/

section Left

variable {B : Type u} [SmallCategory B]

lemma lf_kan {Z : SSet.{u}} {r : Z ⟶ nerve B} (hr : leftFibrations r) (C : SSet.{u}) (c : C ⟶ nerve B) :
    KanComplex (MapS r C c) :=
  (left_fibration_mapping_kan_and_initial_evaluation r hr).2.1 C c

lemma lf_fib {Z : SSet.{u}} {r : Z ⟶ nerve B} (hr : leftFibrations r) {A C : SSet.{u}} (j : A ⟶ C) [hj : Mono j]
    (c : C ⟶ nerve B) (a : A ⟶ nerve B) (e : j ≫ c = a) : Fibration (resE r j c a e) := by
  subst e
  exact (left_fibration_mapping_kan_and_initial_evaluation r hr).1 j c

lemma toFib_ι_eq {S Z : SSet.{u}} (r : Z ⟶ S) (c : (Δ[0] : SSet.{u}) ⟶ S) {K : SSet.{u}}
    (h : K ⟶ MapS r Δ[0] c) :
    h ≫ (mapSZeroIso r c).hom ≫ (ContrFiber.fib r (yonedaEquiv c)).ι =
      lift (MapOver.toPt K) (𝟙 K) ≫ (homEquiv r Δ[0] c K h).1 := by
  change h ≫ lift (MapOver.toPt _) (𝟙 _) ≫ uncurry (incl r Δ[0] c) = _
  have : h ≫ lift (MapOver.toPt _) (𝟙 _) = lift (MapOver.toPt K) (𝟙 K) ≫ ((Δ[0] : SSet.{u}) ◁ h) :=
    CartesianMonoidalCategory.hom_ext _ _ (ProductCone.toPt_ext _ _) (by simp)
  rw [← Category.assoc, this, Category.assoc, ← uncurry_natural_left]
  rfl

variable {E F : SSet.{u}} {p : E ⟶ nerve B} {q : F ⟶ nerve B} (hp : leftFibrations p)
  (hq : leftFibrations q) {f : E ⟶ F} (hf : f ≫ q = p)
  (hw : ∀ b : (nerve B) _⦋0⦌, SSetW.IsWeakEquivalence (fibMap p q f hf b))

include hp hq hw in
/-- **A single base simplex**: initial evaluation and two-out-of-three. -/
theorem weak_post_simplex (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ nerve B) :
    SSetW.IsWeakEquivalence (post p q f hf Δ[n] σ) := by
  have hp' := ((left_fibration_mapping_kan_and_initial_evaluation p hp).2.2.2 n σ).2.2
  have hq' := ((left_fibration_mapping_kan_and_initial_evaluation q hq).2.2.2 n σ).2.2
  have sq : post p q f hf Δ[n] σ ≫ (res q (firstV n) σ ≫ (mapSZeroIso q (firstV n ≫ σ)).hom) =
      (res p (firstV n) σ ≫ (mapSZeroIso p (firstV n ≫ σ)).hom) ≫ fibMap p q f hf _ := by
    rw [← cancel_mono (ContrFiber.fib q _).ι]
    have e1 : post p q f hf Δ[n] σ ≫ res q (firstV n) σ =
        res p (firstV n) σ ≫ post p q f hf Δ[0] (firstV n ≫ σ) :=
      (resE_post hf (firstV n) σ _ rfl).symm
    calc (post p q f hf Δ[n] σ ≫ res q (firstV n) σ ≫ (mapSZeroIso q (firstV n ≫ σ)).hom) ≫
          (ContrFiber.fib q _).ι
        = (post p q f hf Δ[n] σ ≫ res q (firstV n) σ) ≫ (mapSZeroIso q (firstV n ≫ σ)).hom ≫
          (ContrFiber.fib q _).ι := by simp only [Category.assoc]
      _ = (res p (firstV n) σ ≫ post p q f hf Δ[0] (firstV n ≫ σ)) ≫ (mapSZeroIso q (firstV n ≫ σ)).hom ≫
          (ContrFiber.fib q _).ι := by rw [e1]
      _ = lift (MapOver.toPt _) (𝟙 _) ≫ (homEquiv p Δ[0] (firstV n ≫ σ) _ (res p (firstV n) σ)).1 ≫ f := by
          rw [toFib_ι_eq, homEquiv_post]
      _ = ((res p (firstV n) σ ≫ (mapSZeroIso p (firstV n ≫ σ)).hom) ≫ fibMap p q f hf _) ≫
          (ContrFiber.fib q _).ι := by
          simp only [Category.assoc, fibMap_ι]
          rw [← Category.assoc (lift _ _) _ f, ← toFib_ι_eq]
          simp only [Category.assoc]
  exact SSetW.IsWeakEquivalence.of_comp_left hq' (sq ▸ hp'.comp (hw _))

lemma isIso_ι_of_eq_top {X : SSet.{u}} {A : X.Subcomplex} (h : A = ⊤) : IsIso A.ι := by
  subst h
  exact (Subcomplex.topIso X).isIso_hom

lemma skeleton_boundary_eq_top (d : ℕ) :
    skeletonOfMono (⊥ : (∂Δ[d] : SSet.{u}).Subcomplex).ι d = ⊤ := by
  rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ d]
  intro i hi x _
  rw [skeletonOfMono_obj_eq_top _ hi]
  trivial

include hp hq hw in
/-- **The skeletal induction.** -/
theorem weak_post_skeleton (d : ℕ) : ∀ (C : SSet.{u}) (c : C ⟶ nerve B),
    SSetW.IsWeakEquivalence (post p q f hf (skeletonOfMono (⊥ : C.Subcomplex).ι d : SSet.{u})
      ((skeletonOfMono (⊥ : C.Subcomplex).ι d).ι ≫ c)) := by
  induction d with
  | zero =>
    intro C c
    apply weak_post_empty
    intro U
    refine ⟨fun x => ?_⟩
    have hx : x.1 ∈ (Subcomplex.range (⊥ : C.Subcomplex).ι).obj U := by
      rw [← skeletonOfMono_zero]
      exact x.2
    obtain ⟨y, -⟩ := hx
    exact MapOver.bot_empty y
  | succ d ih =>
    intro C c
    have sq := relativeCellComplexOfMono.isPushout (⊥ : C.Subcomplex).ι d
    refine weak_post_pushout hf (lf_kan hp) (lf_kan hq) (lf_fib hp) (lf_fib hq) sq _ ?_ ?_ ?_
    · refine weak_post_congr hf ?_ (ih C c)
      rw [← Category.assoc, Subcomplex.homOfLE_ι]
    · refine weak_post_sigma hf (lf_kan hp) (lf_kan hq) _ _ (fun cc => ?_)
      have := isIso_ι_of_eq_top (skeleton_boundary_eq_top.{u} d)
      exact weak_post_of_iso hf _ _ (ih _ _)
    · exact weak_post_sigma hf (lf_kan hp) (lf_kan hq) _ _ (fun cc => weak_post_simplex hp hq hf hw d _)

lemma sk_mono (C : SSet.{u}) (n : ℕ) :
    Mono ((relativeCellComplexOfMono (⊥ : C.Subcomplex).ι).F.map (homOfLE (Nat.le_succ n))) := by
  rw [relativeCellComplexOfMono_F]
  exact Subcomplex.mono_homOfLE ((skeletonOfMono _).monotone (Nat.le_succ n))

/-- The skeletal cocone of `C`. -/
noncomputable abbrev skCocone (C : SSet.{u}) : Cocone (relativeCellComplexOfMono (⊥ : C.Subcomplex).ι).F :=
  Cocone.mk C (relativeCellComplexOfMono (⊥ : C.Subcomplex).ι).incl

lemma skCocone_isColimit (C : SSet.{u}) : Nonempty (IsColimit (skCocone C)) :=
  ⟨(relativeCellComplexOfMono (⊥ : C.Subcomplex).ι).isColimit⟩

/-- Postcomposition as a map of skeletal towers. -/
noncomputable def postTower (C : SSet.{u}) (c : C ⟶ nerve B) :
    diag p (skCocone C) c ⟶ diag q (skCocone C) c where
  app j := post p q f hf _ _
  naturality j j' g := resE_post hf _ _ _ (by rw [← Category.assoc, (skCocone C).w])

lemma diag_map_fibration {Z : SSet.{u}} {r : Z ⟶ nerve B} (hr : leftFibrations r) (C : SSet.{u})
    (c : C ⟶ nerve B) (n : ℕ) :
    J.rlp ((diag r (skCocone C) c).map (homOfLE (Nat.le_succ n)).op) := by
  exact (modelCategoryQuillen.fibration_iff _).1 (lf_fib (hj := sk_mono C n) hr _ _ _
    (by rw [← Category.assoc, Cocone.w]))

include hp hq hw in
lemma postTower_weak (C : SSet.{u}) (c : C ⟶ nerve B) (n : ℕᵒᵖ) :
    SSetW.IsWeakEquivalence ((postTower hf C c).app n) :=
  weak_post_skeleton hp hq hf hw n.unop C c

include hp hq hw in
/-- **Fiberwise weak maps of left fibrations are weak on every mapping complex.** -/
theorem weak_post (C : SSet.{u}) (c : C ⟶ nerve B) : SSetW.IsWeakEquivalence (post p q f hf C c) := by
  obtain ⟨hs⟩ := skCocone_isColimit C
  have hφ : SSetW.IsWeakEquivalence (limMap (postTower hf C c)) :=
    KanLim.weak_limMap_tower (fun _ => lf_kan hp _ _) (fun _ => lf_kan hq _ _)
      (diag_map_fibration hp C c) (diag_map_fibration hq C c) _
      (fun n => postTower_weak hp hq hf hw C c n)
  have hsq : ((isLimitCone p (skCocone C) c hs).conePointUniqueUpToIso (limit.isLimit _)).hom ≫
      limMap (postTower hf C c) =
      post p q f hf C c ≫ ((isLimitCone q (skCocone C) c hs).conePointUniqueUpToIso (limit.isLimit _)).hom := by
    apply limit.hom_ext
    intro j
    have e1 := IsLimit.conePointUniqueUpToIso_hom_comp (isLimitCone p (skCocone C) c hs) (limit.isLimit _) j
    have e2 := IsLimit.conePointUniqueUpToIso_hom_comp (isLimitCone q (skCocone C) c hs) (limit.isLimit _) j
    rw [Category.assoc, limMap_π, ← Category.assoc]
    erw [e1, Category.assoc, e2]
    exact resE_post hf _ _ _ rfl
  have h2 := (KanLim.weak_iff_iso_comp
    ((isLimitCone p (skCocone C) c hs).conePointUniqueUpToIso (limit.isLimit _)).hom _).2 hφ
  rw [hsq] at h2
  exact (KanLim.weak_iff_comp_iso _
    ((isLimitCone q (skCocone C) c hs).conePointUniqueUpToIso (limit.isLimit _)).hom).1 h2

end Left

end FibWeak

end StableAdams.SectionedFibrationClassification
