module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.Rectification
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.FibrationBaseChange
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy-cartesian calculus in a right proper model category

For the
convention `ProperModelDerivedPullback.IsHomotopyCartesian F` (chosen
functorial (trivial cofibration, fibration) factorizations `F`):

* `isHomotopyCartesian_iff_of_factorization`: the predicate can be computed with any
  factorization `B --j--> Z --p--> D` of the right leg with `j` weak and `p` a fibration;
* `isHomotopyCartesian_iff_of_weakEquivalence`: invariance in both directions under a strict
  map of squares weak at all four corners (uses right properness, via
  `weakEquivalence_hPullbackMap`);
* `isHomotopyCartesian_of_retract`: closure under retracts of squares;
* `isHomotopyCartesian_of_isPullback`: every strict pullback of a fibration is homotopy
  cartesian.

Also `weakEquivalence_of_fibre_squares`, the comparison of fibres of a weak map of fibrations in
a right proper model category. Only finite limits are used.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

variable {C : Type u} [Category.{v} C] [ModelCategory C]

lemma fibration_pullback_snd {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration f] :
    Fibration (pullback.snd f g) :=
  (fibration_iff _).2 ((fibrations C).pullback_snd f g (mem_fibrations f))

lemma fibration_pullback_fst {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) [Fibration g] :
    Fibration (pullback.fst f g) :=
  (fibration_iff _).2 ((fibrations C).pullback_fst f g (mem_fibrations g))

/-- **Fibre comparison in a right proper model category.** Given a map of fibrations
`(h, e) : (r : U ⟶ E) ⟶ (r' : U' ⟶ E')` weak on total spaces and bases and a map `c : T ⟶ E`,
the induced map of pullbacks `U ×_E T ⟶ U' ×_{E'} T` is weak. -/
theorem weakEquivalence_of_fibre_squares [IsRightProper C] {U U' E E' T P P' : C}
    (r : U ⟶ E) (r' : U' ⟶ E') [Fibration r] [Fibration r'] (h : U ⟶ U') (e : E ⟶ E')
    (hcomm : h ≫ r' = r ≫ e) [WeakEquivalence h] [WeakEquivalence e]
    (c : T ⟶ E) {ι : P ⟶ U} {t : P ⟶ T} (sq : IsPullback ι t r c)
    {ι' : P' ⟶ U'} {t' : P' ⟶ T} (sq' : IsPullback ι' t' r' (c ≫ e)) (φ : P ⟶ P')
    (hφ₁ : φ ≫ ι' = ι ≫ h) (hφ₂ : φ ≫ t' = t) : WeakEquivalence φ := by
  have : WeakEquivalence (pullback.fst r' e) :=
    IsRightProper.weakEquivalence_of_isPullback (IsPullback.of_hasPullback r' e).flip
  let g : U ⟶ pullback r' e := pullback.lift h r hcomm
  have : WeakEquivalence g := weakEquivalence_of_postcomp_of_fac (pullback.lift_fst _ _ _)
  have := fibration_pullback_snd r' e
  have hbc := weakEquivalence_pullbackMap_of_fibrations r (pullback.snd r' e) g
    (pullback.lift_snd _ _ _) c
  set bc := pullback.map r c (pullback.snd r' e) c g (𝟙 T) (𝟙 E)
    (by rw [Category.comp_id, pullback.lift_snd]) (by rw [Category.comp_id, Category.id_comp])
  have sq2 : IsPullback (pullback.fst (pullback.snd r' e) c ≫ pullback.fst r' e)
      (pullback.snd (pullback.snd r' e) c) r' (c ≫ e) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback (pullback.snd r' e) c)
      (IsPullback.of_hasPullback r' e)
  let J₁ := sq.isoPullback
  let J₂ := sq'.isoIsPullback _ _ sq2
  have key : φ ≫ J₂.hom = J₁.hom ≫ bc := by
    apply sq2.hom_ext
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, hφ₁]
      simp only [bc, J₁, Category.assoc, pullback.lift_fst_assoc,
        IsPullback.isoPullback_hom_fst_assoc, g, pullback.lift_fst]
    · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd, hφ₂]
      simp only [bc, J₁, Category.assoc, pullback.lift_snd, Category.comp_id,
        IsPullback.isoPullback_hom_snd]
  have e' : φ = (J₁.hom ≫ bc) ≫ J₂.inv := by rw [← key]; simp
  rw [e']
  infer_instance

section Calculus

variable (F : FunctorialFactorizationData (trivialCofibrations C) (fibrations C))

instance {B D : C} (b : B ⟶ D) : Fibration (fibRepP F b) := (fibration_iff _).2 (fibration_fibRepP F b)

instance {B D : C} (b : B ⟶ D) : WeakEquivalence (fibRepI F b) :=
  (weakEquivalence_iff _).2 (trivialCofibration_fibRepI F b).2

/-- **Replacement independence.** The homotopy-cartesian predicate can be computed with any
factorization `b = p ∘ j` with `j` weak and `p` a fibration: the square is homotopy cartesian iff
the map `P ⟶ A ×_D Z` with components `P ⟶ A` and `j ∘ (P ⟶ B)` is weak. -/
theorem isHomotopyCartesian_iff_of_factorization {A B D P Z : C} (a : A ⟶ D) (b : B ⟶ D)
    (pa : P ⟶ A) (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (j : B ⟶ Z) (p : Z ⟶ D)
    (hjp : j ≫ p = b) [WeakEquivalence j] [Fibration p] :
    IsHomotopyCartesian F a b pa pb w ↔
      WeakEquivalence (pullback.lift pa (pb ≫ j) (by rw [Category.assoc, hjp, w]) :
        P ⟶ pullback a p) := by
  let jb := fibRepI F b
  let qb := fibRepP F b
  let fact := MorphismProperty.factorizationData (trivialCofibrations C) (fibrations C)
    (pullback.lift jb j (by simp [jb, qb, hjp]) : B ⟶ pullback qb p)
  have : Fibration fact.p := (fibration_iff _).2 fact.hp
  have : WeakEquivalence fact.i := (weakEquivalence_iff _).2 fact.hi.2
  have := fibration_pullback_fst qb p
  have := fibration_pullback_snd qb p
  let u₁ := fact.p ≫ pullback.fst qb p
  let u₂ := fact.p ≫ pullback.snd qb p
  have : Fibration u₁ := by dsimp [u₁]; infer_instance
  have : Fibration u₂ := by dsimp [u₂]; infer_instance
  have hk₁ : fact.i ≫ u₁ = jb := by simp only [u₁, ← Category.assoc, fact.fac, pullback.lift_fst]
  have hk₂ : fact.i ≫ u₂ = j := by simp only [u₂, ← Category.assoc, fact.fac, pullback.lift_snd]
  have : WeakEquivalence u₁ := weakEquivalence_of_precomp_of_fac hk₁
  have : WeakEquivalence u₂ := weakEquivalence_of_precomp_of_fac hk₂
  let wW := u₁ ≫ qb
  have hw₂ : u₂ ≫ p = wW := by simp only [u₂, u₁, wW, Category.assoc, pullback.condition]
  have : Fibration wW := by dsimp [wW]; infer_instance
  have hb₁ := weakEquivalence_pullbackMap_of_fibrations wW qb u₁ rfl a
  have hb₂ := weakEquivalence_pullbackMap_of_fibrations wW p u₂ hw₂ a
  let κ : P ⟶ pullback wW a := pullback.lift (pb ≫ fact.i) pa (by
    rw [Category.assoc, ← Category.assoc fact.i, hk₁, w]
    simp [jb, qb])
  have e₁ : κ ≫ pullback.map wW a qb a u₁ (𝟙 A) (𝟙 D) (by rw [Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp]) =
      comparison F a b pa pb w ≫ (pullbackSymmetry a qb).hom := by
    apply pullback.hom_ext
    · simp only [κ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullbackSymmetry_hom_comp_fst]
      rw [hk₁, comparison_snd]
    · simp only [κ, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id,
        pullbackSymmetry_hom_comp_snd]
      exact (comparison_fst F a b pa pb w).symm
  have e₂ : κ ≫ pullback.map wW a p a u₂ (𝟙 A) (𝟙 D) (by rw [Category.comp_id, hw₂])
      (by rw [Category.comp_id, Category.id_comp]) =
      pullback.lift pa (pb ≫ j) (by rw [Category.assoc, hjp, w]) ≫ (pullbackSymmetry a p).hom := by
    apply pullback.hom_ext
    · simp only [κ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        pullbackSymmetry_hom_comp_fst, pullback.lift_snd]
      rw [hk₂]
    · simp only [κ, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id,
        pullbackSymmetry_hom_comp_snd, pullback.lift_fst]
  unfold IsHomotopyCartesian
  rw [← weakEquivalence_iff]
  constructor
  · intro h
    have : WeakEquivalence (comparison F a b pa pb w ≫ (pullbackSymmetry a qb).hom) := inferInstance
    have : WeakEquivalence κ := weakEquivalence_of_postcomp_of_fac e₁
    have : WeakEquivalence (pullback.lift pa (pb ≫ j) (by rw [Category.assoc, hjp, w]) ≫
        (pullbackSymmetry a p).hom) := by rw [← e₂]; infer_instance
    exact weakEquivalence_of_postcomp _ (pullbackSymmetry a p).hom
  · intro h
    have : WeakEquivalence (pullback.lift pa (pb ≫ j) (by rw [Category.assoc, hjp, w]) ≫
        (pullbackSymmetry a p).hom) := inferInstance
    have : WeakEquivalence κ := weakEquivalence_of_postcomp_of_fac e₂
    have : WeakEquivalence (comparison F a b pa pb w ≫ (pullbackSymmetry a qb).hom) := by
      rw [← e₁]; infer_instance
    exact weakEquivalence_of_postcomp _ (pullbackSymmetry a qb).hom

/-- **Strict pullbacks of fibrations are homotopy cartesian.** -/
theorem isHomotopyCartesian_of_isPullback {A B D P : C} {a : A ⟶ D} {b : B ⟶ D} {pa : P ⟶ A}
    {pb : P ⟶ B} (h : IsPullback pa pb a b) [Fibration b] :
    IsHomotopyCartesian F a b pa pb h.w := by
  rw [isHomotopyCartesian_iff_of_factorization F a b pa pb h.w (𝟙 B) b (Category.id_comp _)]
  have e : (pullback.lift pa (pb ≫ 𝟙 B) (by rw [Category.comp_id, h.w]) : P ⟶ pullback a b) =
      h.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst]
    · rw [pullback.lift_snd, Category.comp_id, IsPullback.isoPullback_hom_snd]
  rw [e]
  infer_instance

/-- **The map of homotopy pullbacks induced by a weak map of cospans is weak** (right
properness). -/
theorem weakEquivalence_hPullbackMap [IsRightProper C] {A B D A' B' D' : C} (a : A ⟶ D)
    (b : B ⟶ D) (a' : A' ⟶ D') (b' : B' ⟶ D') (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D')
    (wa : a ≫ αD = αA ≫ a') (wb : b ≫ αD = αB ≫ b') [WeakEquivalence αA] [WeakEquivalence αB]
    [WeakEquivalence αD] : WeakEquivalence (hPullbackMap F a b a' b' αA αB αD wa wb) := by
  let φB : CategoryTheory.Arrow.mk b ⟶ CategoryTheory.Arrow.mk b' :=
    CategoryTheory.Arrow.homMk αB αD wb.symm
  let mZ := F.mapZ φB
  have hi : fibRepI F b ≫ mZ = αB ≫ fibRepI F b' := F.i_mapZ φB
  have hp : mZ ≫ fibRepP F b' = fibRepP F b ≫ αD := F.mapZ_p φB
  have : WeakEquivalence mZ := weakEquivalence_of_precomp_of_fac hi
  let φ : pullback a (fibRepP F b) ⟶ pullback (a ≫ αD) (fibRepP F b') :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ mZ) (by
      rw [Category.assoc, hp, ← Category.assoc, ← Category.assoc, pullback.condition])
  have : WeakEquivalence φ :=
    weakEquivalence_of_fibre_squares (fibRepP F b) (fibRepP F b') mZ αD hp a
      (IsPullback.of_hasPullback a (fibRepP F b)).flip
      (IsPullback.of_hasPullback (a ≫ αD) (fibRepP F b')).flip φ
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  let v : pullback (a ≫ αD) (fibRepP F b') ⟶ pullback a' (fibRepP F b') :=
    pullback.map _ _ _ _ αA (𝟙 _) (𝟙 _) (by rw [Category.comp_id, wa]) (by simp)
  have hv : v ≫ pullback.snd _ _ = pullback.snd _ _ := by
    simp only [v, pullback.map, pullback.lift_snd, Category.comp_id]
  have hsq : IsPullback (pullback.fst (a ≫ αD) (fibRepP F b')) v αA
      (pullback.fst a' (fibRepP F b')) := by
    have s₀ := (IsPullback.of_hasPullback (a ≫ αD) (fibRepP F b')).flip
    rw [← hv] at s₀
    have s₁ : IsPullback (v ≫ pullback.snd a' (fibRepP F b')) (pullback.fst (a ≫ αD) (fibRepP F b'))
        (fibRepP F b') (αA ≫ a') := by
      convert s₀ using 1
      exact wa.symm
    exact (IsPullback.of_right s₁ (by simp only [v, pullback.map, pullback.lift_fst])
      (IsPullback.of_hasPullback a' _).flip).flip
  have := fibration_pullback_fst a' (fibRepP F b')
  have : WeakEquivalence v := IsRightProper.weakEquivalence_of_isPullback hsq
  have e : hPullbackMap F a b a' b' αA αB αD wa wb = φ ≫ v := by
    apply pullback.hom_ext
    · simp only [hPullbackMap_fst, φ, v, pullback.map, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
    · simp only [hPullbackMap_snd, φ, v, pullback.map, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.comp_id]
      rfl
  rw [e]
  infer_instance

/-- **Invariance under weak maps of squares.** For a strict map of commutative squares which is
weak at all four corners, the source square is homotopy cartesian iff the target square is. -/
theorem isHomotopyCartesian_iff_of_weakEquivalence [IsRightProper C]
    {A B D P A' B' D' P' : C} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (a' : A' ⟶ D') (b' : B' ⟶ D') (pa' : P' ⟶ A')
    (pb' : P' ⟶ B') (w' : pa' ≫ a' = pb' ≫ b') (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D')
    (αP : P ⟶ P') (wa : a ≫ αD = αA ≫ a') (wb : b ≫ αD = αB ≫ b')
    (hA : pa ≫ αA = αP ≫ pa') (hB : pb ≫ αB = αP ≫ pb') [WeakEquivalence αA]
    [WeakEquivalence αB] [WeakEquivalence αD] [WeakEquivalence αP] :
    IsHomotopyCartesian F a b pa pb w ↔ IsHomotopyCartesian F a' b' pa' pb' w' := by
  have hH := weakEquivalence_hPullbackMap F a b a' b' αA αB αD wa wb
  have e := comparison_hPullbackMap F a b pa pb w a' b' pa' pb' w' αA αB αD αP wa wb hA hB
  unfold IsHomotopyCartesian
  rw [← weakEquivalence_iff, ← weakEquivalence_iff]
  constructor
  · intro h
    have : WeakEquivalence (αP ≫ comparison F a' b' pa' pb' w') := by rw [← e]; infer_instance
    exact weakEquivalence_of_precomp αP _
  · intro h
    have : WeakEquivalence (comparison F a b pa pb w ≫ hPullbackMap F a b a' b' αA αB αD wa wb) := by
      rw [e]; infer_instance
    exact weakEquivalence_of_postcomp _ (hPullbackMap F a b a' b' αA αB αD wa wb)

lemma hPullbackMap_congr {A B D A' B' D' : C} (a : A ⟶ D) (b : B ⟶ D) (a' : A' ⟶ D')
    (b' : B' ⟶ D') {αA αA' : A ⟶ A'} {αB αB' : B ⟶ B'} {αD αD' : D ⟶ D'}
    (wa : a ≫ αD = αA ≫ a') (wb : b ≫ αD = αB ≫ b') (hA : αA = αA') (hB : αB = αB')
    (hD : αD = αD') :
    hPullbackMap F a b a' b' αA αB αD wa wb =
      hPullbackMap F a b a' b' αA' αB' αD' (hA ▸ hD ▸ wa) (hB ▸ hD ▸ wb) := by
  subst hA hB hD; rfl

/-- **Closure under retracts of squares.** A retract of a homotopy cartesian square is homotopy
cartesian. -/
theorem isHomotopyCartesian_of_retract {A B D P A' B' D' P' : C} (a : A ⟶ D) (b : B ⟶ D)
    (pa : P ⟶ A) (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (a' : A' ⟶ D') (b' : B' ⟶ D')
    (pa' : P' ⟶ A') (pb' : P' ⟶ B') (w' : pa' ≫ a' = pb' ≫ b')
    (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D') (αP : P ⟶ P') (wa : a ≫ αD = αA ≫ a')
    (wb : b ≫ αD = αB ≫ b') (hA : pa ≫ αA = αP ≫ pa') (hB : pb ≫ αB = αP ≫ pb')
    (βA : A' ⟶ A) (βB : B' ⟶ B) (βD : D' ⟶ D) (βP : P' ⟶ P) (wa' : a' ≫ βD = βA ≫ a)
    (wb' : b' ≫ βD = βB ≫ b) (hA' : pa' ≫ βA = βP ≫ pa) (hB' : pb' ≫ βB = βP ≫ pb)
    (rA : αA ≫ βA = 𝟙 A) (rB : αB ≫ βB = 𝟙 B) (rD : αD ≫ βD = 𝟙 D) (rP : αP ≫ βP = 𝟙 P)
    (h : IsHomotopyCartesian F a' b' pa' pb' w') : IsHomotopyCartesian F a b pa pb w := by
  have e := comparison_hPullbackMap F a b pa pb w a' b' pa' pb' w' αA αB αD αP wa wb hA hB
  have e' := comparison_hPullbackMap F a' b' pa' pb' w' a b pa pb w βA βB βD βP wa' wb' hA' hB'
  have R : RetractArrow (comparison F a b pa pb w) (comparison F a' b' pa' pb' w') :=
    { i := CategoryTheory.Arrow.homMk αP (hPullbackMap F a b a' b' αA αB αD wa wb) e.symm
      r := CategoryTheory.Arrow.homMk βP (hPullbackMap F a' b' a b βA βB βD wa' wb') e'.symm
      retract := by
        ext
        · exact rP
        · change hPullbackMap F a b a' b' αA αB αD wa wb ≫
            hPullbackMap F a' b' a b βA βB βD wa' wb' = 𝟙 _
          rw [hPullbackMap_comp, hPullbackMap_congr F a b a b _ _ rA rB rD, hPullbackMap_id] }
  exact MorphismProperty.of_retract (P := weakEquivalences C) R h

end Calculus

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
