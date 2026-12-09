module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Pushforward
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.Category
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.CategoryTopology
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparisonReindex

@[expose] public section

/-!
# May functoriality along strict continuous permutative functors

For a strict continuous permutative functor `F : ContPermFunctor P Q` and a finite pointed set
`(A, a₀)`, **`F.mayMap A a₀ : ContPermFunctor (mayContPermCat P A a₀) (mayContPermCat Q A a₀)`**
pushes a forward May family forward along `F` (subset objects `F(a_S)`, comparison labels
`F(i_{S,T})`), and a total arrow to the arrow with both pushed endpoint families and components
`F(α_S)`. This is the set-level `StrictPermFunctor.pushObj/pushArr` made
continuous in the actual object topology of `MayTop` and the total-arrow topology of `MayArrTop`
(both coherent endpoints retained), with strict identities, composition, unit, tensor and
symmetry (`mayMap`).

* `mayMap_reindex`: strict naturality in every pointed finite-set reindexing `mayReindex d b₀`;
* `mayMap_id`, `mayMap_comp`: functoriality in `F`;
* the formulas `mayMap_ob`, `mayMap_cmpVal`, `mayMap_cv`.

This is category-variable functoriality; reindexing of finite pointed sets is
`mayReindex`.
-/

noncomputable section

open CategoryTheory

universe u

namespace StableAdams.SectionedFibrationClassification

namespace ContPermFunctor

variable {P Q R : ContPermCat.{u}} (F : ContPermFunctor P Q)

/-- The underlying strict permutative functor. -/
def toStrictPerm : StrictPermFunctor P.toPermCat Q.toPermCat where
  obMap := F.obMap
  morMap := F.morMap
  src_morMap := F.src_morMap
  tgt_morMap := F.tgt_morMap
  morMap_ident := F.morMap_ident
  morMap_comp := F.morMap_comp
  obMap_unit := F.obMap_unit
  obMap_tensor := F.obMap_tensor
  morMap_tensor := F.morMap_tensor
  morMap_sym := F.morMap_sym

variable {A : Type} [DecidableEq A] {a₀ : A}

theorem pushObj_unit : F.toStrictPerm.pushObj (MayObj.unitObj P.toPermCat A a₀) =
    MayObj.unitObj Q.toPermCat A a₀ :=
  MayObj.ext_val (fun _ => F.obMap_unit) fun S T h => by
    rw [StrictPermFunctor.pushObj_cmpVal]
    change F.morMap (((ArrowCat.identIso _ (P.tensorOb_unit P.unit).symm).hom : _ ⟶ _) :
      ArrowCat.Hom _ _ _).val = (((ArrowCat.identIso _ (Q.tensorOb_unit Q.unit).symm).hom : _ ⟶ _) :
        ArrowCat.Hom _ _ _).val
    simp only [ArrowCat.identIso]
    rw [F.morMap_ident, F.obMap_unit]

theorem pushObj_tensor (a b : MayObj P.toPermCat A a₀) :
    F.toStrictPerm.pushObj (MayObj.tensor a b) =
      MayObj.tensor (F.toStrictPerm.pushObj a) (F.toStrictPerm.pushObj b) :=
  MayObj.ext_val (fun _ => F.obMap_tensor _ _) fun S T h => by
    rw [StrictPermFunctor.pushObj_cmpVal, MayObj.tensor_cmpVal, MayObj.tensor_cmpVal]
    change F.morMap _ = _
    rw [F.morMap_comp]
    exact ArrowCat.comp_congr Q.toArrowCat (F.morMap_tensor _ _)
      (by rw [F.morMap_tensor, F.morMap_tensor, F.morMap_ident, F.morMap_sym, F.morMap_ident]; rfl) _

variable (A a₀)

theorem continuous_pushObj :
    Continuous fun a : MayTop P A a₀ =>
      (show MayTop Q A a₀ from F.toStrictPerm.pushObj (show MayObj P.toPermCat A a₀ from a)) :=
  continuous_toMayTop _ (fun S => F.continuous_obMap.comp (continuous_ob S))
    (fun S T h => F.continuous_morMap.comp (continuous_cmpVal S T h))

theorem continuous_pushArr :
    Continuous fun f : MayArrTop P A a₀ =>
      (show MayArrTop Q A a₀ from F.toStrictPerm.pushArr (show MayArr P.toPermCat A a₀ from f)) :=
  continuous_toMayArrTop _ ((F.continuous_pushObj A a₀).comp continuous_arrSrc)
    ((F.continuous_pushObj A a₀).comp continuous_arrTgt)
    (fun S => F.continuous_morMap.comp (continuous_cv S))

variable [Fintype A]

/-- **May functoriality**: `F` induces a strict continuous permutative functor of forward May
categories, on objects and on total arrows (both endpoints retained). -/
def mayMap : ContPermFunctor (mayContPermCat P A a₀) (mayContPermCat Q A a₀) where
  obMap a := F.toStrictPerm.pushObj (show MayObj P.toPermCat A a₀ from a)
  morMap f := F.toStrictPerm.pushArr (show MayArr P.toPermCat A a₀ from f)
  continuous_obMap := F.continuous_pushObj A a₀
  continuous_morMap := F.continuous_pushArr A a₀
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := MayArr.ext_cv rfl rfl fun _ => F.morMap_ident _
  morMap_comp f g h := MayArr.ext_cv rfl rfl fun S =>
    (congrArg F.morMap (MayArr.cv_comp (P := P.toPermCat) f g h S)).trans
      ((F.morMap_comp _ _ _).trans (MayArr.cv_comp (P := Q.toPermCat) (F.toStrictPerm.pushArr f)
        (F.toStrictPerm.pushArr g) (congrArg F.toStrictPerm.pushObj h) S).symm)
  obMap_unit := F.pushObj_unit
  obMap_tensor a b := F.pushObj_tensor a b
  morMap_tensor f g := MayArr.ext_cv (F.pushObj_tensor _ _) (F.pushObj_tensor _ _) fun _ =>
    F.morMap_tensor _ _
  morMap_sym a b := MayArr.ext_cv (F.pushObj_tensor _ _) (F.pushObj_tensor _ _) fun _ =>
    F.morMap_sym _ _

theorem mayMap_ob (a : MayObj P.toPermCat A a₀) (S : RigidSubset A a₀) :
    (show MayObj Q.toPermCat A a₀ from (F.mayMap A a₀).obMap a).ob S = F.obMap (a.ob S) := rfl

theorem mayMap_cmpVal (a : MayObj P.toPermCat A a₀) (S T : RigidSubset A a₀) (h : RigidSubset.Disj S T) :
    (show MayObj Q.toPermCat A a₀ from (F.mayMap A a₀).obMap a).cmpVal S T h =
      F.morMap (a.cmpVal S T h) := rfl

theorem mayMap_cv (f : MayArr P.toPermCat A a₀) (S : RigidSubset A a₀) :
    (show MayArr Q.toPermCat A a₀ from (F.mayMap A a₀).morMap f).cv S = F.morMap (f.cv S) := rfl

theorem mayMap_src (f : MayArr P.toPermCat A a₀) :
    (show MayArr Q.toPermCat A a₀ from (F.mayMap A a₀).morMap f).src = (F.mayMap A a₀).obMap f.src :=
  rfl

theorem mayMap_tgt (f : MayArr P.toPermCat A a₀) :
    (show MayArr Q.toPermCat A a₀ from (F.mayMap A a₀).morMap f).tgt = (F.mayMap A a₀).obMap f.tgt :=
  rfl

/-- Functoriality in the identity. -/
theorem mayMap_id : (ContPermFunctor.id P).mayMap A a₀ = ContPermFunctor.id _ :=
  ContPermFunctor.ext
    (funext fun a => MayObj.ext_val (fun _ => rfl) fun _ _ _ => rfl)
    (funext fun f => MayArr.ext_cv (MayObj.ext_val (fun _ => rfl) fun _ _ _ => rfl)
      (MayObj.ext_val (fun _ => rfl) fun _ _ _ => rfl) fun _ => rfl)

/-- Functoriality in composition. -/
theorem mayMap_comp (G : ContPermFunctor Q R) :
    (F.comp G).mayMap A a₀ = (F.mayMap A a₀).comp (G.mayMap A a₀) :=
  ContPermFunctor.ext
    (funext fun a => MayObj.ext_val (fun _ => rfl) fun _ _ _ => rfl)
    (funext fun f => MayArr.ext_cv (MayObj.ext_val (fun _ => rfl) fun _ _ _ => rfl)
      (MayObj.ext_val (fun _ => rfl) fun _ _ _ => rfl) fun _ => rfl)

theorem pushObj_reindexObj {B : Type} [DecidableEq B] (d : A → B) (b₀ : B)
    (a : MayObj P.toPermCat A a₀) :
    F.toStrictPerm.pushObj (MayObj.reindexObj d b₀ a) =
      MayObj.reindexObj d b₀ (F.toStrictPerm.pushObj a) :=
  MayObj.ext_val (fun _ => rfl) fun S T h => by
    rw [StrictPermFunctor.pushObj_cmpVal, reindexObj_cmpVal', reindexObj_cmpVal']
    rfl

/-- **Strict naturality in every pointed finite-set map**: `mayReindex Q d b₀ ∘ F.mayMap A a₀ =
F.mayMap B b₀ ∘ mayReindex P d b₀`. -/
theorem mayMap_reindex {B : Type} [DecidableEq B] [Fintype B] (d : A → B) (b₀ : B) :
    (F.mayMap A a₀).comp (mayReindex Q (a₀ := a₀) d b₀) =
      (mayReindex P (a₀ := a₀) d b₀).comp (F.mayMap B b₀) :=
  ContPermFunctor.ext
    (funext fun a => (F.pushObj_reindexObj A a₀ d b₀ a).symm)
    (funext fun f => MayArr.ext_cv (F.pushObj_reindexObj A a₀ d b₀ _).symm
      (F.pushObj_reindexObj A a₀ d b₀ _).symm fun _ => rfl)

/-! ### Iterated comparisons -/

section It

variable {A : Type} [DecidableEq A] {a₀ : A}

theorem itVal_pushObj (a : MayObj P.toPermCat A a₀) :
    ∀ (l : List {s : A // s ≠ a₀}) (h : l.Nodup),
      itVal (F.toStrictPerm.pushObj a) l h = F.morMap (itVal a l h)
  | [], h => by
    rw [itVal_nil, itVal_nil, F.morMap_ident]
    rfl
  | s :: l, h => by
    rw [itVal_cons, itVal_cons, F.morMap_comp]
    exact ArrowCat.comp_congr Q.toArrowCat rfl
      (by rw [F.morMap_tensor, F.morMap_ident, itVal_pushObj a l]; rfl) _

theorem gammaApp_val_pushObj [LinearOrder A] (a : MayObj P.toPermCat A a₀) (S : RigidSubset A a₀) :
    ((gammaApp (F.toStrictPerm.pushObj a) S : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      F.morMap ((gammaApp a S : _ ⟶ _) : ArrowCat.Hom _ _ _).val := by
  rw [gammaApp_val, gammaApp_val, itVal_pushObj]

end It

end ContPermFunctor

/-! ### Graded functors and the graded coordinate formulas -/

/-- A strict continuous permutative functor of graded topological permutative categories with
graded components `fX i : Xⁱ → X'ⁱ` and monoid homomorphisms `fG i : G_i → G'_i`. -/
structure GradedContPermFunctor (P Q : GradedTPC.{u}) where
  F : ContPermFunctor P.toContPermCat Q.toContPermCat
  fX : ∀ i, P.X i → Q.X i
  fG : ∀ i, P.G i →* Q.G i
  obEquiv_obMap : ∀ a, Q.obEquiv (F.obMap a) = ⟨(P.obEquiv a).1, fX _ (P.obEquiv a).2⟩
  morEquiv_morMap : ∀ m, Q.morEquiv (F.morMap m) =
    ⟨P.morGrade m, show KSpace (Q.X _ × Q.G _) from (fX _ (P.morPt m), fG _ (P.label m))⟩

namespace GradedContPermFunctor

variable {P Q : GradedTPC.{u}} (Φ : GradedContPermFunctor P Q) {n : ℕ}

theorem sigma_map_eq {i j : ℕ} {g : P.G i} {g' : P.G j}
    (h : (⟨i, g⟩ : Σ k, P.G k) = ⟨j, g'⟩) :
    (⟨i, Φ.fG i g⟩ : Σ k, Q.G k) = ⟨j, Φ.fG j g'⟩ := by
  cases h; rfl

theorem sigma_label_morMap (m : P.Mor) :
    (⟨Q.morGrade (Φ.F.morMap m), Q.label (Φ.F.morMap m)⟩ : Σ k, Q.G k) =
      ⟨P.morGrade m, Φ.fG _ (P.label m)⟩ :=
  GradedTPC.sigma_label_of_morEquiv _ (Φ.morEquiv_morMap m)

/-- **The graded coordinate formula on objects**: `F.mayMap` acts on the canonical coordinates
`(I, x, h)` of `Ob 𝒜(𝐧) ≅ ∐_I X^I × G_I^+` by `(I, fX ∘ x, fG ∘ h)`. -/
theorem gradedMayObjEquiv_pushObj (a : MayObj P.toPermCat (Fin (n + 1)) 0) :
    Q.gradedMayObjEquiv n (Φ.F.toStrictPerm.pushObj a) =
      ⟨(P.gradedMayObjEquiv n a).1, fun t => Φ.fX _ ((P.gradedMayObjEquiv n a).2.1 t),
        fun T => Units.map (Φ.fG _) ((P.gradedMayObjEquiv n a).2.2 T)⟩ := by
  refine GradedTPC.gradedObCoord_ext (fun t => ?_) (fun T => ?_)
  · exact Φ.obEquiv_obMap _
  · apply GradedTPC.sigma_units_of_inv
    refine (Q.sigma_hcoord (Φ.F.toStrictPerm.pushObj a) T).trans ?_
    rw [ContPermFunctor.gammaApp_val_pushObj, Φ.sigma_label_morMap]
    refine (Φ.sigma_map_eq (P.sigma_hcoord a T)).symm.trans ?_
    exact congrArg (Sigma.mk _) (Units.coe_map_inv _ _).symm

theorem gradedMayObjEquiv_mayMap (a : MayObj P.toPermCat (Fin (n + 1)) 0) :
    Q.gradedMayObjEquiv n ((Φ.F.mayMap (Fin (n + 1)) 0).obMap a) =
      ⟨(P.gradedMayObjEquiv n a).1, fun t => Φ.fX _ ((P.gradedMayObjEquiv n a).2.1 t),
        fun T => Units.map (Φ.fG _) ((P.gradedMayObjEquiv n a).2.2 T)⟩ :=
  Φ.gradedMayObjEquiv_pushObj a

theorem sigma_hcoord_pushObj (a : MayObj P.toPermCat (Fin (n + 1)) 0) (T : HigherSubsets n) :
    (⟨Q.ρ (Φ.F.toStrictPerm.pushObj a) T.1, Q.hcoord (Φ.F.toStrictPerm.pushObj a) T⟩ :
        Σ i, (Q.G i)ˣ) = ⟨P.ρ a T.1, Units.map (Φ.fG _) (P.hcoord a T)⟩ := by
  apply GradedTPC.sigma_units_of_inv
  refine (Q.sigma_invArrowsToEquiv _ _).trans ?_
  change (⟨Q.morGrade ((gammaApp (Φ.F.toStrictPerm.pushObj a) T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
    Q.label ((gammaApp (Φ.F.toStrictPerm.pushObj a) T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val⟩ :
      Σ i, Q.G i) = _
  rw [ContPermFunctor.gammaApp_val_pushObj, Φ.sigma_label_morMap]
  have h0 : (⟨P.ρ a T.1, Units.val (P.hcoord a T)⁻¹⟩ : Σ i, P.G i) =
      ⟨P.morGrade ((gammaApp a T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val,
        P.label ((gammaApp a T.1 : _ ⟶ _) : ArrowCat.Hom _ _ _).val⟩ :=
    P.sigma_invArrowsToEquiv _ _
  exact (Φ.sigma_map_eq h0).symm.trans (congrArg (Sigma.mk _) (Units.coe_map_inv _ _).symm)

theorem sigma_inv_mul_ucast {a b a' b' : ℕ} (e : b = a) (e' : b' = a') {u : (Q.G a')ˣ} {v : (Q.G b')ˣ}
    {x : (Q.G a)ˣ} {y : (Q.G b)ˣ} (H1 : (⟨a', u⟩ : Σ i, (Q.G i)ˣ) = ⟨a, x⟩)
    (H2 : (⟨b', v⟩ : Σ i, (Q.G i)ˣ) = ⟨b, y⟩) :
    (⟨a', u⁻¹ * Q.ucast e' v⟩ : Σ i, (Q.G i)ˣ) = ⟨a, x⁻¹ * Q.ucast e y⟩ := by
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 H1
  obtain rfl := eq_of_heq h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 H2
  obtain rfl := eq_of_heq h2
  rfl

theorem sigma_inv_mul_ucast_map {a b a' b' : ℕ} (e : b = a) (e' : b' = a') {u : (Q.G a')ˣ}
    {v : (Q.G b')ˣ} {x : (P.G a)ˣ} {y : (P.G b)ˣ}
    (H1 : (⟨a', u⟩ : Σ i, (Q.G i)ˣ) = ⟨a, Units.map (Φ.fG a) x⟩)
    (H2 : (⟨b', v⟩ : Σ i, (Q.G i)ˣ) = ⟨b, Units.map (Φ.fG b) y⟩) :
    (⟨a', u⁻¹ * Q.ucast e' v⟩ : Σ i, (Q.G i)ˣ) = ⟨a, Units.map (Φ.fG a) (x⁻¹ * P.ucast e y)⟩ := by
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 H1
  obtain rfl := eq_of_heq h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 H2
  obtain rfl := eq_of_heq h2
  subst e
  congr 1
  ext
  simp [GradedTPC.ucast]

theorem sigma_cast_map {i j : ℕ} (e : i = j) (v : (P.G i)ˣ) :
    (⟨j, Units.map (Φ.fG j) (Equiv.cast (congrArg (fun i => (P.G i)ˣ) e) v)⟩ : Σ k, (Q.G k)ˣ) =
      ⟨i, Units.map (Φ.fG i) v⟩ := by
  subst e; rfl

theorem gradedMorCoord_ext {p q : Q.GradedMorCoord n}
    (h₁ : ∀ t, (⟨p.1 t, p.2.1.1 t⟩ : Σ i, Q.X i) = ⟨q.1 t, q.2.1.1 t⟩)
    (h₂ : ∀ T : HigherSubsets n, (⟨gradeSum (extGrade p.1) T.1, p.2.1.2 T⟩ : Σ i, (Q.G i)ˣ) =
      ⟨gradeSum (extGrade q.1) T.1, q.2.1.2 T⟩)
    (h₃ : ∀ t, (⟨p.1 t, p.2.2.1 t⟩ : Σ i, Q.G i) = ⟨q.1 t, q.2.2.1 t⟩)
    (h₄ : ∀ T : HigherSubsets n, (⟨gradeSum (extGrade p.1) T.1, p.2.2.2 T⟩ : Σ i, (Q.G i)ˣ) =
      ⟨gradeSum (extGrade q.1) T.1, q.2.2.2 T⟩) : p = q := by
  obtain ⟨f, ⟨x, h⟩, ⟨g, k⟩⟩ := p
  obtain ⟨f', ⟨x', h'⟩, ⟨g', k'⟩⟩ := q
  obtain rfl : f = f' := funext fun t => congrArg Sigma.fst (h₁ t)
  obtain rfl : x = x' := funext fun t => eq_of_heq (Sigma.mk.inj_iff.1 (h₁ t)).2
  obtain rfl : h = h' := funext fun T => eq_of_heq (Sigma.mk.inj_iff.1 (h₂ T)).2
  obtain rfl : g = g' := funext fun t => eq_of_heq (Sigma.mk.inj_iff.1 (h₃ t)).2
  obtain rfl : k = k' := funext fun T => eq_of_heq (Sigma.mk.inj_iff.1 (h₄ T)).2
  rfl

/-- **The graded coordinate formula on total arrows**: `F.mayMap` acts on
`(I, (x, h), (g, k))` by `(I, (fX ∘ x, fG ∘ h), (fG ∘ g, fG ∘ k))`. -/
theorem gradedMayMorEquiv_pushArr (f : MayArr P.toPermCat (Fin (n + 1)) 0) :
    Q.gradedMayMorEquiv n (Φ.F.toStrictPerm.pushArr f) =
      ⟨(P.gradedMayMorEquiv n f).1,
        ((fun t => Φ.fX _ ((P.gradedMayMorEquiv n f).2.1.1 t),
          fun T => Units.map (Φ.fG _) ((P.gradedMayMorEquiv n f).2.1.2 T)),
         (fun t => Φ.fG _ ((P.gradedMayMorEquiv n f).2.2.1 t),
          fun T => Units.map (Φ.fG _) ((P.gradedMayMorEquiv n f).2.2.2 T)))⟩ := by
  have hobj := Φ.gradedMayObjEquiv_pushObj f.src
  refine gradedMorCoord_ext (fun t => ?_) (fun T => ?_) (fun t => ?_) (fun T => ?_)
  · exact Φ.obEquiv_obMap _
  · have := congrArg (fun c : Q.GradedObCoord n => (⟨gradeSum (extGrade c.1) T.1, c.2.2 T⟩ :
      Σ i, (Q.G i)ˣ)) hobj
    exact this
  · exact (Q.sigma_labelAt (Φ.F.morMap (f.cv (single t))) _).trans
      ((Φ.sigma_label_morMap _).trans (Φ.sigma_map_eq (P.sigma_labelAt (f.cv (single t)) _).symm))
  · refine (GradedTPC.sigma_cast_units' (Q.ρ_eq n (Φ.F.toStrictPerm.pushObj f.src) T.1) _).trans ?_
    refine Eq.trans ?_ (Φ.sigma_cast_map (P.ρ_eq n f.src T.1) _).symm
    beta_reduce
    exact Φ.sigma_inv_mul_ucast_map _ _ (Φ.sigma_hcoord_pushObj f.src T) (Φ.sigma_hcoord_pushObj f.tgt T)

theorem gradedMayMorEquiv_mayMap (f : MayArr P.toPermCat (Fin (n + 1)) 0) :
    Q.gradedMayMorEquiv n ((Φ.F.mayMap (Fin (n + 1)) 0).morMap f) =
      ⟨(P.gradedMayMorEquiv n f).1,
        ((fun t => Φ.fX _ ((P.gradedMayMorEquiv n f).2.1.1 t),
          fun T => Units.map (Φ.fG _) ((P.gradedMayMorEquiv n f).2.1.2 T)),
         (fun t => Φ.fG _ ((P.gradedMayMorEquiv n f).2.2.1 t),
          fun T => Units.map (Φ.fG _) ((P.gradedMayMorEquiv n f).2.2.2 T)))⟩ :=
  Φ.gradedMayMorEquiv_pushArr f

end GradedContPermFunctor

end StableAdams.SectionedFibrationClassification
