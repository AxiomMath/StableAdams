module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Category
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SourceSupport
public import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identity and composition of the actual structural section maps `liftTo`

For an arbitrary graded Γ-space `G` with rigid sections `X : RigS G`, finite pointed maps `d : 𝐦 → 𝐧`,
`e : 𝐧 → 𝐤`, a grade `I` and arbitrary rigid supports `U ⊆ 𝐦`, `V ⊆ 𝐧`, `W ⊆ 𝐤` with containing targets
`hd : d_I(U) ⊆ V`, `he : e_{dI}(V) ⊆ W`:

* `liftTo_emb`: `liftTo d ≫ emb V = emb U ≫ d^E` (from `emb_incl` and `lift_emb`), and its underlying-simplex form;
* `imageRS_comp_eq`, `imageRS_id_eq`, `liftTo_comp_le`: the composite containment `(d ≫ e)_I(U) ⊆ W` is derived;
* **`liftTo_comp`**: `liftTo d ≫ liftTo e = liftTo (d ≫ e) ≫ eqToHom (push_comp)`;
* **`liftTo_id`**: `liftTo 𝟙 = eqToHom (push_id)⁻¹`;
* **`structural_comp`**, **`structural_id`**: the realized structural maps `|liftTo|` compose and are unital up to
  the realized grade transports.

Proved by cancelling the actual monomorphism `X.emb ≫ fibVal` and the literal action laws of the Γ-space (the route
of `StableAdams.ArithmeticFractureSquare.RigidReedyU.comp_aux`/`actC_id`, generalized from full supports to arbitrary containing supports); no
lift-composition hypothesis.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedSmashFibration.SectionMaps
open StableAdams.ArithmeticFractureSquare.RigidReedyU

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable {G : GradedGamma.{u}} (X : RigS G)

theorem imageRS_comp_eq {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m)
    (U : RS m) : imageRS (d ≫ e) I U = imageRS e (MonoidGamma.push d I) (imageRS d I U) :=
  RigidSubset.image_comp (d := d.toFun) e.toFun e.map_zero ⟨I.1, I.2⟩ U

theorem imageRS_id_eq {n : ℕ} (I : Vec n) (U : RS n) : imageRS (𝟙 (FinPt.of n)) I U = U :=
  RigidSubset.ext (rigidImage_id U.base_mem)

/-- The derived containment of the composite. -/
theorem liftTo_comp_le {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m)
    {U : RS m} {V : RS n} {W : RS k} (hd : (imageRS d I U).carrier ⊆ V.carrier)
    (he : (imageRS e (MonoidGamma.push d I) V).carrier ⊆ W.carrier) :
    (imageRS (d ≫ e) I U).carrier ⊆ W.carrier := by
  rw [imageRS_comp_eq]
  exact (rigidImage_mono hd).trans he

theorem liftTo_id_le {m : ℕ} (I : Vec m) (U : RS m) : (imageRS (𝟙 (FinPt.of m)) I U).carrier ⊆ U.carrier := by
  rw [imageRS_id_eq]

/-- **The embedding square of `liftTo`** for every containing target. -/
theorem liftTo_emb {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) (V : RS n)
    (h : (imageRS d I U).carrier ⊆ V.carrier) :
    liftTo X d I U V h ≫ X.emb n (MonoidGamma.push d I) V = X.emb m I U ≫ G.fiberAct d I := by
  rw [liftTo, Category.assoc, X.emb_incl, X.lift_emb]

@[reassoc] theorem liftTo_emb_val {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) (V : RS n)
    (h : (imageRS d I U).carrier ⊆ V.carrier) :
    liftTo X d I U V h ≫ X.emb n (MonoidGamma.push d I) V ≫ fibVal G n (MonoidGamma.push d I) =
      X.emb m I U ≫ fibVal G m I ≫ PtSSet.toSSet.map (G.E.obj.map d) := by
  rw [← Category.assoc, liftTo_emb, Category.assoc, fiberAct_fibVal]

theorem eqToHom_emb_val {n : ℕ} {J J' : Vec n} (e : J = J') (S : RS n) :
    eqToHom (congrArg (fun J => (X.sec n J).obj S) e) ≫ X.emb n J' S ≫ fibVal G n J' =
      X.emb n J S ≫ fibVal G n J := by
  subst e
  exact Category.id_comp _

/-- **Composition of the actual structural section maps.** -/
theorem liftTo_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m)
    (U : RS m) (V : RS n) (W : RS k) (hd : (imageRS d I U).carrier ⊆ V.carrier)
    (he : (imageRS e (MonoidGamma.push d I) V).carrier ⊆ W.carrier) :
    liftTo X d I U V hd ≫ liftTo X e (MonoidGamma.push d I) V W he =
      liftTo X (d ≫ e) I U W (liftTo_comp_le d e I hd he) ≫
        eqToHom (congrArg (fun J => (X.sec k J).obj W) (MonoidGamma.push_comp d e I)) := by
  refine (cancel_mono (X.emb k (MonoidGamma.push e (MonoidGamma.push d I)) W ≫
    fibVal G k (MonoidGamma.push e (MonoidGamma.push d I)))).1 ?_
  simp only [Category.assoc]
  rw [liftTo_emb_val, liftTo_emb_val_assoc, eqToHom_emb_val X (MonoidGamma.push_comp d e I) W, liftTo_emb_val,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- **Identity of the actual structural section maps.** -/
theorem liftTo_id {m : ℕ} (I : Vec m) (U : RS m) :
    liftTo X (𝟙 (FinPt.of m)) I U U (liftTo_id_le I U) =
      eqToHom (congrArg (fun J => (X.sec m J).obj U) (MonoidGamma.push_id I).symm) := by
  refine (cancel_mono (X.emb m (MonoidGamma.push (𝟙 _) I) U ≫ fibVal G m (MonoidGamma.push (𝟙 _) I))).1 ?_
  rw [liftTo_emb_val, eqToHom_emb_val X (MonoidGamma.push_id I).symm U, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm.trans (Category.assoc _ _ _)

/-- **Composition of the realized structural section maps.** -/
theorem structural_comp {m n k : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (e : FinPt.of n ⟶ FinPt.of k) (I : Vec m)
    (U : RS m) (V : RS n) (W : RS k) (hd : (imageRS d I U).carrier ⊆ V.carrier)
    (he : (imageRS e (MonoidGamma.push d I) V).carrier ⊆ W.carrier) :
    (StableAdams.BlockQuotientDescent.structural X e (MonoidGamma.push d I) V W he).comp
        (StableAdams.BlockQuotientDescent.structural X d I U V hd) =
      (SSet.toTop.map (eqToHom (congrArg (fun J => (X.sec k J).obj W) (MonoidGamma.push_comp d e I)))).hom.comp
        (StableAdams.BlockQuotientDescent.structural X (d ≫ e) I U W (liftTo_comp_le d e I hd he)) := by
  simp only [StableAdams.BlockQuotientDescent.structural]
  rw [← TopCat.hom_comp, ← TopCat.hom_comp, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    liftTo_comp]

/-- **Identity of the realized structural section maps.** -/
theorem structural_id {m : ℕ} (I : Vec m) (U : RS m) :
    StableAdams.BlockQuotientDescent.structural X (𝟙 (FinPt.of m)) I U U (liftTo_id_le I U) =
      (SSet.toTop.map (eqToHom (congrArg (fun J => (X.sec m J).obj U) (MonoidGamma.push_id I).symm))).hom := by
  simp only [StableAdams.BlockQuotientDescent.structural]
  rw [liftTo_id]

end StableAdams.SectionedFibrationClassification.CBar
