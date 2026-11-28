module

public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.ExchangeIso
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedSubobject
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedCurry
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
import StableAdams.AlgebraicTopology.Quasicategory.Functor.PointwiseEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Core restriction: transfer of lifting problems

For a quasicategory `X`, write `M(K) ⊆ X^K` for the full simplicial subset on the maps `K → X` sending
every edge to an equivalence. Maps `C → M(K)` are the maps `K × C → X` whose edges `w × {c}` are
equivalences, and (pointwise criterion) maps `K → 𝓕(B, X)` are the maps `B × K → X` whose edges
`{b} × w` are equivalences. Consequently a lifting problem of `h : K' → K` against the core restriction
`𝓕(B, X) → 𝓕(A, X)` along `i : A → B` is a lifting problem of `i` against `M(K) → M(K')`.

Supporting API for `quasicategory-core-restriction-and-spine`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CoreRes

open SSet FunComplex QCat PW MarkedFun Core

variable (X : SSet.{u}) [X.Quasicategory]

/-- **`M(K)`**: maps `K → X` sending every edge to an equivalence. -/
abbrev M (K : SSet.{u}) : (Fun K X).Subcomplex := markedFun K Set.univ X

/-- The degenerate edge at a vertex. -/
abbrev dg {C : SSet.{u}} (c : C _⦋0⦌) : C _⦋1⦌ := C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c

omit [X.Quasicategory] in
lemma uncurry_restr {K K' C : SSet.{u}} (f : C ⟶ mapObj K X) (h : K' ⟶ K) :
    uncurryM (f ≫ ProductCone.restr (X := X) h) = (h ▷ C) ≫ uncurryM f := by
  ext U ⟨k, c⟩
  rfl

omit [X.Quasicategory] in
lemma onEdge_eq_uncurry {K C : SSet.{u}} (g : C ⟶ Fun K X) (c : C _⦋0⦌) (w : K _⦋1⦌) :
    onEdge K X (g.app _ c) w = (uncurryM g).app _ (pairS w (dg c)) := by
  change (g.app _ c : K ⊗ Δ[0] ⟶ X).app _ (w, _) = (g.app _ (C.map _ c) : K ⊗ Δ[1] ⟶ X).app _ (w, idS _)
  rw [NatTrans.naturality_apply g]
  change _ = (g.app _ c : K ⊗ Δ[0] ⟶ X).app _ (w, (SSet.stdSimplex.map _).app _ (idS _))
  congr 2

/-- The marking condition on maps `K × C → X`. -/
def IsMk {K C : SSet.{u}} (G : K ⊗ C ⟶ X) : Prop :=
  ∀ (c : C _⦋0⦌) (w : K _⦋1⦌), IsEquivEdge (SSet.Edge.mk' (G.app _ (pairS w (dg c))))

/-- **Maps `C → M(K)` are marked maps `K × C → X`.** -/
noncomputable def E1 (K C : SSet.{u}) : (C ⟶ (M X K : SSet.{u})) ≃ {G : K ⊗ C ⟶ X // IsMk X G} where
  toFun g := ⟨uncurryM (g ≫ (M X K).ι), fun c w => by
    rw [← onEdge_eq_uncurry]
    have := (g.app _ c).2 0
    rw [vertexAt_zero] at this
    exact this w (Set.mem_univ w)⟩
  invFun G := Subcomplex.lift (curryM G.1) (by
    rintro U _ ⟨x, rfl⟩
    refine (lift_cond_iff K Set.univ X _).2 (fun c w _ => ?_) U x
    rw [onEdge_eq_uncurry, uncurry_curry]
    exact G.2 c w)
  left_inv g := (cancel_mono (M X K).ι).1 ((Subcomplex.lift_ι _ _).trans (curry_uncurry _))
  right_inv G := Subtype.ext ((congrArg uncurryM (Subcomplex.lift_ι _ _)).trans (uncurry_curry _))

lemma E1_val {K C : SSet.{u}} (g : C ⟶ (M X K : SSet.{u})) : (E1 X K C g).1 = uncurryM (g ≫ (M X K).ι) := rfl

lemma E1_comp {K C C' : SSet.{u}} (c' : C' ⟶ C) (g : C ⟶ (M X K : SSet.{u})) :
    (E1 X K C' (c' ≫ g)).1 = (K ◁ c') ≫ (E1 X K C g).1 := by
  rw [E1_val, E1_val, Category.assoc, uncurry_comp]

/-- **Restriction `M(K) → M(K')`.** -/
noncomputable def resM {K K' : SSet.{u}} (h : K' ⟶ K) : (M X K : SSet.{u}) ⟶ (M X K' : SSet.{u}) :=
  Subcomplex.lift ((M X K).ι ≫ ProductCone.restr (X := X) h) (by
    rintro U _ ⟨f, rfl⟩ k w _
    change IsEquivEdge (SSet.Edge.mk' (onEdge K' X ((Fun K' X).map _ ((ProductCone.restr (X := X) h).app U f.1)) w))
    rw [← NatTrans.naturality_apply]
    exact f.2 k (h.app _ w) (Set.mem_univ _))

lemma E1_res {K K' C : SSet.{u}} (h : K' ⟶ K) (g : C ⟶ (M X K : SSet.{u})) :
    (E1 X K' C (g ≫ resM X h)).1 = (h ▷ C) ≫ (E1 X K C g).1 := by
  rw [E1_val, E1_val]
  exact uncurry_restr X (g ≫ (M X K).ι) h

/-- **Maps `K → 𝓕(B, X)` are marked maps `B × K → X`** (pointwise criterion). -/
noncomputable def E2 (K B : SSet.{u}) : (K ⟶ (core (Fun B X) : SSet.{u})) ≃
    {G : B ⊗ K ⟶ X // ∀ (b : B _⦋0⦌) (w : K _⦋1⦌), IsEquivEdge (SSet.Edge.mk' (G.app _ (pairS (dg b) w)))} where
  toFun g := ⟨uncurryM (g ≫ (core (Fun B X)).ι), fun b w => by
    have h0 := (g.app _ w).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h0
    have := (isEquivEdge_fun_iff _).1 h0 b
    let gw : B ⊗ Δ[1] ⟶ X := (g.app _ w).1
    exact MarkedRect.isEquivEdge_of_eq (evalAt_edge X B b gw) this⟩
  invFun G := Subcomplex.lift (curryM G.1) (by
    rintro U _ ⟨x, rfl⟩ α
    rw [← NatTrans.naturality_apply]
    refine (isEquivEdge_fun_iff _).2 fun b => ?_
    let cw : B ⊗ Δ[1] ⟶ X := (curryM G.1).app _ (K.map α.op x)
    refine MarkedRect.isEquivEdge_of_eq (evalAt_edge X B b cw).symm ?_
    refine MarkedRect.isEquivEdge_of_eq ?_ (G.2 b (K.map α.op x))
    change _ = G.1.app _ (pairS (dg b) ((SSet.yonedaEquiv.symm (K.map α.op x)).app _ (idS _)))
    exact congrArg (fun y => G.1.app _ (pairS (X := B) (Y := K) (dg b) y))
      (SSet.yonedaEquiv_symm_app_id (K.map α.op x)).symm)
  left_inv g := (cancel_mono (core (Fun B X)).ι).1 ((Subcomplex.lift_ι _ _).trans (curry_uncurry _))
  right_inv G := Subtype.ext ((congrArg uncurryM (Subcomplex.lift_ι _ _)).trans (uncurry_curry _))

lemma E2_val {K B : SSet.{u}} (g : K ⟶ (core (Fun B X) : SSet.{u})) :
    (E2 X K B g).1 = uncurryM (g ≫ (core (Fun B X)).ι) := rfl

lemma E2_comp {K K' B : SSet.{u}} (h' : K' ⟶ K) (g : K ⟶ (core (Fun B X) : SSet.{u})) :
    (E2 X K' B (h' ≫ g)).1 = (B ◁ h') ≫ (E2 X K B g).1 := by
  rw [E2_val, E2_val, Category.assoc, uncurry_comp]

/-- **Core restriction** `𝓕(B, X) → 𝓕(A, X)`. -/
noncomputable abbrev cr {A B : SSet.{u}} (i : A ⟶ B) : (core (Fun B X) : SSet.{u}) ⟶ (core (Fun A X) : SSet.{u}) :=
  coreMap (ProductCone.restr (X := X) i)

lemma E2_cr {A B K : SSet.{u}} (i : A ⟶ B) (g : K ⟶ (core (Fun B X) : SSet.{u})) :
    (E2 X K A (g ≫ cr X i)).1 = (i ▷ K) ≫ (E2 X K B g).1 := by
  rw [E2_val, E2_val, Category.assoc, coreMap_ι, ← Category.assoc]
  exact uncurry_restr X (g ≫ (core (Fun B X)).ι) i

/-- **Transfer**: if `i` lifts against `M(K) → M(K')`, then `h` lifts against core restriction along `i`. -/
theorem transfer {A B K K' : SSet.{u}} (i : A ⟶ B) (h : K' ⟶ K) [HasLiftingProperty i (resM X h)] :
    HasLiftingProperty h (cr X i) := by
  constructor
  intro t b sq
  let T := (E2 X K' B t).1
  let Bm := (E2 X K A b).1
  have w0 : (i ▷ K') ≫ T = (A ◁ h) ≫ Bm := by
    have := congrArg (fun g => (E2 X K' A g).1) sq.w
    simp only [E2_cr, E2_comp] at this
    exact this
  let t' := (E1 X K' B).symm ⟨(β_ K' B).hom ≫ T, fun c w => (E2 X K' B t).2 c w⟩
  let b' := (E1 X K A).symm ⟨(β_ K A).hom ≫ Bm, fun c w => (E2 X K A b).2 c w⟩
  have sq' : b' ≫ resM X h = i ≫ t' := by
    apply (E1 X K' A).injective
    apply Subtype.ext
    rw [E1_res, E1_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (h ▷ A) ≫ (β_ K A).hom ≫ Bm = (K' ◁ i) ≫ (β_ K' B).hom ≫ T
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, ← Category.assoc,
      BraidedCategory.braiding_naturality_right, Category.assoc, Category.assoc, w0]
  let sq2 := CommSq.mk sq'
  let l' := sq2.lift
  let l := (E2 X K B).symm ⟨(β_ B K).hom ≫ (E1 X K B l').1, fun c w => (E1 X K B l').2 c w⟩
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (E2 X K' B).injective
    apply Subtype.ext
    rw [E2_comp, Equiv.apply_symm_apply]
    change (B ◁ h) ≫ (β_ B K).hom ≫ (E1 X K B l').1 = T
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, ← E1_res,
      sq2.fac_right, Equiv.apply_symm_apply, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  · apply (E2 X K A).injective
    apply Subtype.ext
    rw [E2_cr, Equiv.apply_symm_apply]
    change (i ▷ K) ≫ (β_ B K).hom ≫ (E1 X K B l').1 = Bm
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc, ← E1_comp,
      sq2.fac_left, Equiv.apply_symm_apply, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

end CoreRes

end StableAdams.SectionedFibrationClassification
