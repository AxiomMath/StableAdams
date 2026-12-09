module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.RestrictionTrivialFibration
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.RelativeFunctorCategory
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.UniversalProperty
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedCurry
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Descent of a relative bifunctor through the full localizations, in each variable

For relative categories `(A, W)`, `(B, V)`, `(C, U)` and a functor `F : A × B ⥤ C` sending
`W × V` into `U`, this file builds the curried bifunctor
`descF F : L(A, W) ⟶ Fun(L(B, V), L(C, U))` on the full (hammock) localizations, by the proved
functor-quasicategory universal property applied twice (`hammockUP`).

* `pairN F : N B ⊗ N A ⟶ N C`, the nerve of `F` through the pairing of strings;
* `cur1 F = curry(pairN F ≫ ℓ_C) : N A ⟶ Fun(N B, L C)`; its vertex at `a` is
  `N(F(a, −)) ≫ ℓ_C` (`cur1_vertex`), so it lands in `Fun_V(N B, L C)` (`cur1_marked`), and it
  sends every `W`-arrow to an equivalence edge (`cur1_edge`, componentwise `ℓ_C F(w, 𝟙)`);
* `cur2 F = cur1 F ≫ inner`, with `inner` the chosen inverse of the restriction
  `Fun(L B, L C) ⟶ Fun_V(N B, L C)`; it inverts `W` (`cur2_marked`);
* **`descF F`**: the vertex of `Fun(L A, Fun(L B, L C))` obtained from `cur2 F` by the chosen
  inverse of the restriction `Fun(L A, E) ⟶ Fun_W(N A, E)`, `E = Fun(L B, L C)`;
* **`bifunctor_descent`**: both restrictions recover the actual functor up to explicit
  `J`-homotopies — restricting `inner` along `ℓ_B` recovers `cur1 F`, and restricting `descF F`
  along `ℓ_A` recovers `cur2 F`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

section Generic

variable {A : Type (max u v)} [Category.{v} A] {B : Type (max u v)} [Category.{v} B]
  {C : Type (max u v)} [Category.{v} C]
  (W : MorphismProperty A) (V : MorphismProperty B) (U : MorphismProperty C)

/-- **The nerve of a bifunctor**, `N B ⊗ N A ⟶ N C`, `(y, x) ↦ (x, y) ⋙ F`. -/
def pairN (F : A × B ⥤ C) : nerve B ⊗ nerve A ⟶ nerve C where
  app _ := TypeCat.ofHom fun p => Functor.prod' p.2 p.1 ⋙ F
  naturality _ _ _ := rfl

lemma pairN_yoneda (F : A × B ⥤ C) {n : ℕ} (g : (Δ[n] : SSet.{max u v}) ⟶ nerve B)
    (h : (Δ[n] : SSet.{max u v}) ⟶ nerve A) :
    SSet.yonedaEquiv (lift g h ≫ pairN F) =
      (Functor.prod' (SSet.yonedaEquiv h : ComposableArrows A n)
        (SSet.yonedaEquiv g : ComposableArrows B n) ⋙ F : ComposableArrows C n) := rfl

variable [U.IsMultiplicative]

/-- **The first currying** `N A ⟶ Fun(N B, L C)` of `ℓ_C ∘ N F`. -/
def cur1 (F : A × B ⥤ C) : nerve A ⟶ Fun (nerve B) (LL U) := curryM (pairN F ≫ ell U)

/-- The vertex of `cur1 F` at `a` is `N(F(a, −)) ≫ ℓ_C`. -/
lemma cur1_vertex (F : A × B ⥤ C) (a : A) :
    (cur1 U F).app (op ⦋0⦌) (nerveEquiv.symm a : (nerve A) _⦋0⦌) =
      CTest.toV (nerveF (Prod.sectR a B ⋙ F) ≫ ell U) := by
  change (nerve B ◁ SSet.yonedaEquiv.symm _) ≫ pairN F ≫ ell U =
    fst (nerve B) Δ[0] ≫ nerveF (Prod.sectR a B ⋙ F) ≫ ell U
  rw [← Category.assoc, ← Category.assoc]
  congr 1

/-- The components of `cur1 F` on a string `σ` of `A` at a vertex `b` are `ℓ_C` of `F(σ, 𝟙_b)`. -/
lemma cur1_component (F : A × B ⥤ C) {n : ℕ} (σ : (nerve A) _⦋n⦌) (b : B) :
    (evalAt (nerveEquiv.symm b : (nerve B) _⦋0⦌)).app _ ((cur1 U F).app _ σ) =
      (ell U).app (op ⦋n⦌) (Functor.prod' (σ : ComposableArrows A n)
        ((Functor.const _).obj b) ⋙ F : ComposableArrows C n) := by
  change SSet.yonedaEquiv (lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm _) (𝟙 _) ≫
    (nerve B ◁ SSet.yonedaEquiv.symm σ) ≫ pairN F ≫ ell U) = _
  rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, lift_whiskerLeft,
    Category.id_comp, pairN_yoneda, yoneda_const_vertex, Equiv.apply_symm_apply]

variable {W V U}

omit [U.IsMultiplicative] in
/-- The sections `F(a, −)` are relative. -/
lemma sectR_rel [W.IsMultiplicative] {F : A × B ⥤ C} (hF : W.prod V ≤ U.inverseImage F) (a : A)
    {b b' : B} (g : b ⟶ b') (hg : V g) : U ((Prod.sectR a B ⋙ F).map g) :=
  hF _ ⟨W.id_mem a, hg⟩

/-- **Every vertex of `cur1 F` inverts `V`.** -/
lemma cur1_marked [W.IsMultiplicative] {F : A × B ⥤ C} (hF : W.prod V ≤ U.inverseImage F)
    (y : (nerve A) _⦋0⦌) : IsMarked (nerve B) (markN V) (LL U) ((cur1 U F).app _ y) := by
  rw [show y = nerveEquiv.symm (nerveEquiv y) from (Equiv.symm_apply_apply _ _).symm, cur1_vertex]
  intro w hw
  rw [toV_onEdge (K := nerve B) (D := LL U)]
  have h := StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ell_isEquivEdge (W := U)
    ((Prod.sectR (nerveEquiv y) B ⋙ F).map (w : ComposableArrows B 1).hom)
    (sectR_rel hF _ _ hw)
  refine (isEquivEdge_congr _ _ ?_).1 h
  change (ell U).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((Prod.sectR (nerveEquiv y) B ⋙ F).map (w : ComposableArrows B 1).hom)) =
    (ell U).app (op ⦋1⦌) ((w : ComposableArrows B 1) ⋙ (Prod.sectR (nerveEquiv y) B ⋙ F))
  congr 1
  rw [← ComposableArrows.mk₁_hom ((w : ComposableArrows B 1) ⋙ (Prod.sectR (nerveEquiv y) B ⋙ F))]
  rfl

omit [U.IsMultiplicative] in
/-- The string `(w, 𝟙_b) ⋙ F` is the single arrow `F(w, 𝟙_b)`. -/
lemma chain_eq (F : A × B ⥤ C) (w : ComposableArrows A 1) (b : B) :
    Functor.prod' w ((Functor.const _).obj b) ⋙ F =
      ComposableArrows.mk₁ (F.map (show (w.left, b) ⟶ (w.right, b) from (w.hom, 𝟙 b))) := by
  rw [← ComposableArrows.mk₁_hom (Functor.prod' w ((Functor.const _).obj b) ⋙ F)]
  rfl

/-- **`cur1 F` sends every `W`-arrow to an equivalence edge** of `Fun(N B, L C)`. -/
lemma cur1_edge [V.IsMultiplicative] {F : A × B ⥤ C} (hF : W.prod V ≤ U.inverseImage F)
    (w : (nerve A) _⦋1⦌) (hw : w ∈ markN W) :
    IsEquivEdge (SSet.Edge.mk' ((cur1 U F).app _ w)) := by
  refine isEquivEdge_of_pointwise ((cur1 U F).app _ w : nerve B ⊗ Δ[1] ⟶ LL U) fun x => ?_
  rw [show x = nerveEquiv.symm (nerveEquiv x) from (Equiv.symm_apply_apply _ _).symm,
    cur1_component]
  have hm : (W.prod V) (show ((w : ComposableArrows A 1).left, nerveEquiv x) ⟶
      ((w : ComposableArrows A 1).right, nerveEquiv x) from
      ((w : ComposableArrows A 1).hom, 𝟙 (nerveEquiv x))) := ⟨hw, V.id_mem _⟩
  have h := StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ell_isEquivEdge (W := U) _ (hF _ hm)
  refine (isEquivEdge_congr _ _ ?_).1 h
  exact congrArg ((ell U).app (op ⦋1⦌)) (chain_eq F (w : ComposableArrows A 1) (nerveEquiv x)).symm

/-- `cur1 F` as a map into `Fun_V(N B, L C)`. -/
def cur1M [W.IsMultiplicative] {F : A × B ⥤ C} (hF : W.prod V ≤ U.inverseImage F) :
    nerve A ⟶ (markedFun (nerve B) (markN V) (LL U) : SSet.{max u v}) :=
  Subcomplex.lift (cur1 U F) (by
    rintro Z _ ⟨σ, rfl⟩
    exact (lift_cond_iff (nerve B) (markN V) (LL U) (cur1 U F)).2 (cur1_marked hF) Z σ)

@[reassoc (attr := simp)]
lemma cur1M_ι [W.IsMultiplicative] {F : A × B ⥤ C} (hF : W.prod V ≤ U.inverseImage F) :
    cur1M hF ≫ (markedFun (nerve B) (markN V) (LL U)).ι = cur1 U F := rfl

/-- An edge of a full subcomplex is an equivalence edge when its image is. -/
lemma isEquivEdge_sub.{w} {K E : SSet.{w}} [E.Quasicategory] {M : (Fun K E).Subcomplex}
    [(M : SSet.{w}).Quasicategory] (hM : CTest.IsFull M) (σ : (M : SSet.{w}) _⦋1⦌)
    (h : IsEquivEdge (SSet.Edge.mk' (X := Fun K E) σ.1)) :
    IsEquivEdge (SSet.Edge.mk' σ) := by
  have h' := StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty.isEquivEdge_of_sub hM σ (𝟙 ⦋1⦌)
    ((isEquivEdge_congr _ _ (by rw [op_id, Functor.map_id_apply])).1 h)
  exact (isEquivEdge_congr _ _ (by rw [op_id, Functor.map_id_apply])).1 h'

variable (V U) in
/-- **The inner inverse**: the chosen inverse of the restriction `Fun(L B, L C) ⟶ Fun_V(N B, L C)`
(`hammockUP`). -/
def inner [V.IsMultiplicative] :
    (markedFun (nerve B) (markN V) (LL U) : SSet.{max u v}) ⟶ Fun (LL V) (LL U) :=
  Classical.choose (StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty.hammockUP V (LL U))

/-- **The second currying** `N A ⟶ Fun(L B, L C)`. -/
def cur2 [W.IsMultiplicative] [V.IsMultiplicative] {F : A × B ⥤ C}
    (hF : W.prod V ≤ U.inverseImage F) : nerve A ⟶ Fun (LL V) (LL U) :=
  cur1M hF ≫ inner V U

/-- **`cur2 F` inverts `W`.** -/
lemma cur2_marked [W.IsMultiplicative] [V.IsMultiplicative] {F : A × B ⥤ C}
    (hF : W.prod V ≤ U.inverseImage F) :
    IsMarked (nerve A) (markN W) (Fun (LL V) (LL U)) (CTest.toV (cur2 hF)) := by
  intro w hw
  rw [toV_onEdge (K := nerve A) (D := Fun (LL V) (LL U))]
  have h1 : IsEquivEdge (SSet.Edge.mk' ((cur1M hF).app _ w)) :=
    isEquivEdge_sub (CTest.isFull_marked _ _ _) _ (cur1_edge hF w hw)
  exact (isEquivEdge_congr ((SSet.Edge.mk' ((cur1M hF).app _ w)).map (inner V U))
    (SSet.Edge.mk' ((cur2 hF).app _ w)) rfl).1
    (isEquivEdge_map (inner V U) h1)

/-- `cur2 F` as a vertex of `Fun_W(N A, Fun(L B, L C))`. -/
def cur2V [W.IsMultiplicative] [V.IsMultiplicative] {F : A × B ⥤ C}
    (hF : W.prod V ≤ U.inverseImage F) :
    (markedFun (nerve A) (markN W) (Fun (LL V) (LL U)) : SSet.{max u v}) _⦋0⦌ :=
  ⟨CTest.toV (cur2 hF), fun k => by
    rw [show k = 0 from Subsingleton.elim _ _, vertexAt_zero]; exact cur2_marked hF⟩

variable (W V U) in
/-- **The outer inverse**: the chosen inverse of the restriction
`Fun(L A, Fun(L B, L C)) ⟶ Fun_W(N A, Fun(L B, L C))` (`hammockUP`). -/
def outer [W.IsMultiplicative] [V.IsMultiplicative] :
    (markedFun (nerve A) (markN W) (Fun (LL V) (LL U)) : SSet.{max u v}) ⟶
      Fun (LL W) (Fun (LL V) (LL U)) :=
  Classical.choose (StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty.hammockUP W (Fun (LL V) (LL U)))

/-- **The descended bifunctor** `L(A, W) ⟶ Fun(L(B, V), L(C, U))`, as a vertex of
`Fun(L A, Fun(L B, L C))`. -/
def descV [W.IsMultiplicative] [V.IsMultiplicative] {F : A × B ⥤ C}
    (hF : W.prod V ≤ U.inverseImage F) : (Fun (LL W) (Fun (LL V) (LL U))) _⦋0⦌ :=
  (outer W V U).app _ (cur2V hF)

/-- **The descended bifunctor** `L(A, W) ⟶ Fun(L(B, V), L(C, U))`. -/
def descF [W.IsMultiplicative] [V.IsMultiplicative] {F : A × B ⥤ C}
    (hF : W.prod V ≤ U.inverseImage F) : LL W ⟶ Fun (LL V) (LL U) :=
  lift (𝟙 _) (RelNerve.toPt _) ≫ (descV hF : LL W ⊗ Δ[0] ⟶ Fun (LL V) (LL U))

/-- **The descended bifunctor, uncurried**: `L(B, V) ⊗ L(A, W) ⟶ L(C, U)`. -/
def descU [W.IsMultiplicative] [V.IsMultiplicative] {F : A × B ⥤ C}
    (hF : W.prod V ≤ U.inverseImage F) : LL V ⊗ LL W ⟶ LL U :=
  uncurryM (descF hF)

/-- **Descent of a relative bifunctor in both variables through the full localizations**: the
restriction `ℓ_B^*` composed with the chosen inner inverse recovers `cur1 F = curry(ℓ_C ∘ N F)` up to
a `J`-homotopy, and the restriction `ℓ_A^*` of the descended bifunctor `descV F` is `J`-homotopic to
`cur2 F` in `Fun_W(N A, Fun(L B, L C))`; both inverses are inverses of the restrictions up to
`J`-homotopies on the whole functor quasicategories. -/
theorem bifunctor_descent [W.IsMultiplicative] [V.IsMultiplicative] {F : A × B ⥤ C}
    (hF : W.prod V ≤ U.inverseImage F) :
    Nonempty (JHomotopy (cur1M hF ≫ inner V U ≫ resL V (LL U)) (cur1M hF)) ∧
    Nonempty (JHomotopy (SSet.yonedaEquiv.symm (cur2V hF) ≫ outer W V U ≫
        resL W (Fun (LL V) (LL U))) (SSet.yonedaEquiv.symm (cur2V hF))) ∧
    Nonempty (JHomotopy (resL V (LL U) ≫ inner V U) (𝟙 _)) ∧
    Nonempty (JHomotopy (inner V U ≫ resL V (LL U)) (𝟙 _)) ∧
    Nonempty (JHomotopy (resL W (Fun (LL V) (LL U)) ≫ outer W V U) (𝟙 _)) ∧
    Nonempty (JHomotopy (outer W V U ≫ resL W (Fun (LL V) (LL U))) (𝟙 _)) := by
  obtain ⟨hi₁, hi₂⟩ := Classical.choose_spec (StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty.hammockUP V (LL U))
  obtain ⟨ho₁, ho₂⟩ := Classical.choose_spec (StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty.hammockUP W (Fun (LL V) (LL U)))
  obtain ⟨Hi⟩ := hi₂
  obtain ⟨Ho⟩ := ho₂
  refine ⟨⟨JHomotopy.mk (CTest.JHomotopy.pre Hi (cur1M hF)).H
      (CTest.JHomotopy.pre Hi (cur1M hF)).h₀
      ((CTest.JHomotopy.pre Hi (cur1M hF)).h₁.trans (Category.comp_id _))⟩,
    ⟨JHomotopy.mk (CTest.JHomotopy.pre Ho (SSet.yonedaEquiv.symm (cur2V hF))).H
      (CTest.JHomotopy.pre Ho (SSet.yonedaEquiv.symm (cur2V hF))).h₀
      ((CTest.JHomotopy.pre Ho (SSet.yonedaEquiv.symm (cur2V hF))).h₁.trans (Category.comp_id _))⟩,
    hi₁, ⟨Hi⟩, ho₁, ⟨Ho⟩⟩

end Generic

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
