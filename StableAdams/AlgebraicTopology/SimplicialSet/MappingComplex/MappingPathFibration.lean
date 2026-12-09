module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.LastVertex
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.CurryEvaluation
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.MarkedRestriction
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber
public import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionFibration
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.FullKanComplex
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.PathEvaluation
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction and the mapping path object

For a Kan complex `B`:

* restriction `B^V → B^U` along a monomorphism is a Kan fibration (a horn problem is an extension
  along the anodyne pushout-product of `U ↪ V` with the horn), and along an anodyne monomorphism it
  lifts every monomorphism;
* `e₁ : B^I → B` lifts every monomorphism (`{1} ↪ Δ[1]` is anodyne), so its base change
  `p : E_λ → A` does too;
* for `A` also Kan, `q : E_λ → B` is a Kan fibration (fill the `A`-coordinate in `A`, then the path
  along the anodyne pushout-product of `∂Δ[1] ↪ Δ[1]` with the horn), and when `λ` is a weak
  equivalence it is one too (`p s = 1`, `q s = λ`, two-out-of-three): a trivial Kan fibration;
* hence relative homotopies to `λ` extend along any monomorphism.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace MapPathT

open SSet SSet.modelCategoryQuillen FunComplex PW

lemma anodyne_of_rightAnodyne {X Y : SSet.{u}} {j : X ⟶ Y} (hj : rightAnodyne j) : anodyneExtensions j := by
  intro E S p hp
  apply hj p
  intro A B k hk
  obtain ⟨k, -⟩ := hk
  exact hp _ (horn_ι_mem_J _ _)

variable {B : SSet.{u}}

/-- **Evaluating a curried path.** -/
lemma curry_eval {K : SSet.{u}} (L : (Δ[1] : SSet.{u}) ⊗ K ⟶ B) (e : Fin 2) :
    curryM L ≫ eval B e = lift (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm e)) (𝟙 K) ≫ L := by
  rw [← PW.evM_const (curryM L) e, show curryM L = 𝟙 _ ≫ curryM L from (Category.id_comp _).symm,
    PW.evM_curryM]

lemma const_lift_eq {K : SSet.{u}} (e : Fin 2) (v : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (hv : SSet.yonedaEquiv v = (stdSimplex.obj₀Equiv (n := 1)).symm e) :
    lift (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm e)) (𝟙 K) =
      lift (MapOver.toPt K) (𝟙 K) ≫ (v ▷ K) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, ← hv]
    exact (ContrFiber.comp_yonedaEquiv_symm _ _).symm.trans (by rw [Equiv.symm_apply_apply])
  · rw [lift_snd, Category.assoc, whiskerRight_snd, lift_snd]

/-! ### Restriction -/

/-- **Transposition**: `j` lifts against restriction along `i` if the pushout-product lifts into `B`. -/
theorem restr_lift {U V K' K : SSet.{u}} (i : U ⟶ V) (j : K' ⟶ K)
    (h : HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j).ι (terminal.from B)) :
    HasLiftingProperty j (ProductCone.restr (X := B) i) := by
  constructor
  intro t b sq
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  let T : V ⊗ K' ⟶ B := uncurryM t
  let Bm : U ⊗ K ⟶ B := uncurryM b
  have w : (i ▷ K') ≫ T = (U ◁ j) ≫ Bm := by
    change (i ▷ K') ≫ uncurryM t = (U ◁ j) ≫ uncurryM b
    rw [← CoreRes.uncurry_restr, ← uncurry_comp, sq.w]
  let φ : sq₁₂.pt ⟶ B := sq₁₂.isPushout.desc T Bm w
  have sq0 : CommSq φ sq₁₂.ι (terminal.from B) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let L := sq0.lift
  have hl : sq₁₂.inl ≫ sq₁₂.ι = V ◁ j := sq₁₂.inl_ι
  have hr : sq₁₂.inr ≫ sq₁₂.ι = i ▷ K := sq₁₂.inr_ι
  refine ⟨⟨{ l := curryM L, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [curryM_comp, ← hl, Category.assoc, sq0.fac_left, sq₁₂.isPushout.inl_desc]
    exact curry_uncurry t
  · rw [CTest.curryM_restr, ← hr, Category.assoc, sq0.fac_left, sq₁₂.isPushout.inr_desc]
    exact curry_uncurry b

/-- **Restriction along a monomorphism into a Kan complex is a Kan fibration.** -/
theorem restr_fibration [KanComplex B] {U V : SSet.{u}} (i : U ⟶ V) [Mono i] :
    Fibration (ProductCone.restr (X := B) i) := by
  rw [fibration_iff_horns]
  intro n k
  apply restr_lift
  exact StableAdams.GammaSpaceHomotopyTheory.KanQuillen.hasLiftingProperty_terminal
    (anodyneExtensions_pushoutObjObjι _ (anodyneExtensions.horn_ι k))

/-! ### Endpoint evaluation -/

lemma lastV_yoneda : SSet.yonedaEquiv (MapOver.lastV.{u} 1) = (stdSimplex.obj₀Equiv (n := 1)).symm 1 :=
  FFB.vertex_ext rfl

/-- **`e₁ : B^I → B` lifts every monomorphism.** -/
theorem eval_one_rlp_mono [KanComplex B] : (monomorphisms SSet.{u}).rlp (eval B 1) := by
  intro K' K j hj
  have : Mono j := hj
  constructor
  intro t b sq
  let v := MapOver.lastV.{u} 1
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) v j
  let T : (Δ[1] : SSet.{u}) ⊗ K' ⟶ B := uncurryM t
  let Bb : (Δ[0] : SSet.{u}) ⊗ K ⟶ B := snd _ _ ≫ b
  have hv : ∀ {X : SSet.{u}} (g : X ⟶ pathObj B), (v ▷ X) ≫ uncurryM g = snd _ _ ≫ g ≫ eval B 1 := by
    intro X g
    conv_rhs => rw [← curry_uncurry g]
    rw [curry_eval, const_lift_eq 1 v lastV_yoneda, ← Category.assoc, ← Category.assoc]
    congr 1
  have w : (v ▷ K') ≫ T = ((Δ[0] : SSet.{u}) ◁ j) ≫ Bb := by
    change (v ▷ K') ≫ uncurryM t = _ ≫ snd _ _ ≫ b
    rw [hv, sq.w, whiskerLeft_snd_assoc]
  let φ : sq₁₂.pt ⟶ B := sq₁₂.isPushout.desc T Bb w
  have hia : anodyneExtensions sq₁₂.ι :=
    anodyneExtensions_pushoutObjObjι' sq₁₂ (anodyne_of_rightAnodyne (MapOver.lastV_rightAnodyne 1))
  have := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.hasLiftingProperty_terminal (Z := B) hia
  have sq0 : CommSq φ sq₁₂.ι (terminal.from B) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let L := sq0.lift
  have hl : sq₁₂.inl ≫ sq₁₂.ι = (Δ[1] : SSet.{u}) ◁ j := sq₁₂.inl_ι
  have hr : sq₁₂.inr ≫ sq₁₂.ι = v ▷ K := sq₁₂.inr_ι
  refine ⟨⟨{ l := curryM L, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [curryM_comp, ← hl, Category.assoc, sq0.fac_left, sq₁₂.isPushout.inl_desc]
    exact curry_uncurry t
  · rw [curry_eval, const_lift_eq 1 v lastV_yoneda, Category.assoc, ← hr, Category.assoc, sq0.fac_left,
      sq₁₂.isPushout.inr_desc]
    change lift (MapOver.toPt K) (𝟙 K) ≫ snd _ _ ≫ b = b
    rw [← Category.assoc, lift_snd, Category.id_comp]

variable {A : SSet.{u}} (l : A ⟶ B)

/-- **`p : E_λ → A` lifts every monomorphism** (base change of `e₁`). -/
theorem mapPathP_rlp_mono [KanComplex B] : (monomorphisms SSet.{u}).rlp (mapPathP l) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (mapPath_isPullback l) eval_one_rlp_mono

/-! ### `q` is a Kan fibration -/

/-- The map `∂Δ[1] × K → B` given by `f₀` over `{0}` and `f₁` over `{1}`. -/
def cV2 {K : SSet.{u}} (f₀ f₁ : K ⟶ B) : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ K ⟶ B where
  app U := ↾fun sk => if (stdSimplex.objEquiv sk.1.1).toOrderHom 0 = 0 then f₀.app U sk.2 else f₁.app U sk.2
  naturality U V θ := by
    ext sk
    change (if (stdSimplex.objEquiv ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet.map θ sk.1).1).toOrderHom 0 = 0
        then f₀.app V (K.map θ sk.2) else f₁.app V (K.map θ sk.2)) =
      B.map θ (if (stdSimplex.objEquiv sk.1.1).toOrderHom 0 = 0 then f₀.app U sk.2 else f₁.app U sk.2)
    have hv : (stdSimplex.objEquiv ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet.map θ sk.1).1).toOrderHom 0 =
        (stdSimplex.objEquiv sk.1.1).toOrderHom 0 := MappingSpace.bd1_const sk.1 (θ.unop.toOrderHom 0)
    rw [hv]
    split_ifs
    · exact NatTrans.naturality_apply f₀ θ sk.2
    · exact NatTrans.naturality_apply f₁ θ sk.2

/-- The vertex `e` of `∂Δ[1]`. -/
noncomputable def bdV (e : Fin 2) : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ e), CoreRes.mem_boundary_const le_rfl e⟩

lemma cV2_bdV0 {K : SSet.{u}} (f₀ f₁ : K ⟶ B) : lift (SSet.const (bdV 0)) (𝟙 K) ≫ cV2 f₀ f₁ = f₀ := by
  ext U k
  change (if (stdSimplex.objEquiv ((SSet.const (bdV 0) : K ⟶ _).app U k).1).toOrderHom 0 = 0
    then f₀.app U k else f₁.app U k) = f₀.app U k
  exact ite_eq_left rfl

lemma cV2_bdV1 {K : SSet.{u}} (f₀ f₁ : K ⟶ B) : lift (SSet.const (bdV 1)) (𝟙 K) ≫ cV2 f₀ f₁ = f₁ := by
  ext U k
  change (if (stdSimplex.objEquiv ((SSet.const (bdV 1) : K ⟶ _).app U k).1).toOrderHom 0 = 0
    then f₀.app U k else f₁.app U k) = f₁.app U k
  exact ite_eq_right (show ¬ ((1 : Fin 2) = 0) by decide)

/-- **`q : E_λ → B` is a Kan fibration** when `A` and `B` are Kan. -/
theorem mapPathQ_fibration [KanComplex A] [KanComplex B] : Fibration (mapPathQ l) := by
  rw [fibration_iff_horns]
  intro n k
  constructor
  intro t b sq
  let Λ' : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, k]
  obtain ⟨a, ha⟩ := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.exists_ext (Z := A) (anodyneExtensions.horn_ι k) (t ≫ mapPathP l)
  let T : (Δ[1] : SSet.{u}) ⊗ (Λ' : SSet.{u}) ⟶ B := uncurryM (t ≫ mapPathH l)
  let Bd : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  let C2 : (Bd : SSet.{u}) ⊗ Δ[n + 1] ⟶ B := cV2 b (a ≫ l)
  have hev : ∀ (e : Fin 2) {U : SimplexCategoryᵒᵖ} (h : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ B),
      h.app U (stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ e), PW.idS U) = (eval B e).app U h := by
    intro e U h
    rfl
  have w : (Bd.ι ▷ (Λ' : SSet.{u})) ≫ T = ((Bd : SSet.{u}) ◁ Λ'.ι) ≫ C2 := by
    ext U ⟨s, x⟩
    change (((t ≫ mapPathH l).app U x : (pathObj B).obj U) : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ B).app U
      (s.1, PW.idS U) = (cV2 b (a ≫ l)).app U (s, Λ'.ι.app U x)
    have hs : s.1 = stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋1⦌ ((stdSimplex.objEquiv s.1).toOrderHom 0)) := by
      apply stdSimplex.objEquiv.injective
      ext t' : 3
      rw [Equiv.apply_symm_apply]
      exact MappingSpace.bd1_const s t'
    rw [hs]
    refine (hev _ ((t ≫ mapPathH l).app U x)).trans ?_
    change _ = if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then b.app U (Λ'.ι.app U x) else
      (a ≫ l).app U (Λ'.ι.app U x)
    split_ifs with h0
    · rw [h0]
      exact congrArg (fun F => F.app U x) sq.w
    · have h1 : (stdSimplex.objEquiv s.1).toOrderHom 0 = 1 := by
        rcases Fin.exists_fin_two.1 ⟨(stdSimplex.objEquiv s.1).toOrderHom 0, rfl⟩ with h | h
        · exact absurd h h0
        · exact h
      rw [h1]
      have e1 := congrArg (fun F => F.app U (t.app U x)) (mapPath_w l)
      have e2 := congrArg (fun F => F.app U x) ha
      change (eval B 1).app U ((mapPathH l).app U (t.app U x)) = (mapPathP l ≫ l).app U (t.app U x) at e1
      change a.app U (Λ'.ι.app U x) = (mapPathP l).app U (t.app U x) at e2
      change _ = l.app U (a.app U (Λ'.ι.app U x))
      rw [e2]
      exact e1
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) Bd.ι Λ'.ι
  let φ : sq₁₂.pt ⟶ B := sq₁₂.isPushout.desc T C2 w
  have hia : anodyneExtensions sq₁₂.ι := anodyneExtensions_pushoutObjObjι sq₁₂ (anodyneExtensions.horn_ι k)
  have := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.hasLiftingProperty_terminal (Z := B) hia
  have sq0 : CommSq φ sq₁₂.ι (terminal.from B) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let L := sq0.lift
  have hl : sq₁₂.inl ≫ sq₁₂.ι = (Δ[1] : SSet.{u}) ◁ Λ'.ι := sq₁₂.inl_ι
  have hr : sq₁₂.inr ≫ sq₁₂.ι = Bd.ι ▷ Δ[n + 1] := sq₁₂.inr_ι
  have hend : ∀ (e : Fin 2) (f : (Δ[n + 1] : SSet.{u}) ⟶ B), lift (SSet.const (bdV e)) (𝟙 _) ≫ C2 = f →
      curryM L ≫ eval B e = f := by
    intro e f hf
    have hv : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (bdV e) ≫ Bd.ι) = (stdSimplex.obj₀Equiv (n := 1)).symm e :=
      FFB.vertex_ext rfl
    rw [curry_eval, const_lift_eq e _ hv, comp_whiskerRight, Category.assoc, ← hr, Category.assoc,
      Category.assoc, sq0.fac_left, sq₁₂.isPushout.inr_desc, ← hf, ← Category.assoc]
    congr 1
  have h1 : curryM L ≫ eval B 1 = a ≫ l := hend 1 _ (cV2_bdV1 _ _)
  have h0 : curryM L ≫ eval B 0 = b := hend 0 _ (cV2_bdV0 _ _)
  refine ⟨⟨{ l := mapPathLift l (curryM L) a h1, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (mapPath_isPullback l).hom_ext
    · change Λ'.ι ≫ curryM L = t ≫ mapPathH l
      rw [curryM_comp, ← hl, Category.assoc, sq0.fac_left, sq₁₂.isPushout.inl_desc]
      exact curry_uncurry _
    · exact ha
  · exact h0

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- **`q : E_λ → B` is a trivial Kan fibration** for a weak equivalence `λ` of Kan complexes. -/
theorem mapPathQ_rlp_mono [KanComplex A] [KanComplex B] (hl : SSetW.IsWeakEquivalence l) :
    (monomorphisms SSet.{u}).rlp (mapPathQ l) := by
  have hp := (KQ.fibration_weakEquivalence_iff (mapPathP l)).2 (mapPathP_rlp_mono l)
  haveI := hp.2
  haveI : WeakEquivalence (𝟙 A) := ((KQ.fibration_weakEquivalence_iff (𝟙 A)).2 (MorphismProperty.rlp_of_isIso _ _)).2
  haveI : WeakEquivalence (mapPathS l ≫ mapPathP l) := by rw [mapPathS_P]; infer_instance
  haveI := weakEquivalence_of_postcomp (mapPathS l) (mapPathP l)
  haveI : WeakEquivalence (mapPathS l ≫ mapPathQ l) := by
    rw [mapPathS_Q, KanQuillen.weakEquivalence_iff]; exact hl
  haveI := weakEquivalence_of_precomp (mapPathS l) (mapPathQ l)
  exact (KQ.fibration_weakEquivalence_iff _).1 ⟨mapPathQ_fibration l, inferInstance⟩

open StableAdams.GammaSpaceHomotopyTheory in
/-- **Relative homotopies to `λ` extend along monomorphisms.** -/
theorem extend_homotopy [KanComplex A] [KanComplex B] (hl : SSetW.IsWeakEquivalence l) {L K : SSet.{u}}
    (i : L ⟶ K) [Mono i] (aL : L ⟶ A) (b : K ⟶ B) (hL : L ⟶ pathObj B)
    (h0 : hL ≫ eval B 0 = i ≫ b) (h1 : hL ≫ eval B 1 = aL ≫ l) :
    ∃ (a : K ⟶ A) (h : K ⟶ pathObj B), i ≫ a = aL ∧ i ≫ h = hL ∧ h ≫ eval B 0 = b ∧ h ≫ eval B 1 = a ≫ l := by
  have : HasLiftingProperty i (mapPathQ l) := mapPathQ_rlp_mono l hl i (monomorphisms.infer_property i)
  have sq : CommSq (mapPathLift l hL aL h1) i (mapPathQ l) b := ⟨h0⟩
  refine ⟨sq.lift ≫ mapPathP l, sq.lift ≫ mapPathH l, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left]; rfl
  · rw [← Category.assoc, sq.fac_left]; rfl
  · rw [Category.assoc]; exact sq.fac_right
  · rw [Category.assoc, mapPath_w, ← Category.assoc]

end MapPathT

end StableAdams.SectionedFibrationClassification
