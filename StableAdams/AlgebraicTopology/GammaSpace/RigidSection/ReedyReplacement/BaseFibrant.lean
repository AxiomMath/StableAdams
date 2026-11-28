module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseReplacement
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section


/-!
# Discrete simplicial objects; the BF fibrancy of `𝒩` and of the replaced base

Clause (1) of the rigid-section Reedy replacement for the base: the graded BF replacement `bfGraded G` is BF
fibrant.

* `IsDisc X`: every degeneracy `X₀ → X_K` is an isomorphism. It is invariant under isomorphism (`isDisc_of_iso`) and
  functors (`isDisc_comp`), and closed under limits (`isDisc_limit`, computed pointwise; `isDisc_of_isLimit`) and
  subsingleton levels (`isDisc_of_subsingleton`);
* `horn_const_value`, **`rlp_const_map`**: a map of constant simplicial sets has the right lifting property against
  every horn inclusion. The horn-face argument is that of
  `StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection.kanComplex_const`;
* `discIso`, **`rlp_of_isDisc`**: a discrete simplicial set is canonically the constant one on its vertices, so every
  map between discrete simplicial sets is a Kan fibration;
* `isDisc_nat`, `isDisc_terminal`, `isDisc_matchObj`: the values of `𝒩` and of the terminal Γ-space, and the BF
  matching objects (`ranObjObjIsoLimit`), are discrete;
* **`bfFib_nat`**: the discrete Γ-space `𝒩` is BF fibrant;
* **`bfFib_bfGraded`**: the replaced base is BF fibrant (`Ĝ → 𝒩 → ∗`, a composite of BF fibrations).
-/

open CategoryTheory Limits Simplicial Opposite SSet StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU

universe u v w

section Disc

variable {C : Type u} [Category.{v} C]

/-- The canonical map `⦋0⦌ ⟶ K` in `SimplexCategoryᵒᵖ` (the unique `K.unop ⟶ ⦋0⦌`). -/
abbrev toZeroOp (K : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ K := (SimplexCategory.isTerminalZero.from K.unop).op

/-- **Discrete simplicial objects**: every degeneracy `X₀ → X_K` is an isomorphism. -/
def IsDisc (X : SimplexCategoryᵒᵖ ⥤ C) : Prop := ∀ K, IsIso (X.map (toZeroOp K))

theorem isDisc_of_iso {X Y : SimplexCategoryᵒᵖ ⥤ C} (e : X ≅ Y) (hX : IsDisc X) : IsDisc Y := fun K => by
  have := hX K
  have h : Y.map (toZeroOp K) = e.inv.app _ ≫ X.map (toZeroOp K) ≫ e.hom.app _ := by
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  rw [h]
  infer_instance

theorem isDisc_comp {D : Type w} [Category D] {X : SimplexCategoryᵒᵖ ⥤ C} (hX : IsDisc X) (G : C ⥤ D) :
    IsDisc (X ⋙ G) := fun K => by
  have := hX K
  change IsIso (G.map (X.map (toZeroOp K)))
  infer_instance

theorem isDisc_limit {J : Type w} [Category J] [HasLimitsOfShape J C] (F : J ⥤ (SimplexCategoryᵒᵖ ⥤ C))
    (h : ∀ j, IsDisc (F.obj j)) : IsDisc (limit F) := fun K => by
  have hα : IsIso (Functor.whiskerLeft F ((evaluation SimplexCategoryᵒᵖ C).map (toZeroOp K))) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun j => h j K
  have h1 := limit_map_limitObjIsoLimitCompEvaluation_hom F (toZeroOp K)
  have : (limit F).map (toZeroOp K) = (limitObjIsoLimitCompEvaluation F _).hom ≫
      limMap (Functor.whiskerLeft F ((evaluation SimplexCategoryᵒᵖ C).map (toZeroOp K))) ≫
        (limitObjIsoLimitCompEvaluation F _).inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [this]
  have : IsIso (limMap (Functor.whiskerLeft F ((evaluation SimplexCategoryᵒᵖ C).map (toZeroOp K)))) :=
    inferInstanceAs (IsIso (lim.map _))
  infer_instance

end Disc


/-! ### Maps between discrete simplicial sets are Kan fibrations -/

section SSetDisc

open SSet.modelCategoryQuillen

/-- Maps from a standard simplex into a constant simplicial set are their value. -/
theorem yonedaEquiv_comp_const' (S : Type u) {m m' : ℕ} (θ : (Δ[m'] : SSet.{u}) ⟶ Δ[m])
    (g : (Δ[m] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) :
    SSet.yonedaEquiv (θ ≫ g) = SSet.yonedaEquiv g := by
  have e : g = SSet.yonedaEquiv.symm (SSet.yonedaEquiv g) := (Equiv.symm_apply_apply _ _).symm
  rw [yonedaEquiv_comp]
  conv_lhs => rw [e]
  rfl

/-- The faces of a horn into a constant simplicial set all have the same value. -/
theorem horn_const_value (S : Type u) {n : ℕ} {k : Fin (n + 2)}
    (σ : (Λ[n + 1, k] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) (j₀ : Fin (n + 2)) (hj₀ : j₀ ≠ k)
    (j : Fin (n + 2)) (hj : j ≠ k) :
    SSet.yonedaEquiv (horn.ι k j hj ≫ σ) = SSet.yonedaEquiv (horn.ι k j₀ hj₀ ≫ σ) := by
  have hf := horn.IsCompatible.of_hom σ
  cases n with
  | zero =>
    have : j = j₀ := by omega
    subst this; rfl
  | succ n =>
    have pair : ∀ (a b : Fin (n + 3)) (ha : a ≠ k) (hb : b ≠ k), a < b →
        SSet.yonedaEquiv (horn.ι k a ha ≫ σ) = SSet.yonedaEquiv (horn.ι k b hb ≫ σ) := fun a b ha hb hab => by
      have e := hf a b ha hb hab
      rw [← yonedaEquiv_comp_const' S (stdSimplex.δ (b.pred (Fin.ne_zero_of_lt hab))) (horn.ι k a ha ≫ σ),
        e, yonedaEquiv_comp_const']
    rcases lt_trichotomy j j₀ with h | h | h
    · exact pair _ _ _ _ h
    · subst h; rfl
    · exact (pair _ _ _ _ h).symm

/-- **A map of constant simplicial sets is a Kan fibration.** -/
theorem rlp_const_map {S T : Type u} (g : S ⟶ T) :
    J.rlp ((Functor.const SimplexCategoryᵒᵖ).map g : (Functor.const SimplexCategoryᵒᵖ).obj S ⟶ _) := by
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin (n + 2), j ≠ k := ⟨k.succAbove 0, Fin.succAbove_ne _ _⟩
  let c : S := SSet.yonedaEquiv (horn.ι k j₀ hj₀ ≫ σ)
  let l : (Δ[n + 1] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S := SSet.yonedaEquiv.symm c
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine horn.hom_ext' fun j hj => ?_
    rw [← Category.assoc, horn.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp_const', Equiv.apply_symm_apply, horn_const_value S σ j₀ hj₀ j hj]
  · apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
      ← yonedaEquiv_comp_const' T (stdSimplex.δ j₀) τ, ← horn.ι_ι k j₀ hj₀, Category.assoc, ← sq.w,
      ← Category.assoc, yonedaEquiv_comp]
    rfl

/-- **A discrete simplicial set is isomorphic to the constant one on its vertices.** -/
def discIso (X : SSet.{u}) (hX : IsDisc X) : (Functor.const SimplexCategoryᵒᵖ).obj (X.obj (op ⦋0⦌)) ≅ X :=
  NatIso.ofComponents (fun K => @asIso _ _ _ _ (X.map (toZeroOp K)) (hX K)) (fun {K L} θ => by
    change 𝟙 _ ≫ X.map (toZeroOp L) = X.map (toZeroOp K) ≫ X.map θ
    rw [Category.id_comp, ← X.map_comp]
    congr 1)

/-- **Every map between discrete simplicial sets is a Kan fibration.** -/
theorem rlp_of_isDisc {X Y : SSet.{u}} (hX : IsDisc X) (hY : IsDisc Y) (f : X ⟶ Y) : J.rlp f := by
  have e : Arrow.mk ((Functor.const SimplexCategoryᵒᵖ).map (f.app (op ⦋0⦌))) ≅ Arrow.mk f :=
    Arrow.isoMk (discIso X hX) (discIso Y hY) (NatTrans.ext (funext fun K => f.naturality (toZeroOp K)))
  exact (MorphismProperty.arrow_mk_iso_iff (J.rlp) e).1 (rlp_const_map _)

end SSetDisc


/-! ### `𝒩` is BF fibrant -/

section BF

open StableAdams.SectionedFibrationClassification.BFGamma HomotopicalAlgebra

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- A pointed simplicial object with subsingleton levels is discrete. -/
theorem isDisc_of_subsingleton (X : PtSSet.{u}) (h : ∀ K, Subsingleton (X.obj K)) : IsDisc X := fun _ =>
  ⟨⟨⟨fun _ => (X.obj (op ⦋0⦌)).point, rfl⟩,
    Pointed.Hom.ext (funext fun _ => Subsingleton.elim _ _), Pointed.Hom.ext (funext fun _ => Subsingleton.elim _ _)⟩⟩

/-- A cone point over discrete objects is discrete. -/
theorem isDisc_of_isLimit {J : Type} [SmallCategory J] {F : J ⥤ PtSSet.{u}} {c : Cone F} (hc : IsLimit c)
    (h : ∀ j, IsDisc (F.obj j)) : IsDisc c.pt :=
  isDisc_of_iso (hc.conePointUniqueUpToIso (limit.isLimit F)).symm (isDisc_limit F h)

/-- The values of `𝒩` are discrete. -/
theorem isDisc_nat (X : FinPt) : IsDisc (natU.obj.obj X) := fun _ =>
  inferInstanceAs (IsIso (𝟙 _))

/-- The values of the terminal Γ-space are discrete. -/
theorem isDisc_terminal (X : FinPt) : IsDisc ((⊤_ GammaSpace.{u}).obj.obj X) := by
  have h1 : IsTerminal (⊤_ GammaSpace.{u}).obj :=
    IsTerminal.isTerminalObj (StableAdams.GammaSpaceHomotopyTheory.IsReduced.{u}).ι _ terminalIsTerminal
  have h2 := IsTerminal.isTerminalObj ((evaluation FinPt PtSSet.{u}).obj X) _ h1
  exact isDisc_of_subsingleton _ (subsingleton_of_isTerminal h2)

/-- Matching objects of a diagram with discrete values are discrete. -/
theorem isDisc_matchObj (n : ℕ) (A : FinPt ⥤ PtSSet.{u}) (hA : ∀ X, IsDisc (A.obj X)) :
    IsDisc (matchObj n A) :=
  isDisc_of_iso ((incl n).ranObjObjIsoLimit ((resLT n).obj A) (FinPt.of n)).symm
    (isDisc_of_isLimit (limit.isLimit _) fun _ => hA _)

/-- **`𝒩` is BF fibrant.** -/
theorem bfFib_nat : BFFib (terminal.from natU) := by
  intro n
  rw [PointedSimplicialSetModel.PointedModel.fibP_iff]
  refine rlp_of_isDisc (isDisc_comp (isDisc_nat _) _) (isDisc_comp ?_ _) _
  refine isDisc_of_isLimit (limit.isLimit _) fun j => ?_
  rcases j with _ | _ | _
  · exact isDisc_matchObj n _ (isDisc_terminal)
  · exact isDisc_terminal _
  · exact isDisc_matchObj n _ isDisc_nat

attribute [local instance] bfModel

/-- **The replaced base is BF fibrant.** -/
theorem bfFib_bfGraded (G : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.GradedGamma.{u}) : BFFib (terminal.from (bfGraded G).E) := by
  have h : terminal.from (bfGraded G).E = gradeHom (bfGraded G) ≫ terminal.from natU :=
    terminalIsTerminal.hom_ext _ _
  rw [h, ← bfModel_fibrations]
  exact (fibrations GammaSpace.{u}).comp_mem _ _ (bfGraded_grade_fib G) bfFib_nat

end BF

end StableAdams.ArithmeticFractureSquare.RigidReedyU
