module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Components
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeComplex
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConePrecomposition
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The walking-isomorphism adapter for suffix commas

For the data of `finite-suffix-core-cone-conventions` (`V = C(A, P)`, `W = G_d(A)`, `b(f) = v ∘ f`,
cone vertices `u`, `v`), restricting a `J`-path `λ : J → W` along the forward inclusion `I ↪ J`
(`0 ↦ 0`, `1 ↦ 1`, the retained `ΔJ`) and along the backward inclusion (`ΔJ` followed by the strict
object-swap automorphism `jSwap` of the walking isomorphism) gives maps
`H⁻(u, v) ← H^J(u, v) → H⁺(u, v)`. Both are literal pullbacks of the restrictions `W^J → W^I`, which
lift against every monomorphism (`I ↪ J` is anodyne and `W` is Kan), so they are trivial Kan
fibrations. The constant `J`-path restricts to the constant `I`-paths, and everything is natural in
maps of the displayed data.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet SufCone

/-! ### The object swap of the walking isomorphism -/

/-- The swap `0 ↔ 1` of the objects of the walking isomorphism. -/
def jSwapF : QCat.𝒥.{v} ⥤ QCat.𝒥.{v} :=
  Codiscrete.functorOfFun (fun a : ULift.{v} (Fin 2) => ULift.up (Fin.rev a.down))

/-- **The strict object-swap automorphism** `J → J`. -/
def jSwap : QCat.J.{v} ⟶ QCat.J.{v} := nerveMap jSwapF

lemma jSwapF_comp : jSwapF.{v} ⋙ jSwapF = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun a => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  obtain ⟨⟨a⟩⟩ := a
  change Codiscrete.mk (ULift.up (Fin.rev (Fin.rev a))) = _
  rw [Fin.rev_rev]
  rfl

lemma jSwap_comp : jSwap.{v} ≫ jSwap = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change x ⋙ jSwapF ⋙ jSwapF = x
  rw [jSwapF_comp]
  rfl

instance : IsIso jSwap.{v} := ⟨⟨jSwap, jSwap_comp, jSwap_comp⟩⟩

lemma jSwap_jVertex (i : Fin 2) : jSwap.{v}.app _ (QCat.jVertex i) = QCat.jVertex (Fin.rev i) := by
  apply nerveEquiv.injective
  change (jSwapF.obj (Codiscrete.mk (ULift.up i))) = _
  rw [QCat.jVertex, Equiv.apply_symm_apply]
  rfl

lemma ΔJ_vertex (i : Fin 2) :
    Core.ΔJ.{v}.app _ ((stdSimplex.obj₀Equiv (n := 1)).symm i) = QCat.jVertex i := by
  apply nerveEquiv.injective
  rw [QCat.jVertex, Equiv.apply_symm_apply]
  rfl

/-- The forward inclusion `I ↪ J`. -/
noncomputable abbrev fwdI : (Δ[1] : SSet.{v}) ⟶ QCat.J.{v} := Core.ΔJ

/-- **The backward inclusion** `I ↪ J`: the forward one followed by the object swap. -/
noncomputable abbrev bwdI : (Δ[1] : SSet.{v}) ⟶ QCat.J.{v} := Core.ΔJ ≫ jSwap

lemma fwdI_vertex (i : Fin 2) : fwdI.{v}.app _ ((stdSimplex.obj₀Equiv (n := 1)).symm i) = QCat.jVertex i :=
  ΔJ_vertex i

instance : Mono bwdI.{v} := mono_comp _ _

/-! ### Restriction of path pullbacks -/

section Restriction

variable {V W Y Y' : SSet.{v}}

/-- Restriction commutes with evaluation at a vertex. -/
lemma restr_evalAt (i : Y' ⟶ Y) (y' : Y' _⦋0⦌) :
    ProductCone.restr (X := W) i ≫ evalAt Y' W y' = evalAt Y W (i.app _ y') := by
  ext U g
  let g' : Y ⊗ stdSimplex.obj U.unop ⟶ W := g
  change yonedaEquiv (lift (SSet.const y') (𝟙 _) ≫ (i ▷ _) ≫ g') = yonedaEquiv (lift (SSet.const _) (𝟙 _) ≫ g')
  congr 1
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
    exact SSet.const_comp _ _
  · simp

variable (b : V ⟶ W) (u : W _⦋0⦌)

/-- The path pullback `{(f, λ) : λ(y₀) = u, λ(y₁) = b(f)}` for evaluations `e₀, e₁`. -/
noncomputable abbrev PB (e₀ e₁ : FunComplex.mapObj Y W ⟶ W) : SSet.{v} :=
  pullback (pullback.snd b e₁ ≫ e₀) (ptW u)

variable {b u}

/-- The `V`-coordinate of a path pullback. -/
noncomputable def πV {e₀ e₁ : FunComplex.mapObj Y W ⟶ W} : PB b u e₀ e₁ ⟶ V := pullback.fst _ _ ≫ pullback.fst _ _

/-- The path coordinate of a path pullback. -/
noncomputable def πL {e₀ e₁ : FunComplex.mapObj Y W ⟶ W} : PB b u e₀ e₁ ⟶ FunComplex.mapObj Y W :=
  pullback.fst _ _ ≫ pullback.snd _ _

lemma πL_e₁ {e₀ e₁ : FunComplex.mapObj Y W ⟶ W} : πL (b := b) (u := u) (e₀ := e₀) (e₁ := e₁) ≫ e₁ = πV ≫ b := by
  rw [πL, πV, Category.assoc, ← pullback.condition, Category.assoc]

lemma πL_e₀ {e₀ e₁ : FunComplex.mapObj Y W ⟶ W} :
    πL (b := b) (u := u) (e₀ := e₀) (e₁ := e₁) ≫ e₀ = pullback.snd _ _ ≫ ptW u := by
  rw [πL, Category.assoc, ← pullback.condition]

/-- **A point of a path pullback** from its coordinates. -/
noncomputable def pbLift {e₀ e₁ : FunComplex.mapObj Y W ⟶ W} {T : SSet.{v}} (f : T ⟶ V) (l : T ⟶ FunComplex.mapObj Y W)
    (h₁ : l ≫ e₁ = f ≫ b) (h₀ : l ≫ e₀ = ProductCone.toPt T ≫ ptW u) : T ⟶ PB b u e₀ e₁ :=
  pullback.lift (pullback.lift f l h₁.symm) (ProductCone.toPt T) (by rw [pullback.lift_snd_assoc, h₀])

@[reassoc (attr := simp)]
lemma pbLift_πV {e₀ e₁ : FunComplex.mapObj Y W ⟶ W} {T : SSet.{v}} (f : T ⟶ V) (l : T ⟶ FunComplex.mapObj Y W) (h₁ h₀) :
    pbLift (b := b) (u := u) (e₀ := e₀) (e₁ := e₁) f l h₁ h₀ ≫ πV = f := by
  rw [pbLift, πV, pullback.lift_fst_assoc, pullback.lift_fst]

@[reassoc (attr := simp)]
lemma pbLift_πL {e₀ e₁ : FunComplex.mapObj Y W ⟶ W} {T : SSet.{v}} (f : T ⟶ V) (l : T ⟶ FunComplex.mapObj Y W) (h₁ h₀) :
    pbLift (b := b) (u := u) (e₀ := e₀) (e₁ := e₁) f l h₁ h₀ ≫ πL = l := by
  rw [pbLift, πL, pullback.lift_fst_assoc, pullback.lift_snd]

lemma pb_hom_ext {e₀ e₁ : FunComplex.mapObj Y W ⟶ W} {T : SSet.{v}} {g g' : T ⟶ PB b u e₀ e₁}
    (hV : g ≫ πV = g' ≫ πV) (hL : g ≫ πL = g' ≫ πL) : g = g' := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (ProductCone.toPt_ext _ _)
  · simpa [πV] using hV
  · simpa [πL] using hL

variable (b u)

/-- **Restriction of path pullbacks** along `i : Y' → Y` compatible with the evaluations. -/
noncomputable def pbRes (i : Y' ⟶ Y) (e₀ e₁ : FunComplex.mapObj Y W ⟶ W) (e₀' e₁' : FunComplex.mapObj Y' W ⟶ W)
    (h₀ : ProductCone.restr (X := W) i ≫ e₀' = e₀) (h₁ : ProductCone.restr (X := W) i ≫ e₁' = e₁) :
    PB b u e₀ e₁ ⟶ PB b u e₀' e₁' :=
  pbLift πV (πL ≫ ProductCone.restr i) (by rw [Category.assoc, h₁, πL_e₁])
    (by rw [Category.assoc, h₀, πL_e₀]; congr 1; exact ProductCone.toPt_ext _ _)

variable {b u}

@[reassoc (attr := simp)]
lemma pbRes_πV (i : Y' ⟶ Y) (e₀ e₁ e₀' e₁' h₀ h₁) :
    pbRes b u i e₀ e₁ e₀' e₁' h₀ h₁ ≫ πV = πV := pbLift_πV _ _ _ _

@[reassoc (attr := simp)]
lemma pbRes_πL (i : Y' ⟶ Y) (e₀ e₁ e₀' e₁' h₀ h₁) :
    pbRes b u i e₀ e₁ e₀' e₁' h₀ h₁ ≫ πL = πL ≫ ProductCone.restr i := pbLift_πL _ _ _ _

end Restriction

/-! ### Maps of path pullbacks -/

section Maps

variable {V W Y V₂ W₂ : SSet.{v}} {b : V ⟶ W} {u : W _⦋0⦌} {b₂ : V₂ ⟶ W₂} {u₂ : W₂ _⦋0⦌}

lemma ptW_comp {W₁ W₂ : SSet.{v}} (w : W₁ _⦋0⦌) (β : W₁ ⟶ W₂) : ptW w ≫ β = ptW (β.app _ w) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The constant path at a vertex. -/
noncomputable def constPath (w : W _⦋0⦌) : (FunComplex.mapObj Y W) _⦋0⦌ := ProductCone.toPt _ ≫ ptW w

lemma ptW_constPath_evalAt (w : W _⦋0⦌) (y : Y _⦋0⦌) : ptW (constPath (Y := Y) w) ≫ evalAt Y W y = ptW w := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  change yonedaEquiv (lift (SSet.const y) (𝟙 _) ≫ ProductCone.toPt _ ≫ ptW w) = _
  rw [← Category.assoc, ProductCone.toPt_ext (lift (SSet.const y) (𝟙 _) ≫ ProductCone.toPt _) (𝟙 _),
    Category.id_comp]

lemma ptW_constPath_restr {Y' : SSet.{v}} (i : Y' ⟶ Y) (w : W _⦋0⦌) :
    ptW (constPath (Y := Y) w) ≫ ProductCone.restr i = ptW (constPath (Y := Y') w) := by
  rw [ptW_comp]
  congr 1

/-- **The constant-path point** `(f, const u)` of a path pullback at a strict equality `b(f) = u`. -/
noncomputable def ctPt (f : V _⦋0⦌) (hf : b.app _ f = u) (e₀ e₁ : FunComplex.mapObj Y W ⟶ W) (y₀ y₁ : Y _⦋0⦌)
    (he₀ : e₀ = evalAt Y W y₀) (he₁ : e₁ = evalAt Y W y₁) : (Δ[0] : SSet.{v}) ⟶ PB b u e₀ e₁ :=
  pbLift (ptW f) (ptW (constPath u)) (by rw [he₁, ptW_constPath_evalAt, ptW_comp, hf])
    (by rw [he₀, ptW_constPath_evalAt, ProductCone.toPt_ext (ProductCone.toPt _) (𝟙 _), Category.id_comp])

/-- **Restriction preserves the constant-path points.** -/
lemma ctPt_pbRes {Y' : SSet.{v}} (i : Y' ⟶ Y) (f : V _⦋0⦌) (hf : b.app _ f = u) (e₀ e₁ : FunComplex.mapObj Y W ⟶ W)
    (e₀' e₁' : FunComplex.mapObj Y' W ⟶ W) (h₀ h₁) (y₀ y₁ : Y _⦋0⦌) (he₀ he₁) (y₀' y₁' : Y' _⦋0⦌) (he₀' he₁') :
    ctPt f hf e₀ e₁ y₀ y₁ he₀ he₁ ≫ pbRes b u i e₀ e₁ e₀' e₁' h₀ h₁ = ctPt f hf e₀' e₁' y₀' y₁' he₀' he₁' := by
  refine pb_hom_ext ?_ ?_
  · rw [Category.assoc, pbRes_πV, ctPt, ctPt, pbLift_πV, pbLift_πV]
  · rw [Category.assoc, pbRes_πL, ctPt, ctPt, ← Category.assoc, pbLift_πL, pbLift_πL, ptW_constPath_restr]

end Maps

/-! ### The suffix comma restrictions -/

section Comma

variable {O : Type u} [EnrichedCategory SSet.{v} O] {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex}
  {d : (K : SSet.{max u v}) ⟶ Binerve.hcNerve.{v, u} O}

lemma restr_fwd_eval (W : SSet.{v}) (i : Fin 2) :
    ProductCone.restr (X := W) fwdI ≫ FunComplex.eval W i = evalAt QCat.J.{v} W (QCat.jVertex i) := by
  rw [eval_eq_evalAt, restr_evalAt, fwdI_vertex]

variable (K d)

/-- **The restriction `H^J(u, v) → H⁺(u, v)`** along the forward inclusion `0 → 1`. -/
noncomputable def jToPlus (A P : O) (uA : (G K d A) _⦋0⦌) (vP : (G K d P) _⦋0⦌) :
    HJ K d A P uA vP ⟶ Hplus K d A P uA vP :=
  pbRes (bMap K d A P vP) uA fwdI _ _ _ _ (restr_fwd_eval _ 0) (restr_fwd_eval _ 1)

variable {K d}

variable (hKan : ∀ a b : O, KanComplex (EnrichedCategory.Hom (V := SSet.{v}) a b))
include hKan

end Comma

/-! ### Constant `J`-paths and naturality -/

section CommaNat

variable {O : Type u} [EnrichedCategory SSet.{v} O] {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex}
  {d : (K : SSet.{max u v}) ⟶ Binerve.hcNerve.{v, u} O} {A P : O} {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌}

/-- **The constant `J`-path point** `(f, const u)` of `H^J(u, v)` at a strict equality `v ∘ f = u`. -/
noncomputable def ctJ (f : (EnrichedCategory.Hom (V := SSet.{v}) A P) _⦋0⦌) (hf : (bMap K d A P vP).app _ f = uA) :
    (Δ[0] : SSet.{v}) ⟶ HJ K d A P uA vP :=
  ctPt f hf _ _ (QCat.jVertex 0) (QCat.jVertex 1) rfl rfl

/-- **The constant path point** `(f, const u)` of `H⁺(u, v)` at a strict equality `v ∘ f = u`. -/
noncomputable def ctPlus (f : (EnrichedCategory.Hom (V := SSet.{v}) A P) _⦋0⦌) (hf : (bMap K d A P vP).app _ f = uA) :
    (Δ[0] : SSet.{v}) ⟶ Hplus K d A P uA vP :=
  ctPt f hf _ _ _ _ (eval_eq_evalAt _ 0) (eval_eq_evalAt _ 1)

/-- **The constant `J`-path restricts to the constant path of `H⁺`.** -/
theorem ctJ_jToPlus (f : (EnrichedCategory.Hom (V := SSet.{v}) A P) _⦋0⦌) (hf : (bMap K d A P vP).app _ f = uA) :
    ctJ f hf ≫ jToPlus K d A P uA vP = ctPlus f hf :=
  ctPt_pbRes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! #### Finite suffix restriction -/

/-! #### Enriched functors -/

end CommaNat

end SufComma

end StableAdams.SectionedFibrationClassification
