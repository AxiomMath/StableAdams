module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Concrete finite products of pointed simplicial sets

`PtPi W` is the degreewise product `K ↦ ∏ᵢ W i K` of a family of pointed simplicial sets, with
the constant basepoint; `PtPow W n = PtPi (fun _ : Fin n => W)`. Its underlying simplicial set is
*literally* the degreewise function object (for powers: `SSetPow`, the target of the Segal map).

* universal property (`lift`, `π`, `hom_ext`), functoriality `piMap`, `powMap`;
* powers of pullback squares are pullback squares (`isPullback_powMap`);
* powers preserve Kan fibrations (coordinatewise lifting), fibrant objects, weak equivalences
  (in the pointed model `PointedSimplicialSetModel.PointedModel`), and the endpoint fibration `(e₀, e₁)`;
* finite products of weak equivalences of simplicial sets are weak (`isWeakEquivalence_spiMap`,
  induction on the finite index through `Finite.induction_empty_option`).
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SpecialPathConeClosure

open PtSSet

/-! ### Degreewise products of simplicial sets -/

section SSetPi

variable {ι : Type} (A : ι → SSet.{u})

/-- The degreewise product `K ↦ ∏ᵢ A i K`. -/
@[simps]
def SSetPi : SSet.{u} where
  obj K := ∀ i, (A i).obj K
  map θ := TypeCat.ofHom fun x i => (A i).map θ (x i)
  map_id K := by ext; simp
  map_comp f g := by ext; simp

variable {A}

lemma eqToHom_app_coord {ι' : Type} {B : ι' → SSet.{u}} {K : SimplexCategoryᵒᵖ}
    (x : ∀ j, (B j).obj K) {a b : ι'} (h : a = b) :
    (eqToHom (congrArg B h) : B a ⟶ B b).app K (x a) = x b := by
  subst h; rfl

/-- Coordinate projections. -/
def sπ (i : ι) : SSetPi A ⟶ A i where
  app K := TypeCat.ofHom fun x => x i
  naturality _ _ _ := rfl

/-- Maps into `SSetPi` from coordinates. -/
def slift {T : SSet.{u}} (g : ∀ i, T ⟶ A i) : T ⟶ SSetPi A where
  app K := TypeCat.ofHom fun t i => (g i).app K t
  naturality K L θ := by
    ext t
    funext i
    exact ConcreteCategory.congr_hom ((g i).naturality θ) t

@[reassoc (attr := simp)]
lemma slift_π {T : SSet.{u}} (g : ∀ i, T ⟶ A i) (i : ι) : slift g ≫ sπ i = g i := rfl

lemma shom_ext {T : SSet.{u}} {f g : T ⟶ SSetPi A} (h : ∀ i, f ≫ sπ i = g ≫ sπ i) : f = g := by
  ext K t
  funext i
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) K) t

/-- The product of a family of maps. -/
def spiMap {B : ι → SSet.{u}} (f : ∀ i, A i ⟶ B i) : SSetPi A ⟶ SSetPi B :=
  slift fun i => sπ i ≫ f i

@[reassoc (attr := simp)]
lemma spiMap_π {B : ι → SSet.{u}} (f : ∀ i, A i ⟶ B i) (i : ι) :
    spiMap f ≫ sπ i = sπ i ≫ f i := rfl

/-- Coordinatewise lifting: products of maps with the right lifting property against `j` have it. -/
lemma hasLiftingProperty_spiMap {B : ι → SSet.{u}} (f : ∀ i, A i ⟶ B i) {P Q : SSet.{u}}
    (j : P ⟶ Q) [∀ i, HasLiftingProperty j (f i)] : HasLiftingProperty j (spiMap f) where
  sq_hasLift {t b} sq := by
    have sqi : ∀ i, CommSq (t ≫ sπ i) j (f i) (b ≫ sπ i) := fun i =>
      ⟨by rw [Category.assoc, ← spiMap_π, ← Category.assoc, sq.w, Category.assoc]⟩
    exact ⟨⟨{ l := slift fun i => (sqi i).lift
              fac_left := shom_ext fun i => by simp
              fac_right := shom_ext fun i => by simp }⟩⟩

lemma rlp_spiMap (R : MorphismProperty SSet.{u}) {B : ι → SSet.{u}} (f : ∀ i, A i ⟶ B i)
    (hf : ∀ i, R.rlp (f i)) : R.rlp (spiMap f) := fun _ _ j hj => by
  haveI : ∀ i, HasLiftingProperty j (f i) := fun i => hf i j hj
  exact hasLiftingProperty_spiMap f j

/-- Reindexing a degreewise product along an equivalence of index types. -/
def reindexIso {ι' : Type} (e : ι ≃ ι') (A : ι' → SSet.{u}) :
    SSetPi A ≅ SSetPi (fun i => A (e i)) where
  hom := slift fun i => sπ (e i)
  inv := slift fun i' => sπ (e.symm i') ≫ eqToHom (by rw [e.apply_symm_apply])
  hom_inv_id := shom_ext fun i' => by
    ext K x
    simp only [Category.assoc, slift_π, Category.id_comp]
    exact eqToHom_app_coord (B := A) x (e.apply_symm_apply i')
  inv_hom_id := shom_ext fun i => by
    ext K x
    simp only [Category.assoc, slift_π, Category.id_comp]
    exact eqToHom_app_coord (B := fun i => A (e i)) x (e.symm_apply_apply i)

lemma reindexIso_hom_nat {ι' : Type} (e : ι ≃ ι') {A B : ι' → SSet.{u}} (f : ∀ i, A i ⟶ B i) :
    spiMap f ≫ (reindexIso e B).hom = (reindexIso e A).hom ≫ spiMap (fun i => f (e i)) := rfl

/-- `SSetPi` over `Option ι` splits off the `none` coordinate. -/
def optionIso (A : Option ι → SSet.{u}) : SSetPi A ≅ A none ⊗ SSetPi (fun i => A (some i)) where
  hom := { app := fun K => TypeCat.ofHom fun x => (x none, fun i => x (some i))
           naturality := fun _ _ _ => rfl }
  inv := { app := fun K => TypeCat.ofHom fun p o => match o with
             | none => p.1
             | some i => p.2 i
           naturality := fun K L θ => by
             ext p
             funext o
             cases o <;> rfl }
  hom_inv_id := by
    ext K x
    funext o
    cases o <;> rfl
  inv_hom_id := rfl

lemma optionIso_hom_nat {A B : Option ι → SSet.{u}} (f : ∀ i, A i ⟶ B i) :
    spiMap f ≫ (optionIso B).hom = (optionIso A).hom ≫ (f none ⊗ₘ spiMap fun i => f (some i)) :=
  rfl

lemma isIso_spiMap_of_isEmpty [IsEmpty ι] {B : ι → SSet.{u}} (f : ∀ i, A i ⟶ B i) :
    IsIso (spiMap f) := by
  have : ∀ K, IsIso ((spiMap f).app K) := fun K => by
    rw [isIso_iff_bijective]
    exact ⟨fun x y _ => funext fun i => isEmptyElim i,
      fun y => ⟨fun i => isEmptyElim i, funext fun i => isEmptyElim i⟩⟩
  exact NatIso.isIso_of_isIso_app _

open SSetW in
/-- **Finite products of weak equivalences of simplicial sets are weak**, including the empty
product. -/
theorem isWeakEquivalence_spiMap [Finite ι] {A B : ι → SSet.{u}} (f : ∀ i, A i ⟶ B i)
    (hf : ∀ i, IsWeakEquivalence (f i)) : IsWeakEquivalence (spiMap f) := by
  revert A B f
  refine Finite.induction_empty_option (P := fun ι => ∀ {A B : ι → SSet.{u}}
    (f : ∀ i, A i ⟶ B i), (∀ i, IsWeakEquivalence (f i)) → IsWeakEquivalence (spiMap f))
    ?_ ?_ ?_ ι
  · intro α β e h A B f hf
    have h' := h (fun i => f (e i)) (fun i => hf (e i))
    have h2 := (isWeakEquivalence_of_isIso (reindexIso e A).hom).comp h'
    rw [← reindexIso_hom_nat] at h2
    exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso _) h2
  · intro A B f _
    have := isIso_spiMap_of_isEmpty f
    exact isWeakEquivalence_of_isIso _
  · intro α _ h A B f hf
    have h' := isWeakEquivalence_tensorHom (hf none) (h (fun i => f (some i)) (fun i => hf _))
    have h2 := (isWeakEquivalence_of_isIso (optionIso A).hom).comp h'
    rw [← optionIso_hom_nat] at h2
    exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso _) h2

end SSetPi

/-! ### Degreewise products of pointed simplicial sets -/

section PtPi

variable {ι : Type} (W : ι → PtSSet.{u})

/-- The degreewise product `K ↦ ∏ᵢ W i K` of pointed simplicial sets, based at the constant
family of basepoints. -/
def PtPi : PtSSet.{u} where
  obj K := ⟨∀ i, (W i).obj K, fun i => ((W i).obj K).point⟩
  map θ := ⟨fun x i => ((W i).map θ).toFun (x i), funext fun i => ((W i).map θ).map_point⟩
  map_id K := Pointed.Hom.ext (funext fun x => funext fun i => by
    change ((W i).map (𝟙 K)).toFun (x i) = x i
    rw [(W i).map_id]; rfl)
  map_comp f g := Pointed.Hom.ext (funext fun x => funext fun i => by
    change ((W i).map (f ≫ g)).toFun (x i) = ((W i).map g).toFun (((W i).map f).toFun (x i))
    rw [(W i).map_comp]; rfl)

/-- The underlying simplicial set of `PtPi W` is literally the degreewise product. -/
lemma toSSet_PtPi : toSSet.obj (PtPi W) = SSetPi (fun i => toSSet.obj (W i)) := rfl

variable {W}

/-- Coordinate projections. -/
def pπ (i : ι) : PtPi W ⟶ W i where
  app K := ⟨fun x => x i, rfl⟩
  naturality _ _ _ := rfl

/-- Maps into `PtPi` from coordinates. -/
def plift {T : PtSSet.{u}} (g : ∀ i, T ⟶ W i) : T ⟶ PtPi W where
  app K := ⟨fun t i => ((g i).app K).toFun t, funext fun i => ((g i).app K).map_point⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun t => funext fun i =>
    congrArg (fun φ => φ.toFun t) ((g i).naturality θ))

@[reassoc (attr := simp)]
lemma plift_π {T : PtSSet.{u}} (g : ∀ i, T ⟶ W i) (i : ι) : plift g ≫ pπ i = g i := rfl

lemma phom_ext {T : PtSSet.{u}} {f g : T ⟶ PtPi W} (h : ∀ i, f ≫ pπ i = g ≫ pπ i) : f = g := by
  apply NatTrans.ext
  funext K
  apply Pointed.Hom.ext
  funext t
  funext i
  exact congrArg (fun φ => φ.toFun t) (NatTrans.congr_app (h i) K)

/-- The product of a family of pointed maps. -/
def piMap {W' : ι → PtSSet.{u}} (f : ∀ i, W i ⟶ W' i) : PtPi W ⟶ PtPi W' :=
  plift fun i => pπ i ≫ f i

@[reassoc (attr := simp)]
lemma piMap_π {W' : ι → PtSSet.{u}} (f : ∀ i, W i ⟶ W' i) (i : ι) :
    piMap f ≫ pπ i = pπ i ≫ f i := rfl

lemma toSSet_map_piMap {W' : ι → PtSSet.{u}} (f : ∀ i, W i ⟶ W' i) :
    toSSet.map (piMap f) = spiMap (fun i => toSSet.map (f i)) := rfl

lemma piMap_comp {W' W'' : ι → PtSSet.{u}} (f : ∀ i, W i ⟶ W' i) (g : ∀ i, W' i ⟶ W'' i) :
    piMap (fun i => f i ≫ g i) = piMap f ≫ piMap g := rfl

/-- Products of pullback squares are pullback squares. -/
theorem isPullback_piMap {P A B C : ι → PtSSet.{u}} {a : ∀ i, P i ⟶ A i} {b : ∀ i, P i ⟶ B i}
    {c : ∀ i, A i ⟶ C i} {d : ∀ i, B i ⟶ C i} (h : ∀ i, IsPullback (a i) (b i) (c i) (d i)) :
    IsPullback (piMap a) (piMap b) (piMap c) (piMap d) := by
  have w : piMap a ≫ piMap c = piMap b ≫ piMap d :=
    phom_ext fun i => by simp only [Category.assoc, piMap_π, piMap_π_assoc, (h i).w]
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _
    (fun s => plift fun i => (h i).lift (s.fst ≫ pπ i) (s.snd ≫ pπ i) (by
      have := congrArg (· ≫ pπ i) s.condition
      simpa only [Category.assoc, piMap_π] using this)) ?_ ?_ ?_)
  · intro s; exact phom_ext fun i => by simp
  · intro s; exact phom_ext fun i => by simp
  · intro s m h₁ h₂
    exact phom_ext fun i => by
      rw [plift_π]
      apply (h i).hom_ext
      · rw [IsPullback.lift_fst, ← h₁, Category.assoc, Category.assoc, piMap_π]
      · rw [IsPullback.lift_snd, ← h₂, Category.assoc, Category.assoc, piMap_π]

attribute [local instance] PointedSimplicialSetModel.PointedModel.modelCategory

/-- Products of fibrations are fibrations (pointed model). -/
instance fibration_piMap {W' : ι → PtSSet.{u}} (f : ∀ i, W i ⟶ W' i) [∀ i, Fibration (f i)] :
    Fibration (piMap f) := by
  rw [fibration_iff]
  change PointedSimplicialSetModel.PointedModel.fibP _
  rw [PointedSimplicialSetModel.PointedModel.fibP_iff, toSSet_map_piMap]
  exact rlp_spiMap _ _ fun i => (PointedSimplicialSetModel.PointedModel.fibP_iff _).1 ((fibration_iff (f i)).1 inferInstance)

/-- The product of terminal objects is terminal. -/
instance isIso_terminal_from_PtPi :
    IsIso (terminal.from (PtPi (fun _ : ι => ⊤_ PtSSet.{u}))) :=
  ⟨⟨plift fun _ => 𝟙 _, phom_ext fun _ => terminal.hom_ext _ _, terminal.hom_ext _ _⟩⟩

end PtPi

/-! ### Powers -/

section PtPow

/-- The `n`-th power `Wⁿ` of a pointed simplicial set. -/
abbrev PtPow (W : PtSSet.{u}) (n : ℕ) : PtSSet.{u} := PtPi (fun _ : Fin n => W)

/-- The underlying simplicial set of `Wⁿ` is literally `SSetPow`, the target of the Segal map. -/
lemma toSSet_PtPow (W : PtSSet.{u}) (n : ℕ) : toSSet.obj (PtPow W n) = SSetPow (toSSet.obj W) n :=
  rfl

/-- The power of a map. -/
abbrev powMap {W W' : PtSSet.{u}} (h : W ⟶ W') (n : ℕ) : PtPow W n ⟶ PtPow W' n :=
  piMap fun _ => h

lemma powMap_comp {W W' W'' : PtSSet.{u}} (h : W ⟶ W') (k : W' ⟶ W'') (n : ℕ) :
    powMap (h ≫ k) n = powMap h n ≫ powMap k n := rfl

lemma powMap_id (W : PtSSet.{u}) (n : ℕ) : powMap (𝟙 W) n = 𝟙 _ := rfl

theorem isPullback_powMap {P A B C : PtSSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ C} {d : B ⟶ C}
    (h : IsPullback a b c d) (n : ℕ) :
    IsPullback (powMap a n) (powMap b n) (powMap c n) (powMap d n) :=
  isPullback_piMap fun _ => h

attribute [local instance] PointedSimplicialSetModel.PointedModel.modelCategory

/-- The exchange `(W × W')ⁿ ≅ Wⁿ × W'ⁿ`. -/
def powProdIso (W W' : PtSSet.{u}) (n : ℕ) : PtPow (W ⨯ W') n ≅ PtPow W n ⨯ PtPow W' n where
  hom := prod.lift (powMap prod.fst n) (powMap prod.snd n)
  inv := plift fun i => prod.lift (prod.fst ≫ pπ i) (prod.snd ≫ pπ i)
  hom_inv_id := phom_ext fun i => by
    apply prod.hom_ext <;> simp
  inv_hom_id := by
    apply prod.hom_ext
    · exact phom_ext fun i => by simp
    · exact phom_ext fun i => by simp

/-- **The power of the endpoint fibration `(e₀, e₁)` is the endpoint fibration of the power.** -/
instance fibration_prodLift_powMap {P Z : PtSSet.{u}} (e₀ e₁ : P ⟶ Z) [Fibration (prod.lift e₀ e₁)]
    (n : ℕ) : Fibration (prod.lift (powMap e₀ n) (powMap e₁ n)) := by
  have e : prod.lift (powMap e₀ n) (powMap e₁ n) =
      powMap (prod.lift e₀ e₁) n ≫ (powProdIso Z Z n).hom := by
    apply prod.hom_ext
    · exact phom_ext fun i => by simp [powProdIso]
    · exact phom_ext fun i => by simp [powProdIso]
  rw [e]
  infer_instance

end PtPow

end StableAdams.GammaSpaceHomotopyTheory.SpecialPathConeClosure
