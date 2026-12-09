module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.BottHomotopy
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reduced mapping cylinder and the telescopic replacement of a spectrum

* `vtx`, `vtx_ne`: the vertices of `Δ[1]` in every degree;
* `CylRel`, **`cyl f`**: the reduced pointed mapping cylinder of a map `f : A ⟶ B` of
  `StableAdams.GammaSpaceHomotopyTheory.PtSSet` (degreewise
  `(A × Δ[1] ⊔ B)/((a, 1) ∼ f a, (∗, τ) ∼ ∗)`), with `cylI0 : A ⟶ cyl f` (the `0`-end;
  **`cylI0_mono`**) and the retraction `cylR : cyl f ⟶ B` (`cylI0_R : cylI0 ≫ cylR = f`);
* `qLev`, **`qSpec X`**, **`qCmp X : qSpec X ⟶ X`**: the telescopic replacement of a spectrum,
  `Q₀ = X₀`, `Qₙ₊₁ = cyl ((1 ∧ rₙ) ≫ σₙ)`, whose structure maps are the `0`-end inclusions, with the
  strict comparison map of spectra given by the retractions `rₙ`.

No statement that `cylR` (hence `qCmp`) is a weak equivalence is made here.
-/

noncomputable section

open CategoryTheory Matrix Set Topology StableAdams.GammaSpaceHomotopyTheory Simplicial
open StableAdams.ArithmeticFractureSquare.ClassicalAdams

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### The vertices of `Δ[1]` -/

/-- The degenerate vertex simplices of `Δ[1]`. -/
abbrev vtx (i : Fin 2) (K : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{0}).obj K := SSet.stdSimplex.const 1 i K

theorem vtx_map (i : Fin 2) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : (Δ[1] : SSet.{0}).map θ (vtx i K) = vtx i L :=
  rfl

theorem vtx_ne (K : SimplexCategoryᵒᵖ) : vtx 0 K ≠ vtx 1 K := fun h => by
  have h' := congrArg (fun τ => (SSet.stdSimplex.objEquiv τ).toOrderHom 0) h
  have h'' : (0 : Fin 2) = 1 := h'
  exact absurd h'' (by decide)

/-! ### The reduced mapping cylinder -/

section Cyl

variable {A B : PtSSet.{0}} (f : A ⟶ B)

/-- The identifications of the reduced mapping cylinder. -/
def CylRel (K : SimplexCategoryᵒᵖ) (x y : (A.obj K × (Δ[1] : SSet.{0}).obj K) ⊕ B.obj K) : Prop :=
  (∃ a : A.obj K, x = Sum.inl (a, vtx 1 K) ∧ y = Sum.inr ((f.app K).toFun a)) ∨
    ∃ τ : (Δ[1] : SSet.{0}).obj K, x = Sum.inl ((A.obj K).point, τ) ∧ y = Sum.inr (B.obj K).point

theorem CylRel.glue {K : SimplexCategoryᵒᵖ} (a : A.obj K) :
    CylRel f K (Sum.inl (a, vtx 1 K)) (Sum.inr ((f.app K).toFun a)) := Or.inl ⟨a, rfl, rfl⟩

theorem CylRel.base {K : SimplexCategoryᵒᵖ} (τ : (Δ[1] : SSet.{0}).obj K) :
    CylRel f K (Sum.inl ((A.obj K).point, τ)) (Sum.inr (B.obj K).point) := Or.inr ⟨τ, rfl, rfl⟩

/-- A degree of the cylinder. -/
def cylObj (K : SimplexCategoryᵒᵖ) : Pointed.{0} := ⟨Quot (CylRel f K), Quot.mk _ (Sum.inr (B.obj K).point)⟩

/-- The simplicial operators on representatives. -/
def cylFun {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    (A.obj K × (Δ[1] : SSet.{0}).obj K) ⊕ B.obj K → (A.obj L × (Δ[1] : SSet.{0}).obj L) ⊕ B.obj L :=
  Sum.map (fun p => ((A.map θ).toFun p.1, (Δ[1] : SSet.{0}).map θ p.2)) (B.map θ).toFun

theorem f_nat {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (a : A.obj K) :
    (B.map θ).toFun ((f.app K).toFun a) = (f.app L).toFun ((A.map θ).toFun a) :=
  (congrFun (congrArg Pointed.Hom.toFun (f.naturality θ)) a).symm

theorem cylFun_rel {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (x y : (A.obj K × (Δ[1] : SSet.{0}).obj K) ⊕ B.obj K)
    (h : CylRel f K x y) : (Quot.mk (CylRel f L) (cylFun θ x) : Quot (CylRel f L)) = Quot.mk _ (cylFun θ y) := by
  rcases h with ⟨a, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩
  · change Quot.mk (CylRel f L) (Sum.inl ((A.map θ).toFun a, vtx 1 L)) =
      Quot.mk _ (Sum.inr ((B.map θ).toFun ((f.app K).toFun a)))
    rw [f_nat]
    exact Quot.sound (CylRel.glue f _)
  · change Quot.mk (CylRel f L) (Sum.inl ((A.map θ).toFun (A.obj K).point, (Δ[1] : SSet.{0}).map θ τ)) =
      Quot.mk _ (Sum.inr ((B.map θ).toFun (B.obj K).point))
    rw [(A.map θ).map_point, (B.map θ).map_point]
    exact Quot.sound (CylRel.base f _)

/-- The simplicial operators. -/
def cylMap {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) : cylObj f K ⟶ cylObj f L :=
  ⟨Quot.lift (fun x => Quot.mk _ (cylFun θ x)) (cylFun_rel f θ),
    congrArg (fun b => Quot.mk (CylRel f L) (Sum.inr b)) (B.map θ).map_point⟩

theorem pt_map_id {X : PtSSet.{0}} (K : SimplexCategoryᵒᵖ) (x : X.obj K) : (X.map (𝟙 K)).toFun x = x := by
  rw [X.map_id]
  rfl

theorem pt_map_comp {X : PtSSet.{0}} {K L M : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (ζ : L ⟶ M) (x : X.obj K) :
    (X.map (θ ≫ ζ)).toFun x = (X.map ζ).toFun ((X.map θ).toFun x) := by
  rw [X.map_comp]
  rfl

/-- **The reduced pointed mapping cylinder.** -/
def cyl : PtSSet.{0} where
  obj K := cylObj f K
  map θ := cylMap f θ
  map_id K := Pointed.Hom.ext (funext fun z => by
    induction z using Quot.ind with
    | mk x =>
      rcases x with ⟨a, τ⟩ | b
      · change Quot.mk _ (Sum.inl ((A.map (𝟙 K)).toFun a, (Δ[1] : SSet.{0}).map (𝟙 K) τ)) = Quot.mk _ _
        rw [pt_map_id, show (Δ[1] : SSet.{0}).map (𝟙 K) τ = τ from
          ConcreteCategory.congr_hom ((Δ[1] : SSet.{0}).map_id K) τ]
      · change Quot.mk _ (Sum.inr ((B.map (𝟙 K)).toFun b)) = Quot.mk _ _
        rw [pt_map_id])
  map_comp θ ζ := Pointed.Hom.ext (funext fun z => by
    induction z using Quot.ind with
    | mk x =>
      rcases x with ⟨a, τ⟩ | b
      · change Quot.mk _ (Sum.inl ((A.map (θ ≫ ζ)).toFun a, (Δ[1] : SSet.{0}).map (θ ≫ ζ) τ)) =
          Quot.mk _ (Sum.inl ((A.map ζ).toFun ((A.map θ).toFun a),
            (Δ[1] : SSet.{0}).map ζ ((Δ[1] : SSet.{0}).map θ τ)))
        rw [pt_map_comp, show (Δ[1] : SSet.{0}).map (θ ≫ ζ) τ = (Δ[1] : SSet.{0}).map ζ ((Δ[1] : SSet.{0}).map θ τ) from
          ConcreteCategory.congr_hom ((Δ[1] : SSet.{0}).map_comp θ ζ) τ]
      · change Quot.mk _ (Sum.inr ((B.map (θ ≫ ζ)).toFun b)) =
          Quot.mk _ (Sum.inr ((B.map ζ).toFun ((B.map θ).toFun b)))
        rw [pt_map_comp])

/-- The `0`-end inclusion. -/
def cylI0 : A ⟶ cyl f where
  app K := ⟨fun a => Quot.mk _ (Sum.inl (a, vtx 0 K)), Quot.sound (CylRel.base f _)⟩
  naturality _ _ _ := rfl

theorem cylR_rel (K : SimplexCategoryᵒᵖ) (x y : (A.obj K × (Δ[1] : SSet.{0}).obj K) ⊕ B.obj K) (h : CylRel f K x y) :
    Sum.elim (fun p => (f.app K).toFun p.1) id x = Sum.elim (fun p => (f.app K).toFun p.1) id y := by
  rcases h with ⟨a, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩
  · rfl
  · exact (f.app K).map_point

/-- **The retraction onto the target end.** -/
def cylR : cyl f ⟶ B where
  app K := ⟨Quot.lift (Sum.elim (fun p => (f.app K).toFun p.1) id) (cylR_rel f K), rfl⟩
  naturality K L θ := Pointed.Hom.ext (funext fun z => by
    induction z using Quot.ind with
    | mk x =>
      rcases x with ⟨a, τ⟩ | b
      · exact (f_nat f θ a).symm
      · rfl)

theorem cylI0_R : cylI0 f ≫ cylR f = f := rfl

open Classical in
/-- The invariant recovering the source point away from the glued and base parts. -/
def cylJ (K : SimplexCategoryᵒᵖ) : Quot (CylRel f K) → Option (A.obj K) :=
  Quot.lift (Sum.elim (fun p => if p.2 = vtx 1 K ∨ p.1 = (A.obj K).point then none else some p.1) fun _ => none)
    fun x y h => by
      rcases h with ⟨a, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩
      · exact ite_T (Or.inl rfl) _ _
      · exact ite_T (Or.inr rfl) _ _

theorem cylI0_injective (K : SimplexCategoryᵒᵖ) : Function.Injective ((cylI0 f).app K).toFun := by
  classical
  intro a a' h
  have hJ := congrArg (cylJ f K) h
  change (if vtx 0 K = vtx 1 K ∨ a = (A.obj K).point then none else some a) =
    (if vtx 0 K = vtx 1 K ∨ a' = (A.obj K).point then none else some a') at hJ
  by_cases ha : a = (A.obj K).point
  · by_cases ha' : a' = (A.obj K).point
    · rw [ha, ha']
    · rw [ite_T (Or.inr ha), ite_F (by rintro (h | h); exacts [vtx_ne K h, ha' h])] at hJ
      exact absurd hJ (by simp)
  · by_cases ha' : a' = (A.obj K).point
    · rw [ite_F (by rintro (h | h); exacts [vtx_ne K h, ha h]), ite_T (Or.inr ha')] at hJ
      exact absurd hJ (by simp)
    · rw [ite_F (by rintro (h | h); exacts [vtx_ne K h, ha h]),
        ite_F (by rintro (h | h); exacts [vtx_ne K h, ha' h])] at hJ
      exact Option.some_injective _ hJ

/-- **The `0`-end inclusion is a monomorphism.** -/
instance cylI0_mono : Mono (PtSSet.toSSet.map (cylI0 f)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro K
  rw [mono_iff_injective]
  intro x y h
  exact cylI0_injective f K h

end Cyl

/-! ### The telescopic replacement -/

section Tel

variable (X : Spectrum.{0})

/-- The replacement levels with their retractions. -/
def qLev (n : ℕ) : (Q : PtSSet.{0}) × (Q ⟶ X.E n) :=
  Nat.rec (motive := fun n => (Q : PtSSet.{0}) × (Q ⟶ X.E n)) ⟨X.E 0, 𝟙 _⟩
    (fun n p => ⟨cyl (PtSSet.smashMap (𝟙 ptCircle.{0}) p.2 ≫ X.σ n),
      cylR (PtSSet.smashMap (𝟙 ptCircle.{0}) p.2 ≫ X.σ n)⟩) n

/-- **The telescopic replacement**: structure maps are the `0`-end inclusions. -/
def qSpec : Spectrum.{0} :=
  ⟨fun n => (qLev X n).1, fun n => cylI0 (PtSSet.smashMap (𝟙 ptCircle.{0}) (qLev X n).2 ≫ X.σ n)⟩

/-- **The strict comparison map of spectra** `qSpec X ⟶ X` (the retractions). -/
def qCmp : qSpec X ⟶ X :=
  ⟨fun n => (qLev X n).2, fun n => cylI0_R (PtSSet.smashMap (𝟙 ptCircle.{0}) (qLev X n).2 ≫ X.σ n)⟩

theorem qCmp_f_succ (n : ℕ) : (qCmp X).f (n + 1) = cylR (PtSSet.smashMap (𝟙 ptCircle.{0}) (qLev X n).2 ≫ X.σ n) :=
  rfl

end Tel

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
