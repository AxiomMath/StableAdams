module

public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULift
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.PrismPieces
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.ContractibleUnion
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.PrismWeaklyContractible
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The lifted prism resolution is weakly contractible in `SSet.{u}`

A simplicial contraction of `X : SSet.{0}` lifts along `UL : SSet.{0} ⥤ SSet.{u}`, so `Sⁿ₊` and the
pieces `P_{a,b} ≅ S^a_+ × S^{n-b}_-` of `Wⁿ` are weakly contractible in `SSet.{u}`; the lifted pieces
`P_k` cover `UL Wⁿ` and their intersections are lifted pieces, so `UL Wⁿ` is weakly contractible by the
finite contractible-union theorem in `SSet.{u}`. With `Δ[n] : SSet.{u}` contractible, `ρ_n` and `ψ_n`
are weak equivalences in `SSet.{u}`.

Universe-polymorphic counterpart of `StableAdams.SectionedFibrationClassification.PrismWeak`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification.Univ

universe u

namespace PrismWeakU

open SSet StableAdams.GammaSpaceHomotopyTheory ContrUnionU Pinched PinchedU

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- **A simplicial contraction to a vertex gives weak contractibility.** -/
theorem wcontr_of_homotopy {K : SSet.{u}} (v : K _⦋0⦌) (H : SSet.Homotopy (𝟙 K) (SSet.const v)) :
    WContr K := by
  have h1 : SimpWeak.SimpHomotopic (terminal.from K ≫ (SSet.const v : ⊤_ SSet.{u} ⟶ K)) (𝟙 K) := by
    rw [SSet.comp_const]
    exact Relation.EqvGen.symm _ _ (SimpWeak.SimpHomotopic.of_homotopy H)
  have h2 : SimpWeak.SimpHomotopic ((SSet.const v : ⊤_ SSet.{u} ⟶ K) ≫ terminal.from K) (𝟙 _) := by
    rw [show (SSet.const v : ⊤_ SSet.{u} ⟶ K) ≫ terminal.from K = 𝟙 _ from terminal.hom_ext _ _]
    exact Relation.EqvGen.refl _
  exact (simplicial_homotopy_equivalence_weak _ _ h1 h2).1

lemma wcontr_of_iso {K L : SSet.{u}} (e : K ≅ L) (h : WContr K) : WContr L := by
  unfold WContr at h ⊢
  rw [← KanQuillen.weakEquivalence_iff] at h ⊢
  have : terminal.from L = e.inv ≫ terminal.from K := terminal.hom_ext _ _
  rw [this]
  haveI := weq_of_isIso e.inv
  infer_instance

/-! ### Lifting contractions along `UL` -/

section Lift

variable {X : SSet.{0}} {v : X _⦋0⦌}

/-- `Δ[1]` across universes. -/
def d1 {U : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj U) : (Δ[1] : SSet.{0}).obj U :=
  stdSimplex.objEquiv.symm (stdSimplex.objEquiv t)

/-- The lifted homotopy `UL X × Δ[1] → UL X`. -/
noncomputable def ulH (H : SSet.Homotopy (𝟙 X) (SSet.const v)) :
    UL.{u}.obj X ⊗ (Δ[1] : SSet.{u}) ⟶ UL.{u}.obj X where
  app U := TypeCat.ofHom (fun z => ULift.up (H.h.app U (z.1.down, d1 z.2)))
  naturality U V θ := by
    ext z
    let w : (X ⊗ (Δ[1] : SSet.{0})).obj U := (z.1.down, d1 z.2)
    exact congrArg ULift.up (ConcreteCategory.congr_hom (H.h.naturality θ) w)

/-- **A contraction lifts along `UL`.** -/
noncomputable def ulHomotopy (H : SSet.Homotopy (𝟙 X) (SSet.const v)) :
    SSet.Homotopy (𝟙 (UL.{u}.obj X)) (SSet.const (show (UL.{u}.obj X) _⦋0⦌ from ULift.up v)) where
  h := ulH H
  h₀ := by
    ext U x
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ U) x.down)
  h₁ := by
    ext U x
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ U) x.down)
  rel := bot_tensor_ext _ _

lemma wcontr_UL (H : SSet.Homotopy (𝟙 X) (SSet.const v)) : WContr (UL.{u}.obj X) :=
  wcontr_of_homotopy _ (ulHomotopy H)

end Lift

/-! ### Lifted subcomplexes -/

section LiftSub

variable {X : SSet.{0}}

/-- The subcomplex of `UL X` lifted from a subcomplex of `X`. -/
def liftSub (A : X.Subcomplex) : (UL.{u}.obj X).Subcomplex where
  obj U := {x | x.down ∈ A.obj U}
  map θ _ hx := A.map θ hx

/-- `UL A ≅ liftSub A`. -/
noncomputable def liftSubIso (A : X.Subcomplex) : UL.{u}.obj (A : SSet.{0}) ≅ (liftSub.{u} A : SSet.{u}) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun x => ⟨ULift.up x.down.1, x.down.2⟩
      invFun := fun x => ULift.up ⟨x.1.down, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fun _ => rfl)

lemma mem_finset_inf {Y : SSet.{u}} {ι : Type*} (t : Finset ι) (A : ι → Y.Subcomplex) {U : SimplexCategoryᵒᵖ}
    (x : Y.obj U) : x ∈ (t.inf A).obj U ↔ ∀ i ∈ t, x ∈ (A i).obj U := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.inf_insert, Subfunctor.min_obj, Set.mem_inter_iff, ih, Finset.forall_mem_insert]

lemma liftSub_finset_inf {ι : Type*} (t : Finset ι) (A : ι → X.Subcomplex) :
    t.inf (fun i => liftSub.{u} (A i)) = liftSub.{u} (t.inf A) := by
  ext U x
  rw [mem_finset_inf]
  change _ ↔ x.down ∈ (t.inf A).obj U
  rw [PrismWeak.mem_finset_inf]
  rfl

end LiftSub

/-! ### The standard simplex contracts to its last vertex -/

section Std

variable (n : ℕ)

lemma lastFun_mono {U : SimplexCategoryᵒᵖ} (σ : (Δ[n] : SSet.{u}).obj U) (τ : (Δ[1] : SSet.{u}).obj U) :
    Monotone (fun t => if (stdSimplex.objEquiv τ).toOrderHom t = 1 then Fin.last n
      else (stdSimplex.objEquiv σ).toOrderHom t) := by
  intro t t' h
  have hτ := (stdSimplex.objEquiv τ).toOrderHom.monotone h
  have hσ := (stdSimplex.objEquiv σ).toOrderHom.monotone h
  dsimp only
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    have : (stdSimplex.objEquiv τ).toOrderHom t' = 0 := by
      rcases Fin.exists_fin_two.1 ⟨_, rfl⟩ with e | e
      · exact e
      · exact absurd e h2
    rw [h1, this] at hτ
    exact absurd hτ (by decide)
  · exact Fin.le_last _
  · exact hσ

/-- The contraction `Δ[n] × Δ[1] → Δ[n]`: identity at `0`, the last vertex at `1`. -/
noncomputable def stdContrH : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app U := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun t => if (stdSimplex.objEquiv z.2).toOrderHom t = 1 then Fin.last n
      else (stdSimplex.objEquiv z.1).toOrderHom t, lastFun_mono n z.1 z.2⟩)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z => rfl

lemma stdContrH_zero : ι₀ ≫ stdContrH.{u} n = 𝟙 _ := by
  ext U σ
  apply stdSimplex.objEquiv.injective
  ext t : 3
  change (if (0 : Fin 2) = 1 then Fin.last n else (stdSimplex.objEquiv σ).toOrderHom t) = _
  rw [ite_eq_right (by decide)]
  rfl

lemma stdContrH_one : ι₁ ≫ stdContrH.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) := by
  ext U σ
  apply stdSimplex.objEquiv.injective
  ext t : 3
  change (if (1 : Fin 2) = 1 then Fin.last n else (stdSimplex.objEquiv σ).toOrderHom t) = _
  rw [ite_eq_left rfl]
  rfl

/-- **`Δ[n]` contracts to its last vertex** (in `SSet.{u}`). -/
noncomputable def stdContraction : SSet.Homotopy (𝟙 (Δ[n] : SSet.{u}))
    (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))) where
  h := stdContrH n
  h₀ := stdContrH_zero n
  h₁ := stdContrH_one n
  rel := bot_tensor_ext _ _

end Std

/-! ### The prism resolution -/

section Prism

variable {n : ℕ}

/-- **Each lifted piece `P_{a,b}` is weakly contractible.** -/
theorem wcontr_piece (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    WContr (liftSub.{u} (piece (n := n) a b) : SSet.{u}) := by
  have h : WContr (UL.{u}.obj (Sp a ⊗ flagSSet (Fin (n - b + 1))ᵒᵈ)) :=
    wcontr_UL (PrismWeak.prodHomotopy (contractionPlus a) (contractionMinus (n - b)))
  have h' := wcontr_of_iso (UL.{u}.mapIso (pieceIso a b hab hb)) h
  rw [range_pieceMap] at h'
  exact wcontr_of_iso (liftSubIso _) h'

lemma inf_pieces (t : Finset (Fin (n + 1))) (ht : t.Nonempty) :
    t.inf (fun k => liftSub.{u} (piece (n := n) k.val k.val)) =
      liftSub.{u} (piece (t.min' ht).val (t.max' ht).val) := by
  rw [liftSub_finset_inf, PrismWeak.inf_pieces t ht]

lemma iSup_pieces : (⨆ k : Fin (n + 1), liftSub.{u} (piece (n := n) k.val k.val)) = ⊤ := by
  ext U w
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  exact piece_cover w.down

/-- **`Wⁿ` is nonempty and weakly contractible in `SSet.{u}`.** -/
theorem wcontr_W (n : ℕ) : WContr (WL.{u} n) := by
  have h := finite_contractible_subobject_union (fun k : Fin (n + 1) => liftSub.{u} (piece (n := n) k.val k.val))
    fun t ht => by
      rw [inf_pieces t ht]
      exact ⟨⟨ULift.up (basePair 0), basePair_mem _ _ (Nat.lt_succ_iff.1 (t.max' ht).2) 0⟩,
        wcontr_piece _ _ (Finset.min'_le_max' _ ht) (Nat.lt_succ_iff.1 (t.max' ht).2)⟩
  rw [iSup_pieces] at h
  exact wcontr_of_iso (Subcomplex.topIso _) h

lemma wcontr_Sp (n : ℕ) : WContr (SpL.{u} n) := wcontr_UL (contractionPlus n)

lemma wcontr_std (n : ℕ) : WContr (Δ[n] : SSet.{u}) := wcontr_of_homotopy _ (stdContraction n)

/-- A map between weakly contractible simplicial sets is a weak equivalence. -/
lemma weq_of_wcontr {K L : SSet.{u}} (f : K ⟶ L) (hK : WContr K) (hL : WContr L) :
    SSetW.IsWeakEquivalence f := by
  unfold WContr at hK hL
  rw [← KanQuillen.weakEquivalence_iff] at hK hL ⊢
  have : f ≫ terminal.from L = terminal.from K := terminal.hom_ext _ _
  haveI : WeakEquivalence (f ≫ terminal.from L) := by rw [this]; exact hK
  exact weakEquivalence_of_postcomp f (terminal.from L)

/-- **`ρ_n : Wⁿ → Sⁿ₊` is a weak equivalence** in `SSet.{u}`. -/
theorem rhoL_weq (n : ℕ) : SSetW.IsWeakEquivalence (rhoL.{u} n) := weq_of_wcontr _ (wcontr_W n) (wcontr_Sp n)

/-- **`ψ_n : Sⁿ₊ → Δ[n]` is a weak equivalence** in `SSet.{u}`. -/
theorem psiL_weq (n : ℕ) : SSetW.IsWeakEquivalence (psiL.{u} n) := weq_of_wcontr _ (wcontr_Sp n) (wcontr_std n)

end Prism

end PrismWeakU

end StableAdams.SectionedFibrationClassification.Univ
