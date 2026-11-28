module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Subspectrum
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.FiniteSupport
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialSet.Cardinality.WeakMonoDeformation
import StableAdams.AlgebraicTopology.SimplicialSet.Cardinality.SubcomplexSize
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.FillingFunctorProperties
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.SubcomplexImage
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Countable weak subpair enlargement for symmetric spectra

Let `f : A ⟶ B` be level monomorphic and level weak, with image subspectrum `A' ⊆ B`.  At each
level `m`, `T A'_m ⊆ T B_m` is a weak monomorphism of Kan complexes, so it admits a strong
deformation `ρ_m, H_m` (`KanFill.exists_deformation_of_weak_mono`).  Starting from a countable
subspectrum `D₀`, adjoin the finite supports of all `ρ_m`- and `H_m`-images of simplices of
`T D_m` at all levels, then take the generated subspectrum; iterate countably often.  The union
`D` is a countable subspectrum stable under all `ρ_m, H_m`, so `T (A' ∩ D)_m = T A'_m ∩ T D_m` is a
deformation retract of `T D_m`; hence `(A' ∩ D)_m ⟶ D_m` is a weak equivalence for every `m`
(`countable_symmetric_weak_subpair_enlargement`).  Basepoints are always included, so the statement holds
for all components and levels.
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite Cardinal
  CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification.SymSp.Sub

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet StableAdams.SectionedFibrationClassification.SymSp ProjLevel KanFill StableAdams.GammaSpaceHomotopyTheory

noncomputable section

variable {B : SymmetricSpectrum}

lemma T_weak {X Y : SSet.{0}} (f : X ⟶ Y) (h : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (T.map f) := by
  have e := uT.naturality f
  have hw : SSetW.IsWeakEquivalence (uT.app _ ≫ T.map f) := by
    rw [← e]
    exact h.comp ((countable_free_kan_filling_functor.1 _).2.2.2)
  exact SSetW.IsWeakEquivalence.of_comp_right ((countable_free_kan_filling_functor.1 _).2.2.2) hw

lemma weak_of_T {X Y : SSet.{0}} (f : X ⟶ Y) (h : SSetW.IsWeakEquivalence (T.map f)) :
    SSetW.IsWeakEquivalence f := by
  have e := uT.naturality f
  have hw : SSetW.IsWeakEquivalence (f ≫ uT.app _) := by
    change SSetW.IsWeakEquivalence ((𝟭 _).map f ≫ uT.app _)
    rw [e]
    exact ((countable_free_kan_filling_functor.1 _).2.2.2).comp h
  exact SSetW.IsWeakEquivalence.of_comp_left ((countable_free_kan_filling_functor.1 _).2.2.2) hw

/-- A chosen finite support of a simplex of `T X`. -/
def supp {X : SSet.{0}} {U : SimplexCategoryᵒᵖ} (z : (T.obj X).obj U) :
    Finset (Σ n : ℕ, X _⦋n⦌) := (exists_support z).choose

lemma mem_Tsub_supp {X : SSet.{0}} {U : SimplexCategoryᵒᵖ} (z : (T.obj X).obj U) :
    z ∈ (Tsub (genSub (supp z))).obj U := (exists_support z).choose_spec

variable (ρ : ∀ m, T.obj (Lv B m) ⟶ T.obj (Lv B m))
  (H : ∀ m, T.obj (Lv B m) ⊗ Δ[1] ⟶ T.obj (Lv B m))

/-- Index of the simplices of `T W_m`. -/
abbrev Idx₁ (W : Fam B) (m : ℕ) := Σ n : ℕ, (Tsub (W m)).obj (op ⦋n⦌)

/-- Index of the simplices of `T W_m × Δ[1]`. -/
abbrev Idx₂ (W : Fam B) (m : ℕ) := Σ n : ℕ, (Tsub (W m)).obj (op ⦋n⦌) × (Δ[1] : SSet.{0}) _⦋n⦌

/-- Adjoin the supports of all `ρ_m`- and `H_m`-images. -/
def addSupp (W : Fam B) : Fam B := fun m =>
  W m ⊔ ((⨆ i : Idx₁ W m, genSub (supp ((ρ m).app _ i.2.1))) ⊔
    (⨆ i : Idx₂ W m, genSub (supp ((H m).app _ (i.2.1.1, i.2.2)))))

/-- **One enlargement step.** -/
def Φ (D : SubSp B) : SubSp B := closure (addSupp ρ H D.lv)

lemma le_Φ (D : SubSp B) : D ≤ Φ ρ H D := fun m =>
  (le_sup_left : D.lv m ≤ addSupp ρ H D.lv m).trans (le_closure (addSupp ρ H D.lv) m)

lemma ρ_mem_Φ (D : SubSp B) (m : ℕ) {U : SimplexCategoryᵒᵖ} (x : (T.obj (Lv B m)).obj U)
    (hx : x ∈ (Tsub (D.lv m)).obj U) : (ρ m).app U x ∈ (Tsub ((Φ ρ H D).lv m)).obj U := by
  obtain ⟨⟨n⟩⟩ := U
  refine Tsub_mono ?_ _ (mem_Tsub_supp ((ρ m).app _ x))
  refine le_trans ?_ (le_closure (addSupp ρ H D.lv) m)
  exact le_sup_of_le_right (le_sup_of_le_left
    (le_iSup_of_le (⟨n, ⟨x, hx⟩⟩ : Idx₁ D.lv m) le_rfl))

lemma H_mem_Φ (D : SubSp B) (m : ℕ) {U : SimplexCategoryᵒᵖ} (x : (T.obj (Lv B m)).obj U)
    (t : (Δ[1] : SSet.{0}).obj U) (hx : x ∈ (Tsub (D.lv m)).obj U) :
    (H m).app U (x, t) ∈ (Tsub ((Φ ρ H D).lv m)).obj U := by
  obtain ⟨⟨n⟩⟩ := U
  refine Tsub_mono ?_ _ (mem_Tsub_supp ((H m).app _ (x, t)))
  refine le_trans ?_ (le_closure (addSupp ρ H D.lv) m)
  exact le_sup_of_le_right (le_sup_of_le_right
    (le_iSup_of_le (⟨n, (⟨x, hx⟩, t)⟩ : Idx₂ D.lv m) le_rfl))

lemma size_Tsub_le {X : SSet.{0}} (W : X.Subcomplex) (hW : size (W : SSet.{0}) ≤ ℵ₀) :
    size (Tsub W : SSet.{0}) ≤ ℵ₀ :=
  (size_range_le _).trans (size_T_le le_rfl hW)

lemma addSupp_countable {W : Fam B} (hW : FamCountable W) : FamCountable (addSupp ρ H W) := by
  rw [famCountable_iff_size] at hW ⊢
  intro m
  have h₁ : #(Idx₁ W m) ≤ ℵ₀ := size_Tsub_le _ (hW m)
  have h₂ : #(Idx₂ W m) ≤ ℵ₀ := by
    refine mk_sigma_countable_le le_rfl fun n => ?_
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le le_rfl ((mk_obj_le_size (Tsub (W m) : SSet.{0}) n).trans
      (size_Tsub_le _ (hW m))) mk_le_aleph0
  refine size_sup_le le_rfl (hW m) (size_sup_le le_rfl ?_ ?_)
  · exact size_iSup_le le_rfl _ h₁ fun i => size_genSub_le _
  · exact size_iSup_le le_rfl _ h₂ fun i => size_genSub_le _

lemma Φ_countable {D : SubSp B} (hD : D.Countable) : (Φ ρ H D).Countable :=
  closure_countable (addSupp_countable ρ H hD)

/-- The enlargement chain. -/
def Vseq (D₀ : SubSp B) (k : ℕ) : SubSp B :=
  Nat.rec (motive := fun _ => SubSp B) D₀ (fun _ D => Φ ρ H D) k

lemma Vseq_mono (D₀ : SubSp B) : Monotone (Vseq ρ H D₀) :=
  monotone_nat_of_le_succ fun k => le_Φ ρ H _

lemma Vseq_countable {D₀ : SubSp B} (hD₀ : D₀.Countable) (k : ℕ) : (Vseq ρ H D₀ k).Countable := by
  induction k with
  | zero => exact hD₀
  | succ k ih => exact Φ_countable ρ H ih

/-- The union of the enlargement chain. -/
def Vlim (D₀ : SubSp B) : SubSp B := SubSp.iSupNat (Vseq ρ H D₀) (Vseq_mono ρ H D₀)

lemma Vlim_countable {D₀ : SubSp B} (hD₀ : D₀.Countable) : (Vlim ρ H D₀).Countable := by
  have : _root_.Countable (Σ k : ℕ, Σ m : ℕ, Σ n : ℕ, ((Vseq ρ H D₀ k).lv m).obj (op ⦋n⦌)) := by
    have := fun k => Vseq_countable ρ H hD₀ k
    unfold SubSp.Countable FamCountable at this
    infer_instance
  let g : (Σ k : ℕ, Σ m : ℕ, Σ n : ℕ, ((Vseq ρ H D₀ k).lv m).obj (op ⦋n⦌)) →
      Σ m : ℕ, Σ n : ℕ, ((Vlim ρ H D₀).lv m).obj (op ⦋n⦌) :=
    fun z => ⟨z.2.1, z.2.2.1, ⟨z.2.2.2.1, (KanFill.mem_iSup_obj _ _).2 ⟨z.1, z.2.2.2.2⟩⟩⟩
  have hg : Function.Surjective g := by
    rintro ⟨m, n, x, hx⟩
    obtain ⟨k, hk⟩ := (KanFill.mem_iSup_obj _ _).1 hx
    exact ⟨⟨k, m, n, x, hk⟩, rfl⟩
  exact hg.countable

lemma Tsub_Vlim (D₀ : SubSp B) (m : ℕ) :
    Tsub ((Vlim ρ H D₀).lv m) = ⨆ k, Tsub ((Vseq ρ H D₀ k).lv m) :=
  Tsub_iSup _ (Monotone.directed_le fun _ _ h => Vseq_mono ρ H D₀ h m)

lemma ρ_mem_Vlim (D₀ : SubSp B) (m : ℕ) {U : SimplexCategoryᵒᵖ} (x : (T.obj (Lv B m)).obj U)
    (hx : x ∈ (Tsub ((Vlim ρ H D₀).lv m)).obj U) :
    (ρ m).app U x ∈ (Tsub ((Vlim ρ H D₀).lv m)).obj U := by
  rw [Tsub_Vlim, mem_iSup_obj] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨k + 1, ρ_mem_Φ ρ H _ m x hk⟩

lemma H_mem_Vlim (D₀ : SubSp B) (m : ℕ) {U : SimplexCategoryᵒᵖ} (x : (T.obj (Lv B m)).obj U)
    (t : (Δ[1] : SSet.{0}).obj U) (hx : x ∈ (Tsub ((Vlim ρ H D₀).lv m)).obj U) :
    (H m).app U (x, t) ∈ (Tsub ((Vlim ρ H D₀).lv m)).obj U := by
  rw [Tsub_Vlim, mem_iSup_obj] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  exact ⟨k + 1, H_mem_Φ ρ H _ m x t hk⟩

/-- The image of a level monomorphism is level weakly included when the map is level weak. -/
lemma image_ι_weak {A : SymmetricSpectrum} (f : A ⟶ B) (hm : levelMono f) (hw : levelW f)
    (m : ℕ) : SSetW.IsWeakEquivalence ((SubSp.image f).lv m).ι := by
  have hm' : Mono (lev m f) := hm m
  have e : lev m f = Subcomplex.toRange (lev m f) ≫ ((SubSp.image f).lv m).ι :=
    (Subcomplex.toRange_ι _).symm
  have hmono : Mono (Subcomplex.toRange (lev m f)) := by
    rw [e] at hm'
    exact mono_of_mono _ ((SubSp.image f).lv m).ι
  have hiso : IsIso (Subcomplex.toRange (lev m f)) := isIso_of_mono_of_epi _
  have h := hw m
  rw [e] at h
  exact SSetW.IsWeakEquivalence.of_comp_right (@SSetW.isWeakEquivalence_of_isIso _ _ _ hiso) h

/-- The deformation of `T A'_m` inside `T B_m`. -/
lemma exists_level_deformation {A : SymmetricSpectrum} (f : A ⟶ B) (hm : levelMono f)
    (hw : levelW f) (m : ℕ) :
    ∃ (ρ : T.obj (Lv B m) ⟶ T.obj (Lv B m)) (H : T.obj (Lv B m) ⊗ Δ[1] ⟶ T.obj (Lv B m)),
      Subcomplex.range ρ ≤ Tsub ((SubSp.image f).lv m) ∧
      (∀ U x, x ∈ (Tsub ((SubSp.image f).lv m)).obj U → ρ.app U x = x) ∧
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = ρ := by
  obtain ⟨ρ, H, h₁, h₂, h₃, h₄, -⟩ :=
    exists_deformation_of_weak_mono (T.map ((SubSp.image f).lv m).ι)
      (T_weak _ (image_ι_weak f hm hw m))
  refine ⟨ρ, H, h₁, ?_, h₃, h₄⟩
  rintro U _ ⟨a, rfl⟩
  exact congrArg (fun φ => φ.app U a) h₂

end

open SubSp in
/-- **Countable weak subpair enlargement**.
(1) A countable family of simplices generates a countable subspectrum: for every countable family
`W` of subcomplexes of the levels of `B`, the generated subspectrum `closure W` contains `W`, is
contained in every subspectrum containing `W`, and is countable.
(2) If `f : A ⟶ B` is level monomorphic and level weak, with image subspectrum `A'`, every countable
subspectrum `D₀ ⊆ B` is contained in a countable subspectrum `D` such that `(A' ∩ D)_m ⟶ D_m` is a
weak equivalence of simplicial sets for every level `m` (all components; basepoints included). -/
theorem countable_symmetric_weak_subpair_enlargement {B : SymmetricSpectrum} :
    (∀ W : Fam B, FamCountable W →
      (∀ m, W m ≤ (closure W).lv m) ∧ (∀ D : SubSp B, (∀ m, W m ≤ D.lv m) → closure W ≤ D) ∧
        (closure W).Countable) ∧
    (∀ {A : SymmetricSpectrum} (f : A ⟶ B), levelMono f → levelW f →
      ∀ D₀ : SubSp B, D₀.Countable →
        ∃ D : SubSp B, D₀ ≤ D ∧ D.Countable ∧
          ∀ m : ℕ, SSetW.IsWeakEquivalence
            (Subcomplex.homOfLE (inf_le_right : (image f).lv m ⊓ D.lv m ≤ D.lv m))) := by
  refine ⟨fun W hW => ⟨le_closure W, closure_le W, closure_countable hW⟩, ?_⟩
  intro A f hm hw D₀ hD₀
  choose ρ H hρA hρid h₀ h₁ using exists_level_deformation f hm hw
  let V := Vlim ρ H D₀
  refine ⟨V, le_iSupNat (Vseq ρ H D₀) (Vseq_mono ρ H D₀) 0, Vlim_countable ρ H hD₀, fun m => ?_⟩
  have hKL : Tsub ((image f).lv m ⊓ V.lv m) ≤ Tsub (V.lv m) := Tsub_mono inf_le_right
  have hw' := weak_of_restricted_deformation (ρ m) (H m) (h₀ m) (h₁ m) hKL
    (fun U x hx => by
      rw [Tsub_inf]
      exact ⟨hρA m _ ⟨x, rfl⟩, ρ_mem_Vlim ρ H D₀ m x hx⟩)
    (fun U x hx => hρid m U x (by rw [Tsub_inf] at hx; exact hx.1))
    (fun U x t hx => H_mem_Vlim ρ H D₀ m x t hx)
  apply weak_of_T
  let k := Subcomplex.homOfLE (inf_le_right : (image f).lv m ⊓ V.lv m ≤ V.lv m)
  have hcomp : T.map ((image f).lv m ⊓ V.lv m).ι = T.map k ≫ T.map (V.lv m).ι := by
    rw [← T.map_comp, Subcomplex.homOfLE_ι]
  have he : T.map k = Subcomplex.toRange (T.map ((image f).lv m ⊓ V.lv m).ι) ≫
      Subcomplex.homOfLE hKL ≫ inv (Subcomplex.toRange (T.map (V.lv m).ι)) := by
    rw [← Category.assoc, IsIso.eq_comp_inv, ← cancel_mono (Tsub (V.lv m)).ι, Category.assoc,
      Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι, Subcomplex.toRange_ι, hcomp]
  rw [he]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hw'.comp (SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.SectionedFibrationClassification.SymSp.Sub
