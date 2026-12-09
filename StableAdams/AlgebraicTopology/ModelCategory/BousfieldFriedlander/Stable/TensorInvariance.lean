module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.Contraction
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.TrivialCofibration
import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.WeakInvariance
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.SimplicialEnrichment
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystemTransitions
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Gluing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tensor invariance of stable weak equivalences for finite face complexes

For a stable weak equivalence `f : E ⟶ F` of strict sequential spectra (no cofibrancy) and the
tensor `E ⊗ K` (`StableAdams.GammaSpaceHomotopyTheory.Spectrum.tensor`, levels `Eₙ ∧ K₊`):

* `f ⊗ Δ[m]` is stable weak (`tensor_simplex_weak`): the vertex `* → Δ[m]` is a monomorphic weak
  equivalence (the contraction of `Δ[m]`), so `Eₙ ∧ *₊ → Eₙ ∧ Δ[m]₊` is weak (the
  pointed pushout-product theorem with `* → Eₙ`), and two-out-of-three with the unit
  isomorphism `E ⊗ * ≅ E`;
* `f ⊗ K` is an isomorphism for an empty `K` (`tensor_empty_weak`);
* the class of `K` with `f ⊗ K` stable weak for all stable weak `f` (`TensorInvariant`) is closed
  under isomorphism and under pushouts along a monomorphism (`tensorInvariant_pushout`: the tensor
  preserves the pushout, being a left adjoint, and sends monomorphisms to level monomorphisms;
  then the stable gluing lemma);
* hence every finite face complex `⋃_{S ∈ 𝒮} face S ⊆ Δ[N]` (`faceComplex 𝒮`) is tensor
  invariant (`tensorInvariant_faceComplex`; induction on the face sizes, attaching one face
  along its intersection with the previous union), in particular `Δ[m]` and `∂Δ[m]`
  (`stableFiniteFaceTensorInvariance`).

Model decision: a "finite simplicial complex of faces of finitely many standard simplices, with
the actual common-face identifications" is modelled as a finite union of faces of one standard
simplex `Δ[N]` (Mathlib `SSet.stdSimplex.face`, as a subcomplex), which covers every finite
ordered simplicial complex (vertices ordered inside `Fin (N + 1)`), `Δ[m]` and `∂Δ[m]`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

open PtSSet Spectrum

attribute [local instance] KanQuillen.modelCategory

/-- A map of pointed simplicial sets all of whose levels are subsingletons is an isomorphism. -/
theorem isIso_of_subsingleton {X Y : PtSSet.{u}} (f : X ⟶ Y) (hX : ∀ k, Subsingleton (X.obj k))
    (hY : ∀ k, Subsingleton (Y.obj k)) : IsIso f := by
  refine ⟨toPt Y ≫ fromPt X, ?_, ?_⟩
  · ext k x; exact Subsingleton.elim _ _
  · ext k x; exact Subsingleton.elim _ _

theorem smash_pt_subsingleton (Y : PtSSet.{u}) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((smash pt Y).obj k) := by
  refine ⟨fun z z' => ?_⟩
  obtain ⟨x, y, rfl⟩ := PointedSmash.mk_surjective z
  obtain ⟨x', y', rfl⟩ := PointedSmash.mk_surjective z'
  exact (PointedSmash.mk_eq_mk_iff _ _ _ _).2 (Or.inr ⟨Or.inl (Subsingleton.elim _ _),
    Or.inl (Subsingleton.elim _ _)⟩)

/-- The vertex `* ⟶ Δ[m]` (the last vertex), from the monoidal unit. -/
def vtx (m : ℕ) : 𝟙_ SSet.{u} ⟶ Δ[m] := SSet.const (RelativeCategoryHammocks.DeltaComma.lastVertex.{u} m)

theorem vtx_weak (m : ℕ) : SSetW.IsWeakEquivalence (vtx.{u} m) := by
  have hv : SSetW.IsWeakEquivalence (SSet.const (RelativeCategoryHammocks.DeltaComma.lastVertex.{u} m) : Δ[0] ⟶ Δ[m]) :=
    SignedWordHammockDiagram.BarCof.vertex_weak_of_toPoint (RelativeCategoryHammocks.DeltaComma.isWeakEquivalence_toPoint_of_contraction
      _ _ (RelativeCategoryHammocks.DeltaComma.ι₀_stdContraction m) (RelativeCategoryHammocks.DeltaComma.ι₁_stdContraction m)) _
  rw [← KanQuillen.weakEquivalence_iff] at hv ⊢
  let e : 𝟙_ SSet.{u} ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have he : IsIso e := ⟨CartesianMonoidalCategory.toUnit _,
    CartesianMonoidalCategory.toUnit_unique _ _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hc : vtx m = e ≫ SSet.const (RelativeCategoryHammocks.DeltaComma.lastVertex.{u} m) := rfl
  rw [hc]
  infer_instance

instance vtx_mono (m : ℕ) : Mono (vtx.{u} m) := by
  have : vtx m ≫ CartesianMonoidalCategory.toUnit _ = 𝟙 _ :=
    CartesianMonoidalCategory.toUnit_unique _ _
  have : Mono (vtx m ≫ CartesianMonoidalCategory.toUnit _) := by rw [this]; infer_instance
  exact mono_of_mono _ (CartesianMonoidalCategory.toUnit _)

theorem smash_plus_weak (A : PtSSet.{u}) {K L : SSet.{u}} (j : K ⟶ L) [Mono j]
    (hj : SSetW.IsWeakEquivalence j) :
    SSetW.IsWeakEquivalence (toSSet.map (smashMap (𝟙 A) (plus.map j))) := by
  have hi : Mono (toSSet.map (fromPt A)) := (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).2 (by
    rw [PtSSet.mono_iff_injective]; intro k x y _; exact Subsingleton.elim _ _)
  have h := (PointedSimplicialSetModel.PointedModel.tensorPP_cofibration (fromPt A) j hi).2 (Or.inr hj)
  have : IsIso (smashMap (𝟙 pt) (plus.map j)) :=
    isIso_of_subsingleton _ (smash_pt_subsingleton _) (smash_pt_subsingleton _)
  rw [← PointedSimplicialSetModel.PointedModel.inl_smashPP (fromPt A) (plus.map j), Functor.map_comp]
  rw [← KanQuillen.weakEquivalence_iff] at h ⊢
  infer_instance


theorem smash_subsingleton_right (A Y : PtSSet.{u}) (k : SimplexCategoryᵒᵖ)
    (hY : Subsingleton (Y.obj k)) : Subsingleton ((smash A Y).obj k) := by
  refine ⟨fun z z' => ?_⟩
  obtain ⟨x, y, rfl⟩ := PointedSmash.mk_surjective z
  obtain ⟨x', y', rfl⟩ := PointedSmash.mk_surjective z'
  exact (PointedSmash.mk_eq_mk_iff _ _ _ _).2 (Or.inr ⟨Or.inr (Subsingleton.elim _ _),
    Or.inr (Subsingleton.elim _ _)⟩)

theorem isStableWeak_of_isIso {E F : Spectrum.{u}} (f : E ⟶ F) [IsIso f] :
    IsStableWeakEquivalence f := fun q =>
  (inferInstance : IsIso ((stableFunctor q).map f))

theorem tensor_bifunctor {E F : Spectrum.{u}} (f : E ⟶ F) {K L : SSet.{u}} (g : K ⟶ L) :
    tensorMapLeft f K ≫ tensorMapRight F g = tensorMapRight E g ≫ tensorMapLeft f L :=
  hom_ext fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

theorem tensor_unit_weak {E F : Spectrum.{u}} (f : E ⟶ F) (hf : IsStableWeakEquivalence f) :
    IsStableWeakEquivalence (tensorMapLeft f (𝟙_ SSet.{u})) := by
  have e : tensorMapLeft f (𝟙_ SSet.{u}) = ((SignedWordHammockDiagram.StrictSimplicial.tensorUnitIso E).hom ≫ f) ≫
      (SignedWordHammockDiagram.StrictSimplicial.tensorUnitIso F).inv := by
    rw [← SignedWordHammockDiagram.StrictSimplicial.tensorUnitIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [e]
  exact RelativeCategoryHammocks.stableWeakEquivalences.comp_mem _ _
    (RelativeCategoryHammocks.stableWeakEquivalences.comp_mem _ _ (isStableWeak_of_isIso _) hf)
    (isStableWeak_of_isIso _)

/-- **`f ⊗ Δ[m]` is stable weak** for every stable weak `f`. -/
theorem tensor_simplex_weak {E F : Spectrum.{u}} (f : E ⟶ F) (hf : IsStableWeakEquivalence f)
    (m : ℕ) : IsStableWeakEquivalence (tensorMapLeft f Δ[m]) := by
  have hE : RelativeCategoryHammocks.stableWeakEquivalences (tensorMapRight E (vtx m)) :=
    RelativeCategoryHammocks.levelWeak_le_stableWeak fun n => smash_plus_weak (E.E n) (vtx m) (vtx_weak m)
  have hF : IsStableWeakEquivalence (tensorMapRight F (vtx m)) :=
    RelativeCategoryHammocks.levelWeak_le_stableWeak fun n => smash_plus_weak (F.E n) (vtx m) (vtx_weak m)
  have h1 : RelativeCategoryHammocks.stableWeakEquivalences (tensorMapRight E (vtx m) ≫ tensorMapLeft f Δ[m]) := by
    rw [← tensor_bifunctor]
    exact RelativeCategoryHammocks.stableWeakEquivalences.comp_mem _ _ (tensor_unit_weak f hf) hF
  exact RelativeCategoryHammocks.stableWeakEquivalences.of_precomp _ _ hE h1

/-- **`f ⊗ K` is stable weak (an isomorphism) when `K` is empty.** -/
theorem tensor_empty_weak {E F : Spectrum.{u}} (f : E ⟶ F) (K : SSet.{u})
    (hK : ∀ k, IsEmpty (K.obj k)) : IsStableWeakEquivalence (tensorMapLeft f K) := by
  have hP : ∀ k, Subsingleton ((plus.obj K).obj k) := fun k => ⟨fun a b => by
    rcases a with _ | a
    · rcases b with _ | b
      · rfl
      · exact (hK k).elim b
    · exact (hK k).elim a⟩
  have : IsIso (tensorMapLeft f K) := isIso_of_level _ fun n =>
    isIso_of_subsingleton _ (fun k => smash_subsingleton_right _ _ k (hP k))
      (fun k => smash_subsingleton_right _ _ k (hP k))
  exact isStableWeak_of_isIso _


/-- The property of a parameter simplicial set `K`: `f ⊗ K` is stable weak for every stable weak
`f` (no cofibrancy assumed). -/
def TensorInvariant (K : SSet.{u}) : Prop :=
  ∀ (E F : Spectrum.{u}) (f : E ⟶ F), IsStableWeakEquivalence f →
    IsStableWeakEquivalence (tensorMapLeft f K)

theorem tensorInvariant_of_iso {K K' : SSet.{u}} (e : K ≅ K') (h : TensorInvariant K) :
    TensorInvariant K' := by
  intro E F f hf
  have e1 : tensorMapLeft f K' = tensorMapRight E e.inv ≫ tensorMapLeft f K ≫ tensorMapRight F e.hom := by
    rw [tensor_bifunctor, ← Category.assoc]
    have : tensorMapRight E e.inv ≫ tensorMapRight E e.hom = 𝟙 _ := by
      change (tensorRight E).map e.inv ≫ (tensorRight E).map e.hom = 𝟙 _
      rw [← (tensorRight E).map_comp, e.inv_hom_id, (tensorRight E).map_id]
    rw [this, Category.id_comp]
  rw [e1]
  have : IsIso (tensorMapRight E e.inv) := (inferInstance : IsIso ((tensorRight E).map e.inv))
  have : IsIso (tensorMapRight F e.hom) := (inferInstance : IsIso ((tensorRight F).map e.hom))
  exact RelativeCategoryHammocks.stableWeakEquivalences.comp_mem _ _ (isStableWeak_of_isIso _)
    (RelativeCategoryHammocks.stableWeakEquivalences.comp_mem _ _ (h E F f hf) (isStableWeak_of_isIso _))

theorem tensorInvariant_pushout {K₀ K₁ K₂ K₃ : SSet.{u}} {t : K₀ ⟶ K₁} {l : K₀ ⟶ K₂}
    {r : K₁ ⟶ K₃} {b : K₂ ⟶ K₃} (hsq : IsPushout t l r b) [Mono t] (h₀ : TensorInvariant K₀)
    (h₁ : TensorInvariant K₁) (h₂ : TensorInvariant K₂) : TensorInvariant K₃ := by
  intro E F f hf
  have mono_of : ∀ (X : Spectrum.{u}) (n : ℕ), Mono (toSSet.map ((tensorMapRight X t).f n)) := by
    intro X n
    have : Mono (plus.map t) := (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).1 (PointedSimplicialSetModel.PointedModel.mono_plus_map t)
    exact (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).2 (PtSSet.mono_smashMap_id (X.E n) (plus.map t))
  have pres : ∀ X : Spectrum.{u}, IsPushout (tensorMapRight X t) (tensorMapRight X l)
      (tensorMapRight X r) (tensorMapRight X b) := fun X => by
    have := (SignedWordHammockDiagram.StrictSimplicial.tensorMapAdj₁ X).leftAdjoint_preservesColimits
    exact hsq.map (tensorRight X)
  have := mono_of E
  have := mono_of F
  exact stableGluing (pres E).flip (pres F).flip (tensorMapLeft f K₀) (tensorMapLeft f K₁)
    (tensorMapLeft f K₂) (tensorMapLeft f K₃) (tensor_bifunctor f t).symm
    (tensor_bifunctor f l).symm (tensor_bifunctor f b).symm (tensor_bifunctor f r).symm
    (h₀ E F f hf) (h₁ E F f hf) (h₂ E F f hf)


open SSet in
theorem tensorInvariant_bot (N : ℕ) : TensorInvariant ((⊥ : (Δ[N] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  fun _ _ f _ => tensor_empty_weak f _ (fun _ => ⟨fun x => x.2⟩)

open SSet in
theorem tensorInvariant_face {N : ℕ} (S : Finset (Fin (N + 1))) :
    TensorInvariant (stdSimplex.face.{u} S : SSet.{u}) := by
  by_cases hS : S = ∅
  · subst hS
    rw [stdSimplex.face_empty]
    exact tensorInvariant_bot N
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2
      (Finset.nonempty_iff_ne_empty.2 hS))
    exact tensorInvariant_of_iso (stdSimplex.isoOfRepresentableBy
      (stdSimplex.faceRepresentableBy S m (S.orderIsoOfFin hm)))
      (fun _ _ f hf => tensor_simplex_weak f hf m)

theorem sc_inf_sup {X : SSet.{u}} (A B C : X.Subcomplex) : A ⊓ (B ⊔ C) = A ⊓ B ⊔ A ⊓ C := by
  ext k x
  simp [and_or_left]

theorem sc_inf_finset_sup {X : SSet.{u}} {ι : Type*} [DecidableEq ι] (A : X.Subcomplex)
    (s : Finset ι) (f : ι → X.Subcomplex) : A ⊓ s.sup f = s.sup (fun i => A ⊓ f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, sc_inf_sup, ih]

open SSet in
/-- The finite face complex `⋃_{S ∈ 𝒮} face S ⊆ Δ[N]` of a finite family of faces. -/
def faceComplex {N : ℕ} (𝒮 : Finset (Finset (Fin (N + 1)))) : (Δ[N] : SSet.{u}).Subcomplex :=
  𝒮.sup stdSimplex.face

open SSet in
theorem tensorInvariant_faceComplex_aux (N : ℕ) : ∀ (k : ℕ) (𝒮 : Finset (Finset (Fin (N + 1)))),
    (∀ T ∈ 𝒮, T.card ≤ k) → TensorInvariant (faceComplex.{u} 𝒮 : SSet.{u}) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro 𝒮
  induction 𝒮 using Finset.induction_on with
  | empty =>
    intro _
    rw [faceComplex, Finset.sup_empty]
    exact tensorInvariant_bot N
  | insert S 𝒮 hS ih₂ =>
    intro hcard
    have hA : TensorInvariant (faceComplex.{u} 𝒮 : SSet.{u}) :=
      ih₂ (fun T hT => hcard T (Finset.mem_insert_of_mem hT))
    rw [faceComplex, Finset.sup_insert]
    by_cases hS0 : S = ∅
    · subst hS0
      rw [stdSimplex.face_empty, bot_sup_eq]
      exact hA
    · have sq : Subcomplex.BicartSq (stdSimplex.face S ⊓ faceComplex 𝒮) (stdSimplex.face S)
          (faceComplex 𝒮) (stdSimplex.face S ⊔ faceComplex 𝒮) := ⟨rfl, rfl⟩
      have hSk : S.card ≤ k := hcard S (Finset.mem_insert_self _ _)
      have hS1 : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS0)
      have hI : TensorInvariant ((stdSimplex.face S ⊓ faceComplex 𝒮 :
          (Δ[N] : SSet.{u}).Subcomplex) : SSet.{u}) := by
        have e : stdSimplex.face S ⊓ faceComplex.{u} 𝒮 = faceComplex (𝒮.image (S ⊓ ·)) := by
          rw [faceComplex, faceComplex, sc_inf_finset_sup, Finset.sup_image]
          exact Finset.sup_congr rfl fun T _ => stdSimplex.face_inter_face S T
        rw [e]
        refine ih (k - 1) (by omega) _ fun T' hT' => ?_
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hT'
        have hTk : T.card ≤ k := hcard T (Finset.mem_insert_of_mem hT)
        have hne : S ≠ T := fun h => hS (h ▸ hT)
        by_cases hsub : S ⊓ T = S
        · have hst : S ⊂ T := Finset.ssubset_iff_subset_ne.2
            ⟨by rw [← hsub]; exact Finset.inter_subset_right, hne⟩
          have := Finset.card_lt_card hst
          have : (S ⊓ T).card = S.card := by rw [hsub]
          omega
        · have hst : S ⊓ T ⊂ S := Finset.ssubset_iff_subset_ne.2
            ⟨Finset.inter_subset_left, hsub⟩
          have := Finset.card_lt_card hst
          omega
      exact tensorInvariant_pushout sq.isPushout hI (tensorInvariant_face S) hA


open SSet in
theorem tensorInvariant_faceComplex {N : ℕ} (𝒮 : Finset (Finset (Fin (N + 1)))) :
    TensorInvariant (faceComplex.{u} 𝒮 : SSet.{u}) :=
  tensorInvariant_faceComplex_aux N (N + 1) 𝒮 fun T _ => by
    simpa using T.card_le_univ

open SSet in
theorem boundary_eq_faceComplex (m : ℕ) :
    boundary.{u} m = faceComplex (Finset.univ.image fun i : Fin (m + 1) => ({i}ᶜ : Finset _)) := by
  rw [boundary_eq_iSup, faceComplex, Finset.sup_image, Finset.sup_univ_eq_iSup]
  rfl

open SSet in
/-- **Finite face tensor invariance.** If `f : E → F` is a stable weak equivalence of
strict sequential spectra (no cofibrancy assumed) and `K` is a finite simplicial complex of faces
of a standard simplex, `K = ⋃_{S ∈ 𝒮} face S ⊆ Δ[N]` with the actual common-face
identifications, then `f ⊗ K` is a stable weak equivalence; in particular for `K = Δ[m]` and
`K = ∂Δ[m]`, including the empty boundary at `m = 0`. (The excision theorem used is
`sequentialStableMonoPushoutExcision`, proved, so no hypothesis remains.) -/
theorem stableFiniteFaceTensorInvariance :
    (∀ {N : ℕ} (𝒮 : Finset (Finset (Fin (N + 1)))) {E F : Spectrum.{u}} (f : E ⟶ F),
      IsStableWeakEquivalence f →
        IsStableWeakEquivalence (tensorMapLeft f (faceComplex.{u} 𝒮 : SSet.{u}))) ∧
    (∀ (m : ℕ) {E F : Spectrum.{u}} (f : E ⟶ F), IsStableWeakEquivalence f →
      IsStableWeakEquivalence (tensorMapLeft f Δ[m])) ∧
    (∀ (m : ℕ) {E F : Spectrum.{u}} (f : E ⟶ F), IsStableWeakEquivalence f →
      IsStableWeakEquivalence (tensorMapLeft f (∂Δ[m] : SSet.{u}))) := by
  refine ⟨fun 𝒮 _ _ f hf => tensorInvariant_faceComplex 𝒮 _ _ f hf,
    fun m _ _ f hf => tensor_simplex_weak f hf m, fun m _ _ f hf => ?_⟩
  rw [boundary_eq_faceComplex]
  exact tensorInvariant_faceComplex _ _ _ f hf

end StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
