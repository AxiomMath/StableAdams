module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.SuspensionSubcomplex
public import StableAdams.Topology.Homotopy.Cofibration.Pushout
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.CubeSuspension
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization and reduced suspension preserve the actual pushout

* `concreteIsColimit`: for `A ⊆ B` and `f : A → C` the ordinary quotient pushout
  `NDR.Pushout f = B ⊔_A C` is a pushout in `TopCat`; hence for a pushout square
  `A → C → D`, `A ⊆ B → D` in `TopCat` the canonical map `B ⊔_A C → D` is a homeomorphism
  (`homeoOfIsPushout`).
* `isPushout_susp`: **the ordered reduced suspension preserves pushout squares** whose first leg
  is an embedding and whose two other corners have `I × B = k(I × B)` (e.g. Hausdorff CW
  complexes, `kGood_ptCW`). The inverse of `Σ B ⊔_{Σ A} Σ C → Σ D` is written
  directly on the product-and-collapse relations: `[t, d] ↦ [t, b]` resp. `[t, c]` for
  `d = β b` resp. `δ c`, continuous since `I × (B ⊔_A C)` is a quotient of `I × (B ⊕ C)`.
* `isPushout_real`: the realization of an actual pushout square of pointed simplicial sets is a
  pushout in `TopCat` (`PtSSet.toSSet` preserves pushouts, `SSet.toTop` is a left adjoint);
  `isPushout_iterSusp_real`: so is every iterated reduced suspension of it, for a monomorphic
  leg.
-/

open CategoryTheory Limits Set Topology
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

open StableAdams.ArithmeticFractureSquare.NDR StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram

/-! ### The concrete pushout -/

section Concrete

variable {B C : Type u} [TopologicalSpace B] [TopologicalSpace C] {A : Set B} (f : C(A, C))

/-- The inclusion `A → B` of a subspace. -/
def sval (A : Set B) : C(A, B) := ⟨Subtype.val, continuous_subtype_val⟩

@[simp] theorem sval_apply (a : A) : sval A a = a.1 := rfl

theorem concrete_w : TopCat.ofHom f ≫ TopCat.ofHom (Pushout.inX f) =
    TopCat.ofHom (sval A) ≫ TopCat.ofHom (Pushout.inB f) := by
  ext a; exact (Pushout.inB_eq_inX a).symm

/-- The concrete pushout cocone. -/
abbrev concreteCocone : PushoutCocone (TopCat.ofHom f) (TopCat.ofHom (sval A)) :=
  PushoutCocone.mk (W := TopCat.of (Pushout f)) (TopCat.ofHom (Pushout.inX f))
    (TopCat.ofHom (Pushout.inB f)) (concrete_w f)

theorem pt_condition {Z : TopCat.{u}} {l : TopCat.of C ⟶ Z} {r : TopCat.of B ⟶ Z}
    (h : TopCat.ofHom f ≫ l = TopCat.ofHom (sval A) ≫ r) (a : A) : r a.1 = l (f a) := by
  have := congrArg (fun φ => φ.hom a) h
  exact this.symm

/-- **The quotient pushout `B ⊔_A C` is a pushout in `TopCat`.** -/
def concreteIsColimit : IsColimit (concreteCocone f) :=
  PushoutCocone.IsColimit.mk _
    (fun s => TopCat.ofHom ⟨Pushout.desc (fun b => s.inr b) (fun c => s.inl c)
      (pt_condition f s.condition),
      Pushout.continuous_of s.inr.hom.continuous s.inl.hom.continuous⟩)
    (fun _ => rfl) (fun _ => rfl)
    (fun s m h1 h2 => by
      ext p
      induction p using Pushout.ind with
      | hB b => exact congrArg (fun φ => φ.hom b) h2
      | hX c => exact congrArg (fun φ => φ.hom c) h1)

theorem isPushout_concrete : IsPushout (TopCat.ofHom f) (TopCat.ofHom (sval A))
    (TopCat.ofHom (Pushout.inX f)) (TopCat.ofHom (Pushout.inB f)) :=
  IsPushout.of_isColimit (concreteIsColimit f)

variable {D : Type u} [TopologicalSpace D] {β : C(B, D)} {δ : C(C, D)}

/-- **A pushout square in `TopCat` with an inclusion leg is the quotient pushout**: the canonical
map `B ⊔_A C → D` is a homeomorphism. -/
def homeoOfIsPushout (h : IsPushout (TopCat.ofHom f) (TopCat.ofHom (sval A)) (TopCat.ofHom δ)
    (TopCat.ofHom β)) : Pushout f ≃ₜ D :=
  TopCat.homeoOfIso ((isPushout_concrete f).isoIsPushout _ _ h)

theorem homeoOfIsPushout_inB (h : IsPushout (TopCat.ofHom f) (TopCat.ofHom (sval A))
    (TopCat.ofHom δ) (TopCat.ofHom β)) (b : B) :
    homeoOfIsPushout f h (Pushout.inB f b) = β b :=
  congrArg (fun φ => φ.hom b) ((isPushout_concrete f).inr_isoIsPushout_hom _ _ h)

theorem homeoOfIsPushout_inX (h : IsPushout (TopCat.ofHom f) (TopCat.ofHom (sval A))
    (TopCat.ofHom δ) (TopCat.ofHom β)) (c : C) :
    homeoOfIsPushout f h (Pushout.inX f c) = δ c :=
  congrArg (fun φ => φ.hom c) ((isPushout_concrete f).inl_isoIsPushout_hom _ _ h)

theorem homeoOfIsPushout_symm_inB (h : IsPushout (TopCat.ofHom f) (TopCat.ofHom (sval A))
    (TopCat.ofHom δ) (TopCat.ofHom β)) (b : B) :
    (homeoOfIsPushout f h).symm (β b) = Pushout.inB f b := by
  rw [Homeomorph.symm_apply_eq, homeoOfIsPushout_inB]

theorem homeoOfIsPushout_symm_inX (h : IsPushout (TopCat.ofHom f) (TopCat.ofHom (sval A))
    (TopCat.ofHom δ) (TopCat.ofHom β)) (c : C) :
    (homeoOfIsPushout f h).symm (δ c) = Pushout.inX f c := by
  rw [Homeomorph.symm_apply_eq, homeoOfIsPushout_inX]

end Concrete

/-! ### Embedded first legs -/

section Embedded

variable {A B C D : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace D] {α : C(A, B)} (hα : IsEmbedding α) (γ : C(A, C))

/-- `A ≃ₜ α(A)`. -/
def eA : A ≃ₜ range α := hα.toHomeomorph

/-- The concrete gluing map `α(A) → C`, `α a ↦ γ a`. -/
def f₀ : C(range α, C) := γ.comp ⟨(eA hα).symm, (eA hα).symm.continuous⟩

theorem f₀_apply (a : A) : f₀ hα γ ⟨α a, a, rfl⟩ = γ a := by
  change γ ((eA hα).symm ⟨α a, a, rfl⟩) = γ a
  congr 1
  exact (eA hα).symm_apply_apply a

/-- An embedded first leg can be replaced by the inclusion of its image. -/
theorem isPushout_range {β : C(B, D)} {δ : C(C, D)}
    (h : IsPushout (TopCat.ofHom γ) (TopCat.ofHom α) (TopCat.ofHom δ) (TopCat.ofHom β)) :
    IsPushout (TopCat.ofHom (f₀ hα γ)) (TopCat.ofHom (sval (range α))) (TopCat.ofHom δ)
      (TopCat.ofHom β) :=
  h.of_iso (TopCat.isoOfHomeo (eA hα)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by ext a; exact (f₀_apply hα γ a).symm) (by ext a; rfl) rfl rfl

end Embedded

/-! ### Reduced suspension preserves pushouts -/

section Susp

variable {A B C D : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace D] {a₀ : A} {b₀ : B} {c₀ : C} {d₀ : D}
  {α : C(A, B)} (hα : α a₀ = b₀) {γ : C(A, C)} (hγ : γ a₀ = c₀)
  {β : C(B, D)} (hβ : β b₀ = d₀) {δ : C(C, D)} (hδ : δ c₀ = d₀)

/-- `I × X` carries the compactly generated topology. -/
def KGood (X : Type u) [TopologicalSpace X] : Prop :=
  Continuous fun p : I × X => (show KSpace (I × X) from p)

theorem continuous_sm_of_kGood {X : Type u} [TopologicalSpace X] (x₀ : X) (hX : KGood X) :
    Continuous fun p : X × I => sm x₀ p.2 p.1 :=
  (Susp.continuous_mk x₀).comp (hX.comp continuous_swap)

include hα hγ hβ hδ in
theorem susp_w (h : IsPushout (TopCat.ofHom γ) (TopCat.ofHom α) (TopCat.ofHom δ)
    (TopCat.ofHom β)) :
    TopCat.ofHom (Susp.map γ hγ) ≫ TopCat.ofHom (Susp.map δ hδ) =
      TopCat.ofHom (Susp.map α hα) ≫ TopCat.ofHom (Susp.map β hβ) := by
  ext z
  obtain ⟨p, rfl⟩ := Susp.mk_surjective a₀ z
  have := congrArg (fun φ => φ.hom (show I × A from p).2) h.w
  change Susp.mk d₀ (show KSpace (I × D) from ((show I × A from p).1,
      δ (γ (show I × A from p).2))) =
    Susp.mk d₀ (show KSpace (I × D) from ((show I × A from p).1, β (α (show I × A from p).2)))
  simp only at this
  change δ (γ _) = β (α _) at this
  rw [this]

variable (hemb : IsEmbedding α) (hkB : KGood B) (hkC : KGood C)
  (h : IsPushout (TopCat.ofHom γ) (TopCat.ofHom α) (TopCat.ofHom δ) (TopCat.ofHom β))

/-- The fibrewise descended map on `(B ⊔_{α A} C) × I`. -/
def WMap (s : PushoutCocone (TopCat.ofHom (Susp.map γ hγ)) (TopCat.ofHom (Susp.map α hα)))
    (q : Pushout (f₀ hemb γ) × I) : s.pt :=
  Pushout.desc (fun b => s.inr (sm b₀ q.2 b)) (fun c => s.inl (sm c₀ q.2 c)) (by
    rintro ⟨_, a, rfl⟩
    rw [f₀_apply]
    have := congrArg (fun φ => φ.hom (sm a₀ q.2 a)) s.condition
    exact this.symm) q.1

include hkB hkC in
theorem continuous_WMap
    (s : PushoutCocone (TopCat.ofHom (Susp.map γ hγ)) (TopCat.ofHom (Susp.map α hα))) :
    Continuous (WMap hα hγ hemb s) :=
  Pushout.continuous_prod_of (s.inr.hom.continuous.comp (continuous_sm_of_kGood b₀ hkB))
    (s.inl.hom.continuous.comp (continuous_sm_of_kGood c₀ hkC))

theorem WMap_inB (s : PushoutCocone (TopCat.ofHom (Susp.map γ hγ)) (TopCat.ofHom (Susp.map α hα)))
    (b : B) (t : I) : WMap hα hγ hemb s (Pushout.inB _ b, t) = s.inr (sm b₀ t b) := rfl

theorem WMap_inX (s : PushoutCocone (TopCat.ofHom (Susp.map γ hγ)) (TopCat.ofHom (Susp.map α hα)))
    (c : C) (t : I) : WMap hα hγ hemb s (Pushout.inX _ c, t) = s.inl (sm c₀ t c) := rfl

theorem WMap_end (s : PushoutCocone (TopCat.ofHom (Susp.map γ hγ)) (TopCat.ofHom (Susp.map α hα)))
    (p : Pushout (f₀ hemb γ)) {t : I} (ht : t = 0 ∨ t = 1) :
    WMap hα hγ hemb s (p, t) = s.inr (Susp.pt b₀) := by
  induction p using Pushout.ind with
  | hB b => rw [WMap_inB, sm_eq_pt_of_end b₀ ht]
  | hX c =>
    rw [WMap_inX, sm_eq_pt_of_end c₀ ht]
    have := congrArg (fun φ => φ.hom (Susp.pt a₀)) s.condition
    simp only at this
    change s.inl (Susp.map γ hγ (Susp.pt a₀)) = s.inr (Susp.map α hα (Susp.pt a₀)) at this
    rwa [Susp.map_pt, Susp.map_pt] at this

include h hβ in
/-- The descended map `Σ D → s.pt`. -/
def wMap (s : PushoutCocone (TopCat.ofHom (Susp.map γ hγ)) (TopCat.ofHom (Susp.map α hα))) :
    Susp d₀ → s.pt :=
  Quot.lift (fun q : KSpace (I × D) =>
      WMap hα hγ hemb s ((homeoOfIsPushout _ (isPushout_range hemb γ h)).symm
        (show I × D from q).2, (show I × D from q).1)) (by
    have key : ∀ q : KSpace (I × D), InColl d₀ (show I × D from q) →
        WMap hα hγ hemb s ((homeoOfIsPushout _ (isPushout_range hemb γ h)).symm
          (show I × D from q).2, (show I × D from q).1) = s.inr (Susp.pt b₀) := by
      rintro q (ht | hd)
      · exact WMap_end hα hγ hemb s _ ht
      · rw [hd, ← hβ, homeoOfIsPushout_symm_inB, WMap_inB, sm_base]
    rintro p q ⟨hp, hq⟩
    rw [key p hp, key q hq])

include hkB hkC in
theorem continuous_wMap
    (s : PushoutCocone (TopCat.ofHom (Susp.map γ hγ)) (TopCat.ofHom (Susp.map α hα))) :
    Continuous (wMap hα hγ hβ hemb h s) := by
  refine continuous_quot_lift _ ?_
  refine (continuous_WMap hα hγ hemb hkB hkC s).comp ?_
  refine Continuous.prodMk ?_ ?_
  · exact (homeoOfIsPushout _ (isPushout_range hemb γ h)).symm.continuous.comp
      (continuous_snd.comp (continuous_ofKSpace (I × D)))
  · exact continuous_fst.comp (continuous_ofKSpace (I × D))

theorem wMap_mk (s : PushoutCocone (TopCat.ofHom (Susp.map γ hγ)) (TopCat.ofHom (Susp.map α hα)))
    (t : I) (d : D) :
    wMap hα hγ hβ hemb h s (sm d₀ t d) =
      WMap hα hγ hemb s ((homeoOfIsPushout _ (isPushout_range hemb γ h)).symm d, t) := rfl

include hemb hkB hkC h in
/-- **The ordered reduced suspension preserves pushout squares** (first leg an embedding,
`I × B`, `I × C` compactly generated). -/
theorem isPushout_susp :
    IsPushout (TopCat.ofHom (Susp.map γ hγ)) (TopCat.ofHom (Susp.map α hα))
      (TopCat.ofHom (Susp.map δ hδ)) (TopCat.ofHom (Susp.map β hβ)) := by
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ (susp_w hα hγ hβ hδ h)) ?_
  refine PushoutCocone.IsColimit.mk _
    (fun s => TopCat.ofHom ⟨wMap hα hγ hβ hemb h s, continuous_wMap hα hγ hβ hemb hkB hkC h s⟩)
    ?_ ?_ ?_
  · intro s
    ext z
    obtain ⟨p, rfl⟩ := Susp.mk_surjective c₀ z
    change wMap hα hγ hβ hemb h s (sm d₀ (show I × C from p).1 (δ (show I × C from p).2)) = _
    rw [wMap_mk, homeoOfIsPushout_symm_inX, WMap_inX]
    rfl
  · intro s
    ext z
    obtain ⟨p, rfl⟩ := Susp.mk_surjective b₀ z
    change wMap hα hγ hβ hemb h s (sm d₀ (show I × B from p).1 (β (show I × B from p).2)) = _
    rw [wMap_mk, homeoOfIsPushout_symm_inB, WMap_inB]
    rfl
  · intro s m h1 h2
    ext z
    obtain ⟨p, rfl⟩ := Susp.mk_surjective d₀ z
    obtain ⟨t, d⟩ := (show I × D from p)
    change m (sm d₀ t d) = wMap hα hγ hβ hemb h s (sm d₀ t d)
    rw [wMap_mk]
    obtain ⟨q, rfl⟩ := (homeoOfIsPushout _ (isPushout_range hemb γ h)).surjective d
    rw [Homeomorph.symm_apply_apply]
    induction q using Pushout.ind with
    | hB b =>
      rw [homeoOfIsPushout_inB, WMap_inB]
      exact congrArg (fun φ => φ.hom (sm b₀ t b)) h2
    | hX c =>
      rw [homeoOfIsPushout_inX, WMap_inX]
      exact congrArg (fun φ => φ.hom (sm c₀ t c)) h1

end Susp

/-! ### Pointed CW complexes and realizations -/

section PtCW

/-- `I × X = k(I × X)` for a Hausdorff CW complex (the product-cell cylinder is compactly
generated). -/
theorem kGood_ptCW (P : ReducedSuspensionCWStructure.Susp.PtCW.{u}) : KGood P.X :=
  (cylHomeo (X := P.X)).continuous.comp
    ((continuous_swap).subtype_mk (fun p => ⟨mem_univ p.2, mem_univ p.1⟩))

/-- **Iterated reduced suspensions preserve pushout squares of pointed CW complexes** whose first
leg is a subcomplex inclusion. -/
theorem isPushout_iterSusp {PA PB PC PD : ReducedSuspensionCWStructure.Susp.PtCW.{u}} {α : PA.Hom PB} {γ : PA.Hom PC}
    {β : PB.Hom PD} {δ : PC.Hom PD} (hα : IsSubcomplexInclusion α)
    (h : IsPushout (TopCat.ofHom γ.f) (TopCat.ofHom α.f) (TopCat.ofHom δ.f) (TopCat.ofHom β.f))
    (k : ℕ) :
    IsPushout (TopCat.ofHom (γ.iterSusp k).f) (TopCat.ofHom (α.iterSusp k).f)
      (TopCat.ofHom (δ.iterSusp k).f) (TopCat.ofHom (β.iterSusp k).f) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact isPushout_susp (α.iterSusp k).map_pt (γ.iterSusp k).map_pt (β.iterSusp k).map_pt
      (δ.iterSusp k).map_pt
      (iterSusp_isSubcomplexInclusion hα k).closedEmbedding.isEmbedding
      (kGood_ptCW _) (kGood_ptCW _) ih

/-- **The realization of an actual pushout square of pointed simplicial sets is a pushout in
`TopCat`.** -/
theorem isPushout_real {A B C D : PtSSet.{u}} {g : A ⟶ C} {i : A ⟶ B} {i' : C ⟶ D}
    {g' : B ⟶ D} (h : IsPushout g i i' g') :
    IsPushout (TopCat.ofHom (ReducedSuspensionCWStructure.Susp.realHom g).f) (TopCat.ofHom (ReducedSuspensionCWStructure.Susp.realHom i).f)
      (TopCat.ofHom (ReducedSuspensionCWStructure.Susp.realHom i').f) (TopCat.ofHom (ReducedSuspensionCWStructure.Susp.realHom g').f) :=
  (h.map PtSSet.toSSet).map SSet.toTop

/-- **Every iterated reduced suspension of the realized pushout square is a pushout in `TopCat`**,
for a monomorphic leg `i`. -/
theorem isPushout_iterSusp_real {A B C D : PtSSet.{u}} {g : A ⟶ C} {i : A ⟶ B} {i' : C ⟶ D}
    {g' : B ⟶ D} (h : IsPushout g i i' g') [Mono (PtSSet.toSSet.map i)] (k : ℕ) :
    IsPushout (TopCat.ofHom ((ReducedSuspensionCWStructure.Susp.realHom g).iterSusp k).f) (TopCat.ofHom ((ReducedSuspensionCWStructure.Susp.realHom i).iterSusp k).f)
      (TopCat.ofHom ((ReducedSuspensionCWStructure.Susp.realHom i').iterSusp k).f) (TopCat.ofHom ((ReducedSuspensionCWStructure.Susp.realHom g').iterSusp k).f) :=
  isPushout_iterSusp (iterSusp_realMono i 0) (isPushout_real h) k

end PtCW

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision
