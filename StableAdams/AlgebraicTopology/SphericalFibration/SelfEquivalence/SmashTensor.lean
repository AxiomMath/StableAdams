module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.RealizedSmashPower
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.OneObjectCategory
public import StableAdams.Topology.Algebra.Monoid.UnitsTopology
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.WellPointedMonoidBar
import StableAdams.Topology.Category.CGWH.MappingSpace.ExponentialLaw
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The self-equivalence monoid and the continuous smash tensor of self-equivalences

For a based space `(A, a₀)`, `SEq a₀` is the compact-test self-equivalence space
`hAut_*(A) = k{f ∈ Map_*(A, A) | f is a based homotopy equivalence}` (`CompCat.SelfEq.HAut`) with the
monoid structure `g h = h ∘ g` (first `g`); multiplication and the evaluation action are continuous
out of the k-products (compact-test exponential law).

For based spaces `A, B` and their compactly generated smash `A ∧ B = k(A × B)/(A ∨ B)`
(`StableAdams.GammaSpaceHomotopyTheory.TopSmash`):

* `smMap f g` is the smash `f ∧ g` of based continuous maps, `smHomotopy` the smash of based
  homotopies; hence `f ∧ g` is a based homotopy equivalence when `f, g` are
  (`isBasedHEq_smC`, *tensoring the chosen inverses and homotopies; these choices establish
  membership only and do not define the map*);
* for a based homeomorphism `e : V ≃ₜ A ∧ B`, `smashT e f g ∈ hAut_*(V)` is `e⁻¹ ∘ (f ∧ g) ∘ e`, and
  **`(f, g) ↦ smashT e f g` is continuous out of the k-product** (`continuous_smashT`): the map on
  `[A ∧ B] ×ₖ W` is continuous by quotient descent, since `q ×ₖ 1_W` is a quotient map for the
  quotient `q : k(A × B) → A ∧ B` (`isQuotientMap_kProdMap_id`), and the exponential law
  gives continuity into `hAut_*(V)`.
* `conjH e` conjugates self-equivalences by a based homeomorphism, continuously; `homeoUnit e` is
  the self-equivalence of a based self-homeomorphism, a unit.
-/

open CategoryTheory Topology ContinuousMap unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ContData

universe u

open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification.RigidMap
open StableAdams.SectionedFibrationClassification.CompCat.SelfEq (HAut und)
open StableAdams.SectionedFibrationClassification.PtTransport (IsBasedHEq isBasedHEq_comp isBasedHEq_conj conjMap)
open StableAdams.GammaSpaceHomotopyTheory (TopSmash)

/-! ### The self-equivalence monoid -/

section SEqMonoid

variable {A : Type u} [TopologicalSpace A]

/-- **`hAut_*(A)`** with its monoid structure `g h = h ∘ g`. -/
def SEq (a₀ : A) : Type u := HAut a₀

variable {a₀ : A}

instance : TopologicalSpace (SEq a₀) := inferInstanceAs (TopologicalSpace (HAut a₀))

instance : Monoid (SEq a₀) where
  mul f g := (compH (show HAut a₀ from f) (show HAut a₀ from g) : HAut a₀)
  one := (oneH : HAut a₀)
  mul_assoc f g h := compH_assoc f g h
  one_mul f := oneH_compH f
  mul_one f := compH_oneH f

/-- The underlying self-map. -/
def sv (f : SEq a₀) : A → A := hv (show HAut a₀ from f)

lemma continuous_sv (f : SEq a₀) : Continuous (sv f) := hv_cont _

lemma sv_base (f : SEq a₀) : sv f a₀ = a₀ := hv_base _

lemma sv_heq (f : SEq a₀) : IsBasedHEq a₀ ⟨sv f, continuous_sv f⟩ := hv_heq _

@[simp] lemma sv_mul (f g : SEq a₀) (x : A) : sv (f * g) x = sv g (sv f x) := rfl

@[simp] lemma sv_one (x : A) : sv (1 : SEq a₀) x = x := rfl

lemma seq_ext {f g : SEq a₀} (h : ∀ x, sv f x = sv g x) : f = g := hAut_ext h

instance : IsGeneratedBy tests.{u} (SEq a₀) := inferInstanceAs (IsGeneratedBy tests.{u} (HAut a₀))

instance : UCompactlyGeneratedSpace.{u} (SEq a₀) := inferInstance

instance isGeneratedBy_ksp (P : Type u) [TopologicalSpace P] : IsGeneratedBy tests.{u} (StableAdams.SectionedFibrationClassification.KSpace P) :=
  isGeneratedBy_of_uCompactlyGeneratedSpace _

/-- **Multiplication is continuous out of the k-product.** -/
theorem kcont_mul_seq : StableAdams.SectionedFibrationClassification.KContinuous₂ (fun f g : SEq a₀ => f * g) :=
  (continuous_compH_kProd (x₀ := a₀)).comp (StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo (SEq a₀ × SEq a₀)).continuous

/-- **The action `A ×ₖ hAut_*(A) → A` is continuous.** -/
theorem continuous_act_seq :
    Continuous fun p : StableAdams.SectionedFibrationClassification.KSpace (A × SEq a₀) =>
      sv (show A × SEq a₀ from p).2 (show A × SEq a₀ from p).1 :=
  (continuous_ap (W := kProd.{u} A (SEq a₀)) continuous_kProd_fst
    ((continuous_hk (x₀ := a₀)).comp continuous_kProd_snd)).comp
    (StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo (A × SEq a₀)).continuous

/-- A self-equivalence from a continuous based map with a based homotopy inverse. -/
def mkS (f : C(A, A)) (hf : f a₀ = a₀) (he : IsBasedHEq a₀ f) : SEq a₀ :=
  (mkH (ofCont.{u} f) hf f.continuous he : HAut a₀)

@[simp] lemma sv_mkS (f : C(A, A)) (hf : f a₀ = a₀) (he : IsBasedHEq a₀ f) (x : A) :
    sv (mkS f hf he) x = f x := rfl

end SEqMonoid

/-! ### Conjugation by based homeomorphisms -/

section Conj

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A} {b₀ : B}

/-- **Conjugation** `g ↦ e ∘ g ∘ e⁻¹`. -/
def conjH (e : A ≃ₜ B) (he : e a₀ = b₀) (g : SEq a₀) : SEq b₀ :=
  (mkH (compK (ofCont.{u} (e.symm : C(B, A))) (compK (hk (show HAut a₀ from g)) (ofCont.{u} (e : C(A, B)))))
    (by change e (sv g (e.symm b₀)) = b₀; rw [← he, Homeomorph.symm_apply_apply, sv_base])
    (e.continuous.comp ((continuous_sv g).comp e.symm.continuous))
    (isBasedHEq_conj e he (sv_heq g)) : HAut b₀)

@[simp] lemma sv_conjH (e : A ≃ₜ B) (he : e a₀ = b₀) (g : SEq a₀) (y : B) :
    sv (conjH e he g) y = e (sv g (e.symm y)) := rfl

theorem continuous_conjH (e : A ≃ₜ B) (he : e a₀ = b₀) : Continuous (conjH e he) :=
  continuous_mkH _ (continuous_comp₂ continuous_const (continuous_comp₂ (continuous_hk (x₀ := a₀))
    continuous_const)) _ _ _

end Conj

/-! ### Units from based self-homeomorphisms -/

section HomeoUnit

variable {A : Type u} [TopologicalSpace A] {a₀ : A}

lemma isBasedHEq_homeo (e : A ≃ₜ A) (he : e a₀ = a₀) : IsBasedHEq a₀ (e : C(A, A)) := by
  have he' : e.symm a₀ = a₀ := by rw [← he, Homeomorph.symm_apply_apply, he]
  refine ⟨(e.symm : C(A, A)), he', ?_, ?_⟩
  · have : (e.symm : C(A, A)).comp (e : C(A, A)) = ContinuousMap.id A := by ext x; simp
    rw [this]; exact ContinuousMap.HomotopicRel.refl _
  · have : (e : C(A, A)).comp (e.symm : C(A, A)) = ContinuousMap.id A := by ext x; simp
    rw [this]; exact ContinuousMap.HomotopicRel.refl _

/-- The self-equivalence of a based homeomorphism. -/
def homeoS (e : A ≃ₜ A) (he : e a₀ = a₀) : SEq a₀ := mkS (e : C(A, A)) he (isBasedHEq_homeo e he)

/-- **A based self-homeomorphism is a unit of `hAut_*(A)`.** -/
def homeoUnit (e : A ≃ₜ A) (he : e a₀ = a₀) : (SEq a₀)ˣ where
  val := homeoS e he
  inv := homeoS e.symm (by rw [← he, Homeomorph.symm_apply_apply, he])
  val_inv := seq_ext fun x => e.symm_apply_apply x
  inv_val := seq_ext fun x => e.apply_symm_apply x

@[simp] lemma sv_homeoUnit (e : A ≃ₜ A) (he : e a₀ = a₀) (x : A) :
    sv ((homeoUnit e he : (SEq a₀)ˣ) : SEq a₀) x = e x := rfl

end HomeoUnit

/-! ### The smash of based maps and homotopies -/

section Smash

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A} {b₀ : B}

/-- The basepoint of `A ∧ B`. -/
def smBase (a₀ : A) (b₀ : B) : TopSmash a₀ b₀ := StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair a₀ b₀)

/-- **`f ∧ g`.** -/
def smMap (f : A → A) (g : B → B) (hf : f a₀ = a₀) (hg : g b₀ = b₀) : TopSmash a₀ b₀ → TopSmash a₀ b₀ :=
  Quot.lift (fun p => StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (f (show A × B from p).1) (g (show A × B from p).2)))
    (by
      rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hp, hq⟩
      apply Quot.sound
      refine ⟨?_, ?_⟩
      · rcases hp with h | h
        · left; change f x = a₀; change x = a₀ at h; rw [h, hf]
        · right; change g y = b₀; change y = b₀ at h; rw [h, hg]
      · rcases hq with h | h
        · left; change f x' = a₀; change x' = a₀ at h; rw [h, hf]
        · right; change g y' = b₀; change y' = b₀ at h; rw [h, hg])

@[simp] lemma smMap_mk (f : A → A) (g : B → B) (hf : f a₀ = a₀) (hg : g b₀ = b₀) (x : A) (y : B) :
    smMap f g hf hg (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair x y)) = StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (f x) (g y)) := rfl

lemma smMap_base (f : A → A) (g : B → B) (hf : f a₀ = a₀) (hg : g b₀ = b₀) :
    smMap f g hf hg (smBase a₀ b₀) = smBase a₀ b₀ := by
  change StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (f a₀) (g b₀)) = _
  rw [hf, hg]; rfl

lemma topSmash_ind {P : TopSmash a₀ b₀ → Prop} (h : ∀ x y, P (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair x y))) :
    ∀ w, P w := by
  intro w
  obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep w
  exact h x y

lemma continuous_kspace_map {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q] (φ : C(P, Q)) :
    Continuous fun p : StableAdams.GammaSpaceHomotopyTheory.KSpace P => (show StableAdams.GammaSpaceHomotopyTheory.KSpace Q from φ (show P from p)) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous φ

lemma continuous_smMap {f : A → A} {g : B → B} (hfc : Continuous f) (hgc : Continuous g)
    (hf : f a₀ = a₀) (hg : g b₀ = b₀) : Continuous (smMap f g hf hg) :=
  continuous_quot_lift _ (StableAdams.GammaSpaceHomotopyTheory.TopSmash.continuous_mk.comp
    (continuous_kspace_map ⟨Prod.map f g, hfc.prodMap hgc⟩))

/-- `f ∧ g` as a continuous map. -/
def smC (f : C(A, A)) (g : C(B, B)) (hf : f a₀ = a₀) (hg : g b₀ = b₀) : C(TopSmash a₀ b₀, TopSmash a₀ b₀) :=
  ⟨smMap f g hf hg, continuous_smMap f.continuous g.continuous hf hg⟩

lemma smC_comp (f f' : C(A, A)) (g g' : C(B, B)) (hf : f a₀ = a₀) (hg : g b₀ = b₀) (hf' : f' a₀ = a₀)
    (hg' : g' b₀ = b₀) :
    (smC f' g' hf' hg').comp (smC f g hf hg) =
      smC (f'.comp f) (g'.comp g) (by simp [hf, hf']) (by simp [hg, hg']) := by
  ext w
  exact topSmash_ind (P := fun w => (smC f' g' hf' hg').comp (smC f g hf hg) w =
    smC (f'.comp f) (g'.comp g) _ _ w) (fun _ _ => rfl) w

lemma smC_id : smC (ContinuousMap.id A) (ContinuousMap.id B) (a₀ := a₀) (b₀ := b₀) rfl rfl =
    ContinuousMap.id _ := by
  ext w
  exact topSmash_ind (P := fun w => smC (ContinuousMap.id A) (ContinuousMap.id B) (a₀ := a₀) (b₀ := b₀)
    rfl rfl w = w) (fun _ _ => rfl) w

instance ucg_gksp (P : Type u) [TopologicalSpace P] : UCompactlyGeneratedSpace.{u} (StableAdams.GammaSpaceHomotopyTheory.KSpace P) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated P

/-- Maps out of `I × k(P)` are continuous into `k(P)` when continuous into `P`. -/
lemma continuous_I_gksp {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    {F : I × StableAdams.GammaSpaceHomotopyTheory.KSpace P → Q} (hF : Continuous F) :
    Continuous fun p => (show StableAdams.GammaSpaceHomotopyTheory.KSpace Q from F p) := by
  haveI : IsGeneratedBy tests.{u} (StableAdams.GammaSpaceHomotopyTheory.KSpace P) := isGeneratedBy_of_uCompactlyGeneratedSpace _
  haveI := isGeneratedBy_prod (X := StableAdams.GammaSpaceHomotopyTheory.KSpace P) (ULift.{u} I)
  let e : I × StableAdams.GammaSpaceHomotopyTheory.KSpace P ≃ₜ StableAdams.GammaSpaceHomotopyTheory.KSpace P × ULift.{u} I :=
    (Homeomorph.prodComm I (StableAdams.GammaSpaceHomotopyTheory.KSpace P)).trans ((Homeomorph.refl _).prodCongr Homeomorph.ulift.symm)
  have h : Continuous fun q : StableAdams.GammaSpaceHomotopyTheory.KSpace P × ULift.{u} I => (show StableAdams.GammaSpaceHomotopyTheory.KSpace Q from F (e.symm q)) :=
    StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace (Y := Q) (fun q => F (e.symm q)) (hF.comp e.symm.continuous)
  have : (fun p => (show StableAdams.GammaSpaceHomotopyTheory.KSpace Q from F p)) =
      (fun q : StableAdams.GammaSpaceHomotopyTheory.KSpace P × ULift.{u} I => (show StableAdams.GammaSpaceHomotopyTheory.KSpace Q from F (e.symm q))) ∘ e := by
    funext p; exact congrArg F (e.symm_apply_apply p).symm
  rw [this]
  exact h.comp e.continuous

/-- **The smash of based homotopies.** -/
def smHomotopy {φ ψ : C(A, A)} {φ' ψ' : C(B, B)} (H : HomotopyRel φ ψ {a₀}) (K : HomotopyRel φ' ψ' {b₀})
    (hφ : φ a₀ = a₀) (hφ' : φ' b₀ = b₀) (hψ : ψ a₀ = a₀) (hψ' : ψ' b₀ = b₀) :
    HomotopyRel (smC φ φ' hφ hφ') (smC ψ ψ' hψ hψ') {smBase a₀ b₀} where
  toFun p := Quot.lift (fun q => StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (H (p.1, (show A × B from q).1))
      (K (p.1, (show A × B from q).2)))) (by
      rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hp, hq⟩
      have hA : ∀ {z : A}, z = a₀ → H (p.1, z) = a₀ := fun h => by
        rw [h, H.eq_fst p.1 (Set.mem_singleton a₀), hφ]
      have hB : ∀ {z : B}, z = b₀ → K (p.1, z) = b₀ := fun h => by
        rw [h, K.eq_fst p.1 (Set.mem_singleton b₀), hφ']
      apply Quot.sound
      refine ⟨?_, ?_⟩
      · rcases hp with h | h
        · exact Or.inl (hA h)
        · exact Or.inr (hB h)
      · rcases hq with h | h
        · exact Or.inl (hA h)
        · exact Or.inr (hB h)) p.2
  continuous_toFun := by
    refine (isQuotientMap_quot_mk (r := StableAdams.GammaSpaceHomotopyTheory.topWedgeRel a₀ b₀)).continuous_lift_prod_right ?_
    exact StableAdams.GammaSpaceHomotopyTheory.TopSmash.continuous_mk.comp (continuous_I_gksp (P := A × B) (Q := A × B)
      (F := fun p => (H (p.1, (show A × B from p.2).1), K (p.1, (show A × B from p.2).2)))
      ((H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp
        ((StableAdams.GammaSpaceHomotopyTheory.continuous_ofKSpace (A × B)).comp continuous_snd)))).prodMk
       (K.continuous.comp (continuous_fst.prodMk (continuous_snd.comp
        ((StableAdams.GammaSpaceHomotopyTheory.continuous_ofKSpace (A × B)).comp continuous_snd))))))
  map_zero_left w := topSmash_ind (P := fun w => _ = smC φ φ' hφ hφ' w)
    (fun x y => by
      change StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (H (0, x)) (K (0, y))) = StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (φ x) (φ' y))
      rw [H.apply_zero, K.apply_zero]) w
  map_one_left w := topSmash_ind (P := fun w => _ = smC ψ ψ' hψ hψ' w)
    (fun x y => by
      change StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (H (1, x)) (K (1, y))) = StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (ψ x) (ψ' y))
      rw [H.apply_one, K.apply_one]) w
  prop' t w hw := by
    rw [Set.mem_singleton_iff.1 hw]
    change StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (H (t, a₀)) (K (t, b₀))) = StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (φ a₀) (φ' b₀))
    rw [H.eq_fst t (Set.mem_singleton a₀), K.eq_fst t (Set.mem_singleton b₀)]

/-- **The smash of based homotopy equivalences is a based homotopy equivalence** (by tensoring
chosen inverses and homotopies; membership only). -/
theorem isBasedHEq_smC {f : C(A, A)} {g : C(B, B)} (hf : f a₀ = a₀) (hg : g b₀ = b₀)
    (hef : IsBasedHEq a₀ f) (heg : IsBasedHEq b₀ g) : IsBasedHEq (smBase a₀ b₀) (smC f g hf hg) := by
  obtain ⟨f', hf', ⟨F₁⟩, ⟨F₂⟩⟩ := hef
  obtain ⟨g', hg', ⟨G₁⟩, ⟨G₂⟩⟩ := heg
  refine ⟨smC f' g' hf' hg', smMap_base f' g' hf' hg', ?_, ?_⟩
  · rw [smC_comp f f' g g' hf hg hf' hg', ← smC_id]
    exact ⟨smHomotopy F₁ G₁ (by simp [hf, hf']) (by simp [hg, hg']) rfl rfl⟩
  · rw [smC_comp f' f g' g hf' hg' hf hg, ← smC_id]
    exact ⟨smHomotopy F₂ G₂ (by simp [hf, hf']) (by simp [hg, hg']) rfl rfl⟩

end Smash

/-! ### The smash tensor of self-equivalences -/

section SmashTensor

variable {A B V : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace V]
  {a₀ : A} {b₀ : B} {v₀ : V}

/-- The map `e⁻¹ ∘ (f ∧ g) ∘ e`. -/
def smashTmap (e : V ≃ₜ TopSmash a₀ b₀) (f : SEq a₀) (g : SEq b₀) : C(V, V) :=
  conjMap e.symm (smC ⟨sv f, continuous_sv f⟩ ⟨sv g, continuous_sv g⟩ (sv_base f) (sv_base g))

lemma smashTmap_base (e : V ≃ₜ TopSmash a₀ b₀) (he : e v₀ = smBase a₀ b₀) (f : SEq a₀) (g : SEq b₀) :
    smashTmap e f g v₀ = v₀ := by
  change e.symm (smMap (sv f) (sv g) (sv_base f) (sv_base g) (e.symm.symm v₀)) = v₀
  rw [Homeomorph.symm_symm, he, smMap_base, ← he, Homeomorph.symm_apply_apply]

lemma smashTmap_heq (e : V ≃ₜ TopSmash a₀ b₀) (he : e v₀ = smBase a₀ b₀) (f : SEq a₀) (g : SEq b₀) :
    IsBasedHEq v₀ (smashTmap e f g) :=
  isBasedHEq_conj e.symm (by rw [← he, Homeomorph.symm_apply_apply])
    (isBasedHEq_smC (sv_base f) (sv_base g) (sv_heq f) (sv_heq g))

/-- **The smash tensor** `e⁻¹ ∘ (f ∧ g) ∘ e ∈ hAut_*(V)` for a based homeomorphism
`e : V ≃ₜ A ∧ B`. -/
def smashT (e : V ≃ₜ TopSmash a₀ b₀) (he : e v₀ = smBase a₀ b₀) (f : SEq a₀) (g : SEq b₀) : SEq v₀ :=
  mkS (smashTmap e f g) (smashTmap_base e he f g) (smashTmap_heq e he f g)

@[simp] lemma sv_smashT (e : V ≃ₜ TopSmash a₀ b₀) (he : e v₀ = smBase a₀ b₀) (f : SEq a₀) (g : SEq b₀)
    (z : V) : sv (smashT e he f g) z = e.symm (smMap (sv f) (sv g) (sv_base f) (sv_base g) (e z)) := by
  change e.symm (smMap (sv f) (sv g) (sv_base f) (sv_base g) (e.symm.symm z)) = _
  rfl

instance ucg_topSmash : UCompactlyGeneratedSpace.{u} (TopSmash a₀ b₀) :=
  uCompactlyGeneratedSpace_of_coinduced (X := StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B)) continuous_quot_mk rfl

/-- **The smash tensor is continuous out of the k-product of the monoids.** -/
theorem continuous_smashT (e : V ≃ₜ TopSmash a₀ b₀) (he : e v₀ = smBase a₀ b₀) :
    Continuous fun p : StableAdams.SectionedFibrationClassification.KSpace (SEq a₀ × SEq b₀) =>
      smashT e he (show SEq a₀ × SEq b₀ from p).1 (show SEq a₀ × SEq b₀ from p).2 := by
  let W := StableAdams.SectionedFibrationClassification.KSpace (SEq a₀ × SEq b₀)
  haveI : IsGeneratedBy tests.{u} (StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B)) := isGeneratedBy_of_uCompactlyGeneratedSpace _
  haveI : IsGeneratedBy tests.{u} (TopSmash a₀ b₀) := isGeneratedBy_of_uCompactlyGeneratedSpace _
  let fW : W → SEq a₀ := fun p => (show SEq a₀ × SEq b₀ from p).1
  let gW : W → SEq b₀ := fun p => (show SEq a₀ × SEq b₀ from p).2
  have hfW : Continuous fW := continuous_fst.comp StableAdams.SectionedFibrationClassification.continuous_kspace_val
  have hgW : Continuous gW := continuous_snd.comp StableAdams.SectionedFibrationClassification.continuous_kspace_val
  -- the map on `[A ∧ B] ×ₖ W`
  let Ψ : kProd.{u} (TopSmash a₀ b₀) W → TopSmash a₀ b₀ := fun p =>
    smMap (sv (fW (WithGeneratedByTopology.equiv p).2)) (sv (gW (WithGeneratedByTopology.equiv p).2))
      (sv_base _) (sv_base _) (WithGeneratedByTopology.equiv p).1
  let q : C(StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B), TopSmash a₀ b₀) := ⟨StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk, StableAdams.GammaSpaceHomotopyTheory.TopSmash.continuous_mk⟩
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  have hQ := isQuotientMap_kProdMap_id (T := W) hq
  have hΨ : Continuous Ψ := by
    rw [hQ.continuous_iff]
    refine continuous_of_kProd fun K x y hx hy => ?_
    haveI : IsGeneratedBy tests.{u} K := isGeneratedBy_of_locallyCompact _
    have hx' : Continuous fun k => (show A × B from x k) := (StableAdams.GammaSpaceHomotopyTheory.continuous_ofKSpace (A × B)).comp hx
    have h1 : Continuous fun k => sv (fW (y k)) (show A × B from x k).1 :=
      continuous_ap (W := K) (continuous_fst.comp hx') ((continuous_hk (x₀ := a₀)).comp (hfW.comp hy))
    have h2 : Continuous fun k => sv (gW (y k)) (show A × B from x k).2 :=
      continuous_ap (W := K) (continuous_snd.comp hx') ((continuous_hk (x₀ := b₀)).comp (hgW.comp hy))
    exact StableAdams.GammaSpaceHomotopyTheory.TopSmash.continuous_mk.comp
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_test_lift K (A × B) _ (h1.prodMk h2))
  -- the self-equivalences as a family of maps of `V`
  refine continuous_mkH (W := W) (fun p => ofCont.{u} (smashTmap e (fW p) (gW p))) ?_
    (fun p => smashTmap_base e he _ _) (fun p => (smashTmap e (fW p) (gW p)).continuous)
    (fun p => smashTmap_heq e he _ _)
  refine continuous_toKHom _ ?_
  have : (fun p : kProd.{u} V W => e.symm (Ψ (WithGeneratedByTopology.equiv.symm
      (e (WithGeneratedByTopology.equiv p).1, (WithGeneratedByTopology.equiv p).2)))) =
      fun p => ap (ofCont.{u} (smashTmap e (fW (WithGeneratedByTopology.equiv p).2) (gW (WithGeneratedByTopology.equiv p).2)))
        (WithGeneratedByTopology.equiv p).1 := by
    funext p; rfl
  rw [← this]
  exact e.symm.continuous.comp (hΨ.comp (kProdMap.{u} ⟨e, e.continuous⟩ (ContinuousMap.id W)).continuous)

end SmashTensor

end StableAdams.ConnectiveComplexKTheory.ContData
