module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris

@[expose] public section

/-!
# Finite unions of subcomplexes: the Mayer–Vietoris comparison

For an abelian category `C` with coproducts and `R : C`, and a simplicial set `K`:

* `quasiIso_biprod_map`: a biproduct of quasi-isomorphisms of chain complexes is a quasi-isomorphism;
* **`quasiIso_chainComplexMap_of_isPushout`**: for a map of pushout squares of simplicial sets (top maps
  monomorphisms) which is a quasi-isomorphism on the three source corners, it is one on the fourth (the chain-level
  five lemma on the Mayer–Vietoris short exact sequences, Mathlib `HomologySequence.quasiIso_τ₃`);
* `SubQI A B h`: the inclusion of subcomplexes `A ≤ B` induces a quasi-isomorphism of chains;
  `subQI_sup`: the union step `A₁ ⊔ A₂ → B₁ ⊔ B₂`;
* **`subQI_biSup`**: if `A i ≤ B i` (`i ∈ P`, `P` finite) and every nonempty intersection
  `⋂_{i ∈ T} A i → ⋂_{i ∈ T} B i` is a quasi-isomorphism, then so is `⋃_{i ∈ P} A i → ⋃_{i ∈ P} B i`.

This is the induction which compares the collapse fibre `W = ⋃_t Sing F_t` with the small singular complex of the
open cover by the thickenings `{x_t ≠ 0}`.

The proof is built on the Tau Ceti simplicial Mayer–Vietoris sequence.
-/

open CategoryTheory Limits

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

universe w v u

section QI

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A biproduct of quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_biprod_map {ι : Type*} {c : ComplexShape ι} {K K' L L' : HomologicalComplex C c}
    (f : K ⟶ K') (g : L ⟶ L') [QuasiIso f] [QuasiIso g] : QuasiIso (biprod.map f g) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let F := HomologicalComplex.homologyFunctor C c i
  have hf : IsIso (F.map f) := (quasiIsoAt_iff_isIso_homologyMap f i).1 inferInstance
  have hg : IsIso (F.map g) := (quasiIsoAt_iff_isIso_homologyMap g i).1 inferInstance
  have e : F.map (biprod.map f g) =
      (F.mapBiprod K L).hom ≫ biprod.map (F.map f) (F.map g) ≫ (F.mapBiprod K' L').inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    rw [Functor.mapBiprod_hom, Functor.mapBiprod_hom]
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc,
        ← CategoryTheory.Functor.map_comp]
    · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        ← CategoryTheory.Functor.map_comp]
  have hb : IsIso (biprod.map (F.map f) (F.map g)) := (biprod.mapIso (asIso (F.map f)) (asIso (F.map g))).isIso_hom
  change IsIso (F.map (biprod.map f g))
  rw [e]
  infer_instance

end QI

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **The Mayer–Vietoris five lemma for pushout squares of simplicial sets.** -/
theorem quasiIso_chainComplexMap_of_isPushout
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    {Y₁ Y₂ Y₃ Y₄ : SSet.{w}} {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}
    (sq : IsPushout t l r b) [Mono t] (sq' : IsPushout t' l' r' b') [Mono t']
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (φ₃ : X₃ ⟶ Y₃) (φ₄ : X₄ ⟶ Y₄)
    (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l') (hr : r ≫ φ₄ = φ₂ ≫ r')
    (hb : b ≫ φ₄ = φ₃ ≫ b')
    (h₁ : QuasiIso (SSet.chainComplexMap φ₁ R)) (h₂ : QuasiIso (SSet.chainComplexMap φ₂ R))
    (h₃ : QuasiIso (SSet.chainComplexMap φ₃ R)) : QuasiIso (SSet.chainComplexMap φ₄ R) := by
  let ψ : (sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex ⟶
      (sq'.map ((SSet.chainComplexFunctor C).obj R)).shortComplex :=
    { τ₁ := SSet.chainComplexMap φ₁ R
      τ₂ := biprod.map (SSet.chainComplexMap φ₂ R) (SSet.chainComplexMap φ₃ R)
      τ₃ := SSet.chainComplexMap φ₄ R
      comm₁₂ := by
        change SSet.chainComplexMap φ₁ R ≫
            biprod.lift (SSet.chainComplexMap t' R) (-SSet.chainComplexMap l' R) =
          biprod.lift (SSet.chainComplexMap t R) (-SSet.chainComplexMap l R) ≫
            biprod.map (SSet.chainComplexMap φ₂ R) (SSet.chainComplexMap φ₃ R)
        apply biprod.hom_ext <;> simp [← CategoryTheory.Functor.map_comp, ht, hl]
      comm₂₃ := by
        change biprod.map (SSet.chainComplexMap φ₂ R) (SSet.chainComplexMap φ₃ R) ≫
            biprod.desc (SSet.chainComplexMap r' R) (SSet.chainComplexMap b' R) =
          biprod.desc (SSet.chainComplexMap r R) (SSet.chainComplexMap b R) ≫ SSet.chainComplexMap φ₄ R
        apply biprod.hom_ext' <;> simp [← CategoryTheory.Functor.map_comp, hr, hb] }
  have hψ₂ : QuasiIso ψ.τ₂ := quasiIso_biprod_map _ _
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ ψ
    (SSet.shortExact_mayerVietorisShortComplex R sq) (SSet.shortExact_mayerVietorisShortComplex R sq') h₁ hψ₂

variable {K : SSet.{w}}

/-- The inclusion of subcomplexes `A ≤ B` induces a quasi-isomorphism of chains. -/
def SubQI (A B : K.Subcomplex) (h : A ≤ B) : Prop :=
  QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) R)

theorem subQI_congr {A B A' B' : K.Subcomplex} (h : A ≤ B) (h' : A' ≤ B') (hA : A = A') (hB : B = B') :
    SubQI R A B h → SubQI R A' B' h' := by
  subst hA hB
  exact id

theorem subQI_refl (A : K.Subcomplex) : SubQI R A A le_rfl := by
  unfold SubQI
  rw [SSet.Subcomplex.homOfLE_refl]
  change QuasiIso (((SSet.chainComplexFunctor C).obj R).map (𝟙 _))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

/-- **The union step.** -/
theorem subQI_sup {A₁ A₂ B₁ B₂ : K.Subcomplex} (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂)
    (hi : SubQI R (A₁ ⊓ A₂) (B₁ ⊓ B₂) (inf_le_inf h₁ h₂)) (q₁ : SubQI R A₁ B₁ h₁) (q₂ : SubQI R A₂ B₂ h₂) :
    SubQI R (A₁ ⊔ A₂) (B₁ ⊔ B₂) (sup_le_sup h₁ h₂) := by
  have sqA : SSet.Subcomplex.BicartSq (A₁ ⊓ A₂) A₁ A₂ (A₁ ⊔ A₂) := ⟨rfl, rfl⟩
  have sqB : SSet.Subcomplex.BicartSq (B₁ ⊓ B₂) B₁ B₂ (B₁ ⊔ B₂) := ⟨rfl, rfl⟩
  exact quasiIso_chainComplexMap_of_isPushout R sqA.isPushout sqB.isPushout
    (SSet.Subcomplex.homOfLE (inf_le_inf h₁ h₂)) (SSet.Subcomplex.homOfLE h₁) (SSet.Subcomplex.homOfLE h₂)
    (SSet.Subcomplex.homOfLE (sup_le_sup h₁ h₂))
    (by simp only [SSet.Subcomplex.homOfLE_comp]) (by simp only [SSet.Subcomplex.homOfLE_comp])
    (by simp only [SSet.Subcomplex.homOfLE_comp]) (by simp only [SSet.Subcomplex.homOfLE_comp]) hi q₁ q₂

theorem inf_biSup_eq {ι : Type*} (a : K.Subcomplex) (f : ι → K.Subcomplex) (P : Finset ι) :
    a ⊓ ⨆ i ∈ P, f i = ⨆ i ∈ P, (a ⊓ f i) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => inf_le_inf_left a (le_iSup₂ (f := fun i (_ : i ∈ P) => f i) i hi))
  intro n x hx
  obtain ⟨h1, h2⟩ := hx
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop] at h2 ⊢
  obtain ⟨i, hi, h⟩ := h2
  exact ⟨i, hi, h1, h⟩

theorem biInf_inf_const {α ι : Type*} [CompleteLattice α] (a : α) (f : ι → α) {T : Finset ι}
    (hT : T.Nonempty) : ⨅ i ∈ T, (a ⊓ f i) = a ⊓ ⨅ i ∈ T, f i := by
  obtain ⟨i₀, h₀⟩ := hT
  refine le_antisymm (le_inf ((iInf₂_le i₀ h₀).trans inf_le_left)
    (le_iInf₂ fun i hi => (iInf₂_le i hi).trans inf_le_right)) ?_
  exact le_iInf₂ fun i hi => le_inf inf_le_left (inf_le_right.trans (iInf₂_le i hi))

/-- **Finite unions.** -/
theorem subQI_biSup {ι : Type*} [DecidableEq ι] (P : Finset ι) :
    ∀ (A B : ι → K.Subcomplex) (hAB : ∀ i, A i ≤ B i),
      (∀ T ⊆ P, T.Nonempty → SubQI R (⨅ i ∈ T, A i) (⨅ i ∈ T, B i) (iInf₂_mono fun i _ => hAB i)) →
      SubQI R (⨆ i ∈ P, A i) (⨆ i ∈ P, B i) (iSup₂_mono fun i _ => hAB i) := by
  induction P using Finset.induction_on with
  | empty =>
    intro A B hAB _
    refine subQI_congr R le_rfl _ ?_ ?_ (subQI_refl R ⊥) <;> simp
  | insert t P ht ih =>
    intro A B hAB hT
    have hUA : (⨆ i ∈ insert t P, A i) = A t ⊔ ⨆ i ∈ P, A i := Finset.iSup_insert t P A
    have hUB : (⨆ i ∈ insert t P, B i) = B t ⊔ ⨆ i ∈ P, B i := Finset.iSup_insert t P B
    have hP : SubQI R (⨆ i ∈ P, A i) (⨆ i ∈ P, B i) (iSup₂_mono fun i _ => hAB i) :=
      ih A B hAB fun T hTP hne => hT T (hTP.trans (Finset.subset_insert t P)) hne
    have ht' : SubQI R (A t) (B t) (hAB t) :=
      subQI_congr R _ _ (Finset.iInf_singleton t A) (Finset.iInf_singleton t B)
        (hT {t} (Finset.singleton_subset_iff.2 (Finset.mem_insert_self t P)) (Finset.singleton_nonempty t))
    have hi : SubQI R (A t ⊓ ⨆ i ∈ P, A i) (B t ⊓ ⨆ i ∈ P, B i)
        (inf_le_inf (hAB t) (iSup₂_mono fun i _ => hAB i)) := by
      refine subQI_congr R (iSup₂_mono fun i _ => inf_le_inf (hAB t) (hAB i)) _
        (inf_biSup_eq (A t) A P).symm (inf_biSup_eq (B t) B P).symm ?_
      refine ih (fun i => A t ⊓ A i) (fun i => B t ⊓ B i) (fun i => inf_le_inf (hAB t) (hAB i)) ?_
      intro T hTP hne
      refine subQI_congr R _ _ ?_ ?_ (hT (insert t T) (Finset.insert_subset_insert t hTP) (Finset.insert_nonempty t T))
      · rw [Finset.iInf_insert, biInf_inf_const _ _ hne]
      · rw [Finset.iInf_insert, biInf_inf_const _ _ hne]
    exact subQI_congr R _ _ hUA.symm hUB.symm (subQI_sup R (hAB t) _ hi ht' hP)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
