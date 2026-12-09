module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The level formula for free symmetric spectra

For `m = k + n`, the level `(F_n K)_m` of the free symmetric spectrum is the balanced smash
`(Σ_m)₊ ∧_{Σ_k} (C^{∧k} ∧ K)`, presented explicitly as the coequalizer
`∐_{(τ,σ) ∈ Σ_k × Σ_m} C^{∧k} ∧ K ⇉ ∐_{σ ∈ Σ_m} C^{∧k} ∧ K`
of `ι_{(τ ⊗ 1) ≫ σ}` and `(τ_* ∧ 1) ≫ ι_σ`.  Only the first `k` slots are balanced; the last
`n` labels carry no imposed symmetry on `K`.  Here `Σ_m` is the automorphism set of
`FiniteBijection.mk m` (the bijections of `Fin m`), `C^{∧k}` is the sphere level
`(circle)^∧(Fin k)`, and `τ_*` its coordinate permutation.  The coequalizer is
`freeCoforkIsColimit`.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor MonoidalCategory.ExternalProduct

/-- The sphere level `C^{∧k}`. -/
noncomputable abbrev Sph (k : ℕ) : PointedSSet.{0} :=
  SymmetricSequence.sphere.functor.obj (FiniteBijection.mk k)

/-- Maps out of `X ⊗ ∐ Z` are determined by their restrictions to the summands. -/
lemma tensor_sigma_hom_ext {ι : Type} (X : PointedSSet.{0}) (Z : ι → PointedSSet.{0})
    {Y : PointedSSet.{0}} {f₁ f₂ : X ⊗ ∐ Z ⟶ Y}
    (h : ∀ i, X ◁ Sigma.ι Z i ≫ f₁ = X ◁ Sigma.ι Z i ≫ f₂) : f₁ = f₂ := by
  apply MonoidalClosed.curry_injective
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left, h i]

variable (k n : ℕ) (K : PointedSSet.{0})

local notation "𝔪" => FiniteBijection.mk

/-- The left arrow of the balancing coequalizer: `(τ, σ) ↦ ι_{(τ ⊗ 1) ≫ σ}`. -/
noncomputable def balLeft :
    (∐ fun _ : (𝔪 k ⟶ 𝔪 k) × (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K) ⟶
      ∐ fun _ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K :=
  Sigma.desc fun p => Sigma.ι (fun _ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K)
    ((p.1 ▷ 𝔪 n) ≫ p.2)

/-- The right arrow of the balancing coequalizer: `(τ, σ) ↦ (τ_* ∧ 1) ≫ ι_σ`. -/
noncomputable def balRight :
    (∐ fun _ : (𝔪 k ⟶ 𝔪 k) × (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K) ⟶
      ∐ fun _ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K :=
  Sigma.desc fun p => (SymmetricSequence.sphere.functor.map p.1 ▷ K) ≫
    Sigma.ι (fun _ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K) p.2

/-- The underlying symmetric sequence of the free spectrum. -/
noncomputable abbrev freeSeqG : SymmetricSequence.{0} := (seqFree n).obj K

/-- The action of `seqFree n K` on a bijection, on the coproduct presentation. -/
noncomputable def seqMap {b b' : FiniteBijection} (v : b ⟶ b') :
    (∐ fun _ : 𝔪 n ⟶ b => K) ⟶ ∐ fun _ : 𝔪 n ⟶ b' => K :=
  Sigma.desc fun g => Sigma.ι (fun _ : 𝔪 n ⟶ b' => K) (g ≫ v)

lemma seqMap_eq {b b' : FiniteBijection} (v : b ⟶ b') :
    ((seqFree n).obj K).functor.map v = seqMap n K v := rfl

@[reassoc (attr := simp)]
lemma ι_seqMap {b b' : FiniteBijection} (g : 𝔪 n ⟶ b) (v : b ⟶ b') :
    Sigma.ι (fun _ : 𝔪 n ⟶ b => K) g ≫ seqMap n K v =
      Sigma.ι (fun _ : 𝔪 n ⟶ b' => K) (g ≫ v) := by
  simp [seqMap]

/-- The generator legs `C^{∧k} ∧ K → (F_n K)_{k+n}` indexed by `σ ∈ Σ_{k+n}`. -/
noncomputable def freeLeg (σ : 𝔪 (k + n) ⟶ 𝔪 (k + n)) :
    Sph k ⊗ K ⟶ ((freeSpectrum n).obj K).X.functor.obj (𝔪 (k + n)) :=
  Sph k ◁ Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => K) (𝟙 _) ≫
    (DayFunctor.η SymmetricSequence.sphere (freeSeqG n K)).app (𝔪 k, 𝔪 n) ≫
      (SymmetricSequence.sphere ⊗ freeSeqG n K).functor.map σ

/-- The indexing diagram of the pointwise Day convolution at level `k + n`. -/
noncomputable abbrev dayDiag : CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n)) ⥤
    PointedSSet.{0} :=
  CostructuredArrow.proj (tensor FiniteBijection) (𝔪 (k + n)) ⋙
    (SymmetricSequence.sphere.functor ⊠ (freeSeqG n K).functor)

variable {k n}

lemma len_eq_of (j : CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n)))
    (g : 𝔪 n ⟶ j.left.2) : j.left.1.len = k := by
  have h1 := congrArg FiniteBijection.len (FiniteBijection.eq_of_hom j.hom)
  have h2 := congrArg FiniteBijection.len (FiniteBijection.eq_of_hom g)
  change j.left.1.len + j.left.2.len = k + n at h1
  change n = j.left.2.len at h2
  omega

/-- The cast isomorphism `a ≅ mk k`. -/
noncomputable def castIso (j : CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n)))
    (g : 𝔪 n ⟶ j.left.2) : j.left.1 ≅ 𝔪 k :=
  FiniteBijection.isoMk (finCongr (len_eq_of j g))

/-- The permutation `σ_g = (α⁻¹ ⊗ g) ≫ f` attached to a summand. -/
noncomputable def permOf (j : CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n)))
    (g : 𝔪 n ⟶ j.left.2) : 𝔪 (k + n) ⟶ 𝔪 (k + n) :=
  ((castIso j g).inv ⊗ₘ g) ≫ j.hom

variable (k n) in
/-- The distinguished object `((mk k, mk n), σ)`. -/
noncomputable abbrev baseObj (σ : 𝔪 (k + n) ⟶ 𝔪 (k + n)) :
    CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n)) where
  left := (𝔪 k, 𝔪 n)
  right := ⟨⟨⟩⟩
  hom := σ

lemma castIso_baseObj (σ : 𝔪 (k + n) ⟶ 𝔪 (k + n)) (g : 𝔪 n ⟶ 𝔪 n) :
    (castIso (baseObj k n σ) g).hom = 𝟙 _ := by
  ext i
  rfl

lemma permOf_baseObj (σ : 𝔪 (k + n) ⟶ 𝔪 (k + n)) :
    permOf (baseObj k n σ) (𝟙 _) = σ := by
  have : (castIso (baseObj k n σ) (𝟙 _)).inv = 𝟙 _ := by
    ext i
    rfl
  simp only [permOf, this]
  exact (congrArg (· ≫ σ) (MonoidalCategory.id_tensorHom_id _ _)).trans (Category.id_comp σ)

/-- The balancing relation transported to summands. -/
lemma permOf_naturality {j j' : CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n))}
    (φ : j ⟶ j') (g : 𝔪 n ⟶ j.left.2) :
    permOf j g = (((castIso j g).inv ≫ φ.left.1 ≫ (castIso j' (g ≫ φ.left.2)).hom) ▷ 𝔪 n) ≫
      permOf j' (g ≫ φ.left.2) := by
  have w := CostructuredArrow.w φ
  change (φ.left.1 ⊗ₘ φ.left.2) ≫ j'.hom = j.hom at w
  simp only [permOf, ← w]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  congr 1

variable {K}

/-- The leg at `j` of the cocone attached to a family `ψ`. -/
noncomputable def balLegAt {Y : PointedSSet.{0}}
    (ψ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) → (Sph k ⊗ K ⟶ Y))
    (j : CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n))) :
    SymmetricSequence.sphere.functor.obj j.left.1 ⊗ (∐ fun _ : 𝔪 n ⟶ j.left.2 => K) ⟶ Y :=
  MonoidalClosed.uncurry (Sigma.desc fun g =>
    MonoidalClosed.curry ((SymmetricSequence.sphere.functor.map (castIso j g).hom ▷ K) ≫
      ψ (permOf j g)))

lemma balLegAt_restrict {Y : PointedSSet.{0}}
    (ψ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) → (Sph k ⊗ K ⟶ Y))
    (j : CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n))) (g : 𝔪 n ⟶ j.left.2) :
    SymmetricSequence.sphere.functor.obj j.left.1 ◁ Sigma.ι (fun _ : 𝔪 n ⟶ j.left.2 => K) g ≫
        balLegAt ψ j =
      (SymmetricSequence.sphere.functor.map (castIso j g).hom ▷ K) ≫ ψ (permOf j g) := by
  rw [balLegAt, ← MonoidalClosed.uncurry_natural_left, Sigma.ι_desc,
    MonoidalClosed.uncurry_curry]

lemma balLegAt_nat {Y : PointedSSet.{0}}
    (ψ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) → (Sph k ⊗ K ⟶ Y))
    (hψ : ∀ τ σ, ψ ((τ ▷ 𝔪 n) ≫ σ) = (SymmetricSequence.sphere.functor.map τ ▷ K) ≫ ψ σ)
    {j j' : CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n))} (φ : j ⟶ j') :
    (SymmetricSequence.sphere.functor.map φ.left.1 ⊗ₘ seqMap n K φ.left.2) ≫
      balLegAt ψ j' = balLegAt ψ j := by
  apply tensor_sigma_hom_ext
  intro g
  rw [balLegAt_restrict, tensorHom_def, Category.assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ι_seqMap, balLegAt_restrict,
    permOf_naturality φ g, hψ, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 3

/-- A balanced family `ψ` gives a cocone over the Day indexing diagram. -/
noncomputable def balancedCocone {Y : PointedSSet.{0}}
    (ψ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) → (Sph k ⊗ K ⟶ Y))
    (hψ : ∀ τ σ, ψ ((τ ▷ 𝔪 n) ≫ σ) = (SymmetricSequence.sphere.functor.map τ ▷ K) ≫ ψ σ) :
    Cocone (dayDiag k n K) where
  pt := Y
  ι :=
    { app := fun j => balLegAt ψ j
      naturality := fun j j' φ => by
        have hmap : (dayDiag k n K).map φ = (SymmetricSequence.sphere.functor.map φ.left.1 ⊗ₘ
            seqMap n K φ.left.2) := by
          simp [dayDiag, tensorHom_def]
          rfl
        rw [hmap]
        exact (balLegAt_nat ψ hψ φ).trans (Category.comp_id _).symm }

variable (k n K)

lemma freeLeg_balanced (τ : 𝔪 k ⟶ 𝔪 k) (σ : 𝔪 (k + n) ⟶ 𝔪 (k + n)) :
    freeLeg k n K ((τ ▷ 𝔪 n) ≫ σ) =
      (SymmetricSequence.sphere.functor.map τ ▷ K) ≫ freeLeg k n K σ := by
  have hη := (DayFunctor.η SymmetricSequence.sphere (freeSeqG n K)).naturality
    (X := (𝔪 k, 𝔪 n)) (Y := (𝔪 k, 𝔪 n)) (τ, 𝟙 _)
  have hmap : (SymmetricSequence.sphere.functor ⊠ (freeSeqG n K).functor).map
      ((τ, 𝟙 (𝔪 n)) : (𝔪 k, 𝔪 n) ⟶ (𝔪 k, 𝔪 n)) =
        SymmetricSequence.sphere.functor.map τ ▷ _ := by
    simp
  rw [hmap] at hη
  have hη' : SymmetricSequence.sphere.functor.map τ ▷ (∐ fun _ : 𝔪 n ⟶ 𝔪 n => K) ≫
      (DayFunctor.η SymmetricSequence.sphere (freeSeqG n K)).app (𝔪 k, 𝔪 n) =
    (DayFunctor.η SymmetricSequence.sphere (freeSeqG n K)).app (𝔪 k, 𝔪 n) ≫
      (SymmetricSequence.sphere ⊗ freeSeqG n K).functor.map (τ ▷ 𝔪 n) := by
    rw [← tensorHom_id]
    exact hη
  have := congrArg (fun t => Sph k ◁ Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => K) (𝟙 _) ≫ t ≫
    (SymmetricSequence.sphere ⊗ freeSeqG n K).functor.map σ) hη'
  rw [freeLeg, freeLeg, Functor.map_comp]
  refine this.symm.trans ?_
  exact whisker_exchange_assoc (C := PointedSSet.{0}) (SymmetricSequence.sphere.functor.map τ)
    (Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => K) (𝟙 _))
    ((DayFunctor.η SymmetricSequence.sphere (freeSeqG n K)).app (𝔪 k, 𝔪 n) ≫
      (SymmetricSequence.sphere ⊗ freeSeqG n K).functor.map σ)

/-- The cofork exhibiting `(F_n K)_{k+n}` as the balanced quotient. -/
noncomputable def freeCofork : Cofork (balLeft k n K) (balRight k n K) :=
  Cofork.ofπ (Sigma.desc (freeLeg k n K)) (by
    refine Sigma.hom_ext _ _ fun p => ?_
    rw [balLeft, balRight, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc,
      Sigma.ι_desc]
    exact freeLeg_balanced k n K p.1 p.2)

/-- The Day-convolution cocone at level `k + n`. -/
noncomputable def dayCocone : Cocone (dayDiag k n K) :=
  (Functor.LeftExtension.mk _ (DayFunctor.η SymmetricSequence.sphere (freeSeqG n K))).coconeAt
    (𝔪 (k + n))

/-- The pointwise Kan extension property of the Day convolution at level `k + n`. -/
noncomputable def dayPointwise : IsColimit (dayCocone k n K) :=
  LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionConvolutionExtensionUnit
    (C := FiniteBijection) (V := PointedSSet.{0}) SymmetricSequence.sphere (freeSeqG n K)
    (𝔪 (k + n))

lemma dayCocone_ι (j : CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n))) :
    (dayCocone k n K).ι.app j =
    (DayFunctor.η SymmetricSequence.sphere (freeSeqG n K)).app j.left ≫
      (SymmetricSequence.sphere ⊗ freeSeqG n K).functor.map j.hom := rfl

variable {k n K} in
/-- Every generator class of the Day cocone is a translate of a `freeLeg`. -/
lemma dayCocone_restrict (j : CostructuredArrow (tensor FiniteBijection) (𝔪 (k + n)))
    (g : 𝔪 n ⟶ j.left.2) :
    SymmetricSequence.sphere.functor.obj j.left.1 ◁ Sigma.ι (fun _ : 𝔪 n ⟶ j.left.2 => K) g ≫
        (dayCocone k n K).ι.app j =
      (SymmetricSequence.sphere.functor.map (castIso j g).hom ▷ K) ≫
        freeLeg k n K (permOf j g) := by
  let φ : j ⟶ baseObj k n (permOf j g) :=
    CostructuredArrow.homMk ((castIso j g).hom, Groupoid.inv g) (by
      change ((castIso j g).hom ⊗ₘ Groupoid.inv g) ≫ ((castIso j g).inv ⊗ₘ g) ≫ j.hom = j.hom
      rw [← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Groupoid.inv_comp,
        MonoidalCategory.id_tensorHom_id, Category.id_comp])
  have hw := (dayCocone k n K).w φ
  have hmap : (dayDiag k n K).map φ = (SymmetricSequence.sphere.functor.map (castIso j g).hom ⊗ₘ
      seqMap n K (Groupoid.inv g)) := by
    rw [tensorHom_def]
    rfl
  rw [hmap] at hw
  refine (congrArg (_ ≫ ·) hw.symm).trans ?_
  have e : SymmetricSequence.sphere.functor.obj j.left.1 ◁
      Sigma.ι (fun _ : 𝔪 n ⟶ j.left.2 => K) g ≫
      (SymmetricSequence.sphere.functor.map (castIso j g).hom ⊗ₘ seqMap n K (Groupoid.inv g)) =
      (SymmetricSequence.sphere.functor.map (castIso j g).hom ▷ K) ≫
        Sph k ◁ Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => K) (𝟙 _) := by
    rw [tensorHom_def, ← Category.assoc, whisker_exchange, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ι_seqMap, Groupoid.comp_inv]
  exact congrArg (· ≫ (dayCocone k n K).ι.app (baseObj k n (permOf j g))) e

variable {k n K} in
/-- The family attached to a cofork. -/
noncomputable def coforkFamily (s : Cofork (balLeft k n K) (balRight k n K))
    (σ : 𝔪 (k + n) ⟶ 𝔪 (k + n)) : Sph k ⊗ K ⟶ s.pt :=
  Sigma.ι (fun _ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K) σ ≫ s.π

variable {k n K} in
lemma coforkFamily_balanced (s : Cofork (balLeft k n K) (balRight k n K))
    (τ : 𝔪 k ⟶ 𝔪 k) (σ : 𝔪 (k + n) ⟶ 𝔪 (k + n)) :
    coforkFamily s ((τ ▷ 𝔪 n) ≫ σ) =
      (SymmetricSequence.sphere.functor.map τ ▷ K) ≫ coforkFamily s σ := by
  have h := congrArg (Sigma.ι (fun _ : (𝔪 k ⟶ 𝔪 k) × (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K)
    (τ, σ) ≫ ·) s.condition
  simp only [balLeft, balRight, Sigma.ι_desc_assoc, Category.assoc] at h
  exact h

/-- `(F_n K)_{k+n}` is the balanced quotient: the cofork is a colimit. -/
noncomputable def freeCoforkIsColimit : IsColimit (freeCofork k n K) :=
  Cofork.IsColimit.mk _
    (fun s => (dayPointwise k n K).desc
      (balancedCocone (coforkFamily s) (coforkFamily_balanced s)))
    (fun s => by
      refine Sigma.hom_ext _ _ fun σ => ?_
      have h2 := (dayPointwise k n K).fac
        (balancedCocone (coforkFamily s) (coforkFamily_balanced s)) (baseObj k n σ)
      have h3 := balLegAt_restrict (coforkFamily s) (baseObj k n σ) (𝟙 _)
      rw [castIso_baseObj, CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp,
        permOf_baseObj] at h3
      have h4 : Sigma.ι (fun _ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K) σ ≫
          Sigma.desc (freeLeg k n K) = freeLeg k n K σ := Sigma.ι_desc _ _
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ (dayPointwise k n K).desc
        (balancedCocone (coforkFamily s) (coforkFamily_balanced s))) h4).trans ?_
      refine (congrArg (Sph k ◁ Sigma.ι (fun _ : 𝔪 n ⟶ 𝔪 n => K) (𝟙 _) ≫ ·) h2).trans ?_
      exact h3)
    (fun s m hm => by
      refine (dayPointwise k n K).hom_ext fun j => ?_
      refine Eq.trans ?_ ((dayPointwise k n K).fac
        (balancedCocone (coforkFamily s) (coforkFamily_balanced s)) j).symm
      apply tensor_sigma_hom_ext
      intro g
      have r1 := dayCocone_restrict (K := K) j g
      have r2 := balLegAt_restrict (coforkFamily s) j g
      have r3 : freeLeg k n K (permOf j g) ≫ m = coforkFamily s (permOf j g) := by
        have h := congrArg (Sigma.ι (fun _ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K)
          (permOf j g) ≫ ·) hm
        refine Eq.trans ?_ h
        have h5 : Sigma.ι (fun _ : (𝔪 (k + n) ⟶ 𝔪 (k + n)) => Sph k ⊗ K) (permOf j g) ≫
          Sigma.desc (freeLeg k n K) = freeLeg k n K (permOf j g) := Sigma.ι_desc _ _
        exact (congrArg (· ≫ m) h5).symm
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ m) r1).trans
        ((congrArg (SymmetricSequence.sphere.functor.map (castIso j g).hom ▷ K ≫ ·) r3).trans
          r2.symm))

end StableAdams.SectionedFibrationClassification.SymSp
