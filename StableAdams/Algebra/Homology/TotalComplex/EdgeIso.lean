module

public import StableAdams.Algebra.Homology.TotalComplex.VanishingOfRows
import Aesop.Main

@[expose] public section

/-!
# The edge isomorphism in the bottom nonvanishing degree of a first-quadrant bicomplex

For a map `φ : K ⟶ L` of first-quadrant bicomplexes whose rows have no homology below degree `n`
and on which `φ` induces isomorphisms of the degree-`n` row homology, the map of total complexes is an
isomorphism on `H_n` (**`isIso_homologyMap_total_of_rows`**). This is exact: no spectral sequence is used, only
the degreewise split short exact sequence `row 0 ⟶ Tot K ⟶ Tot (rowsSucc K)[1]`, its naturality
(`rowZeroSCMap`) and the vanishing theorem `isZero_total_homology_of_rows`.

If row `0` of `K` and of `L` is the zero complex, the projection `Tot K ⟶ Tot (rowsSucc K)[1]` is an
isomorphism, and `H_{n+1}(Tot φ)` is an isomorphism as soon as `H_n(Tot (rowsSucc φ))` is
(**`isIso_homologyMap_total_succ_of_rowZero`**).
-/

open CategoryTheory Limits HomologicalComplex

universe v u

namespace StableAdams.ConnectiveComplexKTheory.HZ

open HomologicalComplex₂ ComplexShape StableAdams.ConnectiveComplexKTheory.GammaConnectivity HomologicalComplex.HomologySequence

variable {C : Type u} [Category.{v} C] [Abelian C]

omit [Abelian C] in
theorem mono_of_isZero_src {X Y : C} (hX : IsZero X) (f : X ⟶ Y) : Mono f :=
  ⟨fun _ _ _ => hX.eq_of_tgt _ _⟩

omit [Abelian C] in
theorem epi_of_isZero_tgt {X Y : C} (hY : IsZero Y) (f : X ⟶ Y) : Epi f :=
  ⟨fun _ _ _ => hY.eq_of_src _ _⟩

theorem isIso_of_isZero {X Y : C} (hX : IsZero X) (hY : IsZero Y) (f : X ⟶ Y) : IsIso f :=
  ⟨⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩⟩

theorem isZero_chainComplex {X : ChainComplex C ℕ} (h : ∀ p, IsZero (X.X p)) : IsZero X := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · ext p; exact (h p).eq_of_src _ _
  · ext p; exact (h p).eq_of_tgt _ _

/-- The map of the bicomplexes of rows `≥ 1`. -/
abbrev rowsSuccHom {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)} (φ : K ⟶ L) :
    rowsSucc K ⟶ rowsSucc L where
  f p := { f q := (φ.f p).f (q + 1) }

theorem dropRowZero_naturality {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (φ : K ⟶ L) :
    total.map φ (ComplexShape.down ℕ) ≫ dropRowZero L =
      dropRowZero K ≫ extendMap (total.map (rowsSuccHom φ) (ComplexShape.down ℕ)) (embeddingDownNatAdd 1) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rcases n with _ | n
  · exact (isZero_extend_X _ _ 0 fun _ ↦ by simp).eq_of_tgt _ _
  · refine total.hom_ext _ fun p q h ↦ ?_
    rcases q with _ | q
    · simp
    · simp [extendMap_f _ (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 n)]

/-- The map of the short exact sequences `row 0 ⟶ Tot ⟶ Tot (rowsSucc)[1]` induced by `φ`. -/
noncomputable def rowZeroSCMap {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (φ : K ⟶ L) : rowZeroShortComplex K ⟶ rowZeroShortComplex L where
  τ₁ := ((eval C (ComplexShape.down ℕ) 0).mapHomologicalComplex _).map φ
  τ₂ := total.map φ (ComplexShape.down ℕ)
  τ₃ := extendMap (total.map (rowsSuccHom φ) (ComplexShape.down ℕ)) (embeddingDownNatAdd 1)
  comm₁₂ := by
    ext n
    simp
  comm₂₃ := dropRowZero_naturality φ

theorem isZero_homology_extend_succ (X : ChainComplex C ℕ) (m : ℕ) (h : IsZero (X.homology m)) :
    IsZero ((X.extend (embeddingDownNatAdd 1)).homology (m + 1)) :=
  h.of_iso (X.extendHomologyIso (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 m))

theorem isZero_homology_extend_zero (X : ChainComplex C ℕ) :
    IsZero ((X.extend (embeddingDownNatAdd 1)).homology 0) :=
  (extend_exactAt _ _ 0 fun _ ↦ by simp).isZero_homology

/-- The total homology of the rows `≥ 1`, one degree up, vanishes up to degree `n` when the rows have no
homology below `n`. -/
theorem isZero_homology_extend_rowsSucc (n : ℕ)
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (hK : ∀ p q, p < n → IsZero ((bicRow K q).homology p)) :
    IsZero ((((rowsSucc K).total (ComplexShape.down ℕ)).extend (embeddingDownNatAdd 1)).homology n) := by
  rcases n with _ | m
  · exact isZero_homology_extend_zero _
  · exact isZero_homology_extend_succ _ m (isZero_total_homology_of_rows m (rowsSucc K)
      (fun p q h => hK p (q + 1) (by omega)) m le_rfl)

/-- **The edge isomorphism.** -/
theorem isIso_homologyMap_total_of_rows (n : ℕ)
    {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)} (φ : K ⟶ L)
    (hK : ∀ p q, p < n → IsZero ((bicRow K q).homology p))
    (hL : ∀ p q, p < n → IsZero ((bicRow L q).homology p))
    (hφ : ∀ q, IsIso (homologyMap (((eval C (ComplexShape.down ℕ) q).mapHomologicalComplex _).map φ) n)) :
    IsIso (homologyMap (total.map φ (ComplexShape.down ℕ)) n) := by
  have hepi : Epi (homologyMap (total.map (rowsSuccHom φ) (ComplexShape.down ℕ)) n) := by
    refine epi_homologyMap_τ₂ (rowZeroSCMap (rowsSuccHom φ)) (rowZeroShortComplex_shortExact _)
      (rowZeroShortComplex_shortExact _) n ?_ ?_ ?_
    · have := hφ 1
      change Epi (homologyMap (((eval C (ComplexShape.down ℕ) 1).mapHomologicalComplex _).map φ) n)
      infer_instance
    · exact epi_of_isZero_tgt (isZero_homology_extend_rowsSucc n (rowsSucc L)
        (fun p q h => hL p (q + 1) h)) _
    · intro k hk
      obtain rfl : k + 1 = n := by simpa using hk
      exact mono_of_isZero_src (hK k 1 (by omega)) _
  refine isIso_homologyMap_τ₂ (rowZeroSCMap φ) (rowZeroShortComplex_shortExact K)
    (rowZeroShortComplex_shortExact L) n ?_ (hφ 0) ?_ ?_
  · rintro i rfl
    exact (epi_homologyMap_extendMap_iff _ (embeddingDownNatAdd_f 1 n)).2 hepi
  · exact isIso_of_isZero (isZero_homology_extend_rowsSucc n K hK)
      (isZero_homology_extend_rowsSucc n L hL) _
  · intro k hk
    obtain rfl : k + 1 = n := by simpa using hk
    exact mono_of_isZero_src (hK k 0 (by omega)) _

/-- **With row `0` zero, `H_{n+1}(Tot φ)` is `H_n(Tot (rowsSucc φ))`.** -/
theorem isIso_homologyMap_total_succ_of_rowZero (n : ℕ)
    {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)} (φ : K ⟶ L)
    (hK : ∀ p, IsZero ((K.X p).X 0)) (hL : ∀ p, IsZero ((L.X p).X 0))
    (h : IsIso (homologyMap (total.map (rowsSuccHom φ) (ComplexShape.down ℕ)) n)) :
    IsIso (homologyMap (total.map φ (ComplexShape.down ℕ)) (n + 1)) := by
  have hzK : IsZero (rowZeroShortComplex K).X₁ :=
    isZero_chainComplex fun p => hK p
  have hzL : IsZero (rowZeroShortComplex L).X₁ :=
    isZero_chainComplex fun p => hL p
  have hgK : IsIso (dropRowZero K) := (rowZeroShortComplex_shortExact K).isIso_g_iff.2 hzK
  have hgL : IsIso (dropRowZero L) := (rowZeroShortComplex_shortExact L).isIso_g_iff.2 hzL
  have h3 : IsIso (homologyMap (extendMap (total.map (rowsSuccHom φ) (ComplexShape.down ℕ))
      (embeddingDownNatAdd 1)) (n + 1)) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap] at h ⊢
    exact (quasiIsoAt_extendMap_iff _ (embeddingDownNatAdd 1) (embeddingDownNatAdd_f 1 n)).2 h
  have hsq := congrArg (fun f => homologyMap f (n + 1)) (dropRowZero_naturality φ)
  simp only [homologyMap_comp] at hsq
  have : IsIso (homologyMap (total.map φ (ComplexShape.down ℕ)) (n + 1) ≫
      homologyMap (dropRowZero L) (n + 1)) := by
    rw [hsq]; infer_instance
  exact IsIso.of_isIso_comp_right _ (homologyMap (dropRowZero L) (n + 1))

end StableAdams.ConnectiveComplexKTheory.HZ
