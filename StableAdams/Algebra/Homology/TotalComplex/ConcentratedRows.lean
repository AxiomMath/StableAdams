module

public import TauCeti.Algebra.Homology.SpectralSequence.Bicomplex.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Total homology of a first-quadrant bicomplex with diagonally concentrated rows

Let `L` be a first-quadrant bicomplex whose row `s` has homology only in degree `s`. The filtration
of the total complex by rows (Tau Ceti: `totalRowsGE`, with short exact sequences
`row s → Tot(rows ≥ s) → Tot(rows ≥ s + 1)`) gives, by the homology long exact sequences:
the total homology vanishes in odd degrees and in degree `2j` is the homology of row `j` in
degree `j`.
-/

noncomputable section

open CategoryTheory Limits ComplexShape

namespace StableAdams.ConnectiveComplexKTheory

variable {C : Type*} [Category C] [Abelian C]

section LES

variable {S : ShortComplex (ChainComplex C ℕ)} (hS : S.ShortExact)
include hS

lemma isIso_homologyMap_g_of_isZero (n : ℕ) (h₁ : IsZero (S.X₁.homology (n + 1)))
    (h₀ : IsZero (S.X₁.homology n)) :
    IsIso (HomologicalComplex.homologyMap S.g (n + 1)) := by
  have hm : Mono (HomologicalComplex.homologyMap S.g (n + 1)) :=
    (hS.homology_exact₂ (n + 1)).mono_g (h₁.eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap S.g (n + 1)) :=
    (hS.homology_exact₃ (n + 1) n (by simp)).epi_f (h₀.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma isIso_homologyMap_f_of_isZero (n : ℕ) (h₃ : IsZero (S.X₃.homology (n + 1)))
    (h₃' : IsZero (S.X₃.homology n)) :
    IsIso (HomologicalComplex.homologyMap S.f n) := by
  have hm : Mono (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₁ (n + 1) n (by simp)).mono_g (h₃.eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₂ n).epi_f (h₃'.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma isZero_homology_X₂_of_isZero (n : ℕ) (h₁ : IsZero (S.X₁.homology n))
    (h₃ : IsZero (S.X₃.homology n)) : IsZero (S.X₂.homology n) :=
  (hS.homology_exact₂ n).isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

end LES

variable (L : HomologicalComplex₂ C (down ℕ) (down ℕ))

/-- Row `s` of `L`. -/
abbrev bicRow (s : ℕ) : ChainComplex C ℕ :=
  ((HomologicalComplex.eval C (down ℕ) s).mapHomologicalComplex (down ℕ)).obj L

variable (hrow : ∀ s k, k ≠ s → IsZero ((bicRow L s).homology k))
include hrow

lemma isZero_totalRow_homology_of_ne (s m : ℕ) (hm : m ≠ 2 * s) :
    IsZero ((L.totalRow s).homology m) := by
  rcases Nat.lt_or_ge m s with h | h
  · exact L.isZero_totalRow_homology s m h
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + s := ⟨m - s, by omega⟩
    exact (hrow s k (by omega)).of_iso (L.totalRowHomologyIso s k)

omit hrow in
lemma isZero_totalRowsGE_homology_of_lt (t m : ℕ) (h : m < t) :
    IsZero ((L.totalRowsGE t).homology m) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (L.isZero_totalRowsGE_X t m h)

lemma isIso_homologyMap_totalRowsGEMap (s n : ℕ) (h₁ : n + 1 ≠ 2 * s) (h₀ : n ≠ 2 * s) :
    IsIso (HomologicalComplex.homologyMap (L.totalRowsGEMap s) (n + 1)) :=
  isIso_homologyMap_g_of_isZero (L.totalRowShortComplex_shortExact s) n
    (isZero_totalRow_homology_of_ne L hrow s _ h₁) (isZero_totalRow_homology_of_ne L hrow s _ h₀)

lemma isZero_totalRowsGE_homology (t m : ℕ) (hm : m < 2 * t) :
    IsZero ((L.totalRowsGE t).homology m) := by
  suffices ∀ k t m, m < 2 * t → m < t + k → IsZero ((L.totalRowsGE t).homology m) from
    this (m + 1) t m hm (by omega)
  intro k
  induction k with
  | zero => intro t m _ h; exact isZero_totalRowsGE_homology_of_lt L t m (by omega)
  | succ k ih =>
    intro t m hm hk
    rcases Nat.lt_or_ge m t with h | h
    · exact isZero_totalRowsGE_homology_of_lt L t m h
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have := isIso_homologyMap_totalRowsGEMap L hrow t n (by omega) (by omega)
      exact (ih (t + 1) (n + 1) (by omega) (by omega)).of_iso
        (asIso (HomologicalComplex.homologyMap (L.totalRowsGEMap t) (n + 1)))

lemma isIso_homologyMap_totalRowsGEMap' (s n : ℕ) (hn : 2 * s + 2 ≤ n) :
    IsIso (HomologicalComplex.homologyMap (L.totalRowsGEMap s) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact isIso_homologyMap_totalRowsGEMap L hrow s m (by omega) (by omega)

/-- The total homology in degree `n` is that of the rows `≥ s` for `2s ≤ n`. -/
def totalHomologyIsoGE (n : ℕ) : ∀ s, 2 * s ≤ n →
    ((L.total (down ℕ)).homology n ≅ (L.totalRowsGE s).homology n)
  | 0, _ => Iso.refl _
  | s + 1, h =>
    haveI := isIso_homologyMap_totalRowsGEMap' L hrow s n (by omega)
    totalHomologyIsoGE n s (by omega) ≪≫
      asIso (HomologicalComplex.homologyMap (L.totalRowsGEMap s) n)

/-- **Even degrees.** -/
def totalHomologyEvenIso (j : ℕ) :
    (L.total (down ℕ)).homology (2 * j) ≅ (bicRow L j).homology j :=
  haveI := isIso_homologyMap_f_of_isZero (L.totalRowShortComplex_shortExact j) (2 * j)
    (isZero_totalRowsGE_homology L hrow (j + 1) _ (by omega))
    (isZero_totalRowsGE_homology L hrow (j + 1) _ (by omega))
  totalHomologyIsoGE L hrow (2 * j) j le_rfl ≪≫
    (asIso (HomologicalComplex.homologyMap (L.totalRowι j) (2 * j))).symm ≪≫
    eqToIso (congrArg (fun m => (L.totalRow j).homology m) (by omega : 2 * j = j + j)) ≪≫
    L.totalRowHomologyIso j j

/-- **Odd degrees.** -/
lemma isZero_totalHomology_odd (j : ℕ) : IsZero ((L.total (down ℕ)).homology (2 * j + 1)) := by
  refine IsZero.of_iso ?_ (totalHomologyIsoGE L hrow (2 * j + 1) j (by omega))
  exact isZero_homology_X₂_of_isZero (L.totalRowShortComplex_shortExact j) (2 * j + 1)
    (isZero_totalRow_homology_of_ne L hrow j _ (by omega))
    (isZero_totalRowsGE_homology L hrow (j + 1) _ (by omega))

end StableAdams.ConnectiveComplexKTheory
