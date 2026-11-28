module

public import StableAdams.Topology.Sheaves.Leray.ShiftCurveFamily

@[expose] public section

/-!
# The short exact sequences of the two-row Leray sequence

For a complex `P^•` in an abelian category with a monomorphism
`η : F ⟶ P⁰` exact at `P⁰`, put `B¹ = coker η ↪ Z¹ = ker(P¹ ⟶ P²)` and `R¹ = Z¹ / B¹`. The sequences
`0 ⟶ F ⟶ P⁰ ⟶ B¹ ⟶ 0` and `0 ⟶ B¹ ⟶ Z¹ ⟶ R¹ ⟶ 0` are short exact.

* `bSh`, `bToZ`, `mono_bToZ`, `rOne`, `ses₁`, `ses₁_shortExact`, `ses₂`, `ses₂_shortExact`.
-/

noncomputable section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace Abelian

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace TwoRow

variable {C : Type u} [Category.{v} C] [Abelian C] (P : CochainComplex C ℕ) {F : C} (η : F ⟶ P.X 0)
  (wη : η ≫ P.d 0 1 = 0)

/-- **The degree-one coboundary object** `B¹ = coker(F ⟶ P⁰)`. -/
abbrev bSh : C := cokernel η

/-- Its map to `Z¹ = ker(P¹ ⟶ P²)`. -/
def bToZ : bSh P η ⟶ kernel (P.d 1 2) :=
  kernel.lift _ (cokernel.desc η (P.d 0 1) wη) (by
    rw [← cancel_epi (cokernel.π η), ← Category.assoc, cokernel.π_desc, HomologicalComplex.d_comp_d, comp_zero])

lemma bToZ_ι : bToZ P η wη ≫ kernel.ι (P.d 1 2) = cokernel.desc η (P.d 0 1) wη := kernel.lift_ι _ _ _

lemma mono_bToZ (hex₀ : (ShortComplex.mk η (P.d 0 1) wη).Exact) : Mono (bToZ P η wη) := by
  have : Mono (cokernel.desc η (P.d 0 1) wη) := hex₀.mono_cokernelDesc
  have h : Mono (bToZ P η wη ≫ kernel.ι (P.d 1 2)) := by rw [bToZ_ι]; exact this
  exact mono_of_mono _ (kernel.ι (P.d 1 2))

/-- **The degree-one cohomology object** `R¹ = Z¹ / B¹`. -/
abbrev rOne : C := cokernel (bToZ P η wη)

/-- `0 ⟶ F ⟶ P⁰ ⟶ B¹ ⟶ 0`. -/
abbrev ses₁ : ShortComplex C := ShortComplex.mk η (cokernel.π η) (cokernel.condition η)

lemma ses₁_shortExact (hη : Mono η) : (ses₁ P η).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) hη
    (inferInstanceAs (Epi (cokernel.π η)))

/-- `0 ⟶ B¹ ⟶ Z¹ ⟶ R¹ ⟶ 0`. -/
abbrev ses₂ : ShortComplex C :=
  ShortComplex.mk (bToZ P η wη) (cokernel.π (bToZ P η wη)) (cokernel.condition _)

lemma ses₂_shortExact (hex₀ : (ShortComplex.mk η (P.d 0 1) wη).Exact) : (ses₂ P η wη).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (mono_bToZ P η wη hex₀) (inferInstanceAs (Epi (cokernel.π _)))

variable [HasExt.{w} C] (A : C)

end TwoRow

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
