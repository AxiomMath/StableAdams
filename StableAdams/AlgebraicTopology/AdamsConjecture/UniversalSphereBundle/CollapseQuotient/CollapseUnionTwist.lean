module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Twisting and the collapse union

The trivialization `triv b : Sing ∏_t V_t ⊗ Δ[m] ⟶ E_A` over a base simplex `b` is compatible with rigid
inclusions (`twist_incl`, `untw_incl`). Hence, with `W ⊆ Sing ∏_t V_t` the subcomplex of fibre simplices coming from
the zero section or from some `E_T`, `T ∈ 𝒞` (`InFibreUnion`), a trivialized simplex lies in the collapse union `L`
iff its fibre path lies in `W` (**`twist_mem_collapseUnion_iff`**), over every base simplex, not only the base vertex.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ)

/-- The fibre map of a rigid inclusion, as a continuous map. -/
abbrev inclC {T A : Finset (Fin n)} (h : T ⊆ A) : C(FibX n I T, FibX n I A) :=
  ⟨rigidInclX h, continuous_rigidInclX h⟩

/-- **Twisting commutes with rigid inclusions.** -/
theorem twist_incl {T A : Finset (Fin n)} (h : T ⊆ A) {m k : ℕ} (b : BB I _⦋m⦌) (a : C(Simp k, FibX n I T))
    (θ : ⦋k⦌ ⟶ ⦋m⦌) :
    (rigidInclGL (I := I) h).app _ ((rigidUntwist n I T).twist b a θ) =
      (rigidUntwist n I A).twist b ((inclC I h).comp a) θ :=
  action_ext (ContinuousMap.ext fun _ => rfl) (bar_ext fun t =>
    (labs_actMap _ _ _ _ _ _ _ _ t).trans (by simp only [Untwist.twist, bundleProj_mkE]; rfl))

/-- **Untwisting commutes with rigid inclusions.** -/
theorem untw_incl {T A : Finset (Fin n)} (h : T ⊆ A) {m k : ℕ} (b : BB I _⦋m⦌) (θ : ⦋k⦌ ⟶ ⦋m⦌)
    (e : EA I T _⦋k⦌) :
    (rigidUntwist n I A).untw b θ ((rigidInclGL (I := I) h).app _ e) =
      (inclC I h).comp ((rigidUntwist n I T).untw b θ e) :=
  ContinuousMap.ext fun _ => rfl

variable (A : Finset (Fin n))

/-- The fibre simplices coming from `E_T` (as `C(Δ^k, ∏ V^T)`-paths composed with the inclusion). -/
def InPiece (T : Finset (Fin n)) (h : T ⊆ A) {k : ℕ} (a : C(Simp k, FibX n I A)) : Prop :=
  ∃ a' : C(Simp k, FibX n I T), (inclC I h).comp a' = a

/-- **The fibre union** `W`: a path is in `W` iff it comes from the zero-section piece or from `E_T`, `T ∈ 𝒞`. -/
def InFibreUnion {k : ℕ} (a : C(Simp k, FibX n I A)) : Prop :=
  InPiece I A ∅ (Finset.empty_subset A) a ∨ ∃ T, ∃ hT : T ∈ rigidCollapse I A, InPiece I A T hT.1.1 a

/-- **A twisted simplex lies in `E_T` iff its fibre path comes from `E_T`.** -/
theorem twist_mem_range_iff {T : Finset (Fin n)} (h : T ⊆ A) {m k : ℕ} (b : BB I _⦋m⦌)
    (a : C(Simp k, FibX n I A)) (θ : ⦋k⦌ ⟶ ⦋m⦌) :
    (rigidUntwist n I A).twist b a θ ∈ (SSet.Subcomplex.range (rigidInclGL (I := I) h)).obj (op ⦋k⦌) ↔
      InPiece I A T h a := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨(rigidUntwist n I T).untw b θ τ, ?_⟩
    have hpA : (rigidUntwist n I A).proj.app _ ((rigidInclGL (I := I) h).app _ τ) = (BB I).map θ.op b := by
      rw [hτ]; exact (rigidUntwist n I A).proj_twist b a θ
    apply (rigidUntwist n I A).twist_injective b θ
    rw [← untw_incl I h b θ τ, (rigidUntwist n I A).twist_untw b θ _ hpA, hτ]
  · rintro ⟨a', rfl⟩
    exact ⟨(rigidUntwist n I T).twist b a' θ, twist_incl I h b a' θ⟩

/-- **A twisted simplex lies in the collapse union `L` iff its fibre path lies in `W`**, over every base simplex. -/
theorem twist_mem_collapseUnion_iff {m k : ℕ} (b : BB I _⦋m⦌) (a : C(Simp k, FibX n I A)) (θ : ⦋k⦌ ⟶ ⦋m⦌) :
    (rigidUntwist n I A).twist b a θ ∈ (collapseUnion I A).obj (op ⦋k⦌) ↔ InFibreUnion I A a := by
  change _ ∈ (SSet.Subcomplex.range (zsec (I := I) A)).obj _ ∪
    (⨆ T : {T : Finset (Fin n) // T ∈ rigidCollapse I A},
      SSet.Subcomplex.range (rigidInclGL (I := I) T.2.1.1)).obj _ ↔ _
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion]
  refine or_congr (twist_mem_range_iff I A _ b a θ) ⟨fun ⟨T, hT⟩ => ?_, fun ⟨T, hT, h⟩ => ?_⟩
  · exact ⟨T.1, T.2, (twist_mem_range_iff I A _ b a θ).1 hT⟩
  · exact ⟨⟨T, hT⟩, (twist_mem_range_iff I A _ b a θ).2 h⟩

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
