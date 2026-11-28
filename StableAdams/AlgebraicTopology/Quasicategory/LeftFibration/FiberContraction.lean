module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.KanFiberContraction
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.LeftAnodyne
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.EndpointCylinder

@[expose] public section

/-!
# Fiber contraction of a left fibration over a contractible base

Let `π : C → K` be a left fibration and `c : K × Δ[1] → K` a contraction of `K` onto a vertex `v`:
the identity at time `0`, constant at `v` at time `1`, and constant on the vertex `v`. Lifting the
prescribed map on `(C × {0}) ∪ (C_v × Δ[1])` over `c ∘ (π × 1)` against the left fibration (relative
left cylinder lifting) gives a homotopy from the identity of `C` to a retraction onto the strict fiber
`C_v`, constant on that fiber and lying over `c` (`fib_contraction`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace BaseContr

open SSet CoCart PrefixSlice CompFilt KanFib

variable {K C : SSet.{u}} (π : C ⟶ K) (v : K _⦋0⦌) (c : K ⊗ Δ[1] ⟶ K)

/-- The degenerate vertex `v` in degree `U`. -/
abbrev dv (U : SimplexCategoryᵒᵖ) : K.obj U := K.map (U.unop.const ⦋0⦌ 0).op v

/-- A contraction of `K` onto `v` (pointwise form). -/
structure IsContraction : Prop where
  zero : ∀ {U : SimplexCategoryᵒᵖ} (x : K.obj U) (ε : (Δ[1] : SSet.{u}).obj U),
    (∀ k, (stdSimplex.objEquiv ε).toOrderHom k = 0) → c.app U ((x, ε) : (K ⊗ Δ[1] : SSet.{u}).obj U) = x
  fix : ∀ {U : SimplexCategoryᵒᵖ} (ε : (Δ[1] : SSet.{u}).obj U),
    c.app U ((dv v U, ε) : (K ⊗ Δ[1] : SSet.{u}).obj U) = dv v U
  one : ∀ {U : SimplexCategoryᵒᵖ} (x : K.obj U) (ε : (Δ[1] : SSet.{u}).obj U),
    (∀ k, (stdSimplex.objEquiv ε).toOrderHom k = 1) → c.app U ((x, ε) : (K ⊗ Δ[1] : SSet.{u}).obj U) = dv v U

/-- The strict fiber over `v`. -/
abbrev fibV : C.Subcomplex := ContrFiber.fib π v

/-- **Fiber contraction over a contractible base.** -/
theorem fib_contraction (hc : IsContraction v c) (hπ : leftFibrations π) :
    ∃ (ρ : C ⟶ (fibV π v : SSet.{u})) (H : C ⊗ Δ[1] ⟶ C),
      (fibV π v).ι ≫ ρ = 𝟙 _ ∧ endIncl C 0 ≫ H = 𝟙 C ∧ endIncl C 1 ≫ H = ρ ≫ (fibV π v).ι ∧
      ((fibV π v).ι ▷ Δ[1]) ≫ H = fst _ _ ≫ (fibV π v).ι ∧ H ≫ π = (π ▷ Δ[1]) ≫ c := by
  let A := fibV π v
  have hAπ : A.ι ≫ π = SSet.const v := ContrFiber.fib_ι_q π _
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) A.ι (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let u : sq.pt ⟶ C := sq.isPushout.desc (fst _ _) (fst _ _ ≫ A.ι) (by
    change (A.ι ▷ _) ≫ fst _ _ = (_ ◁ Λ[1, 0].ι) ≫ fst _ _ ≫ A.ι
    rw [whiskerRight_fst, whiskerLeft_fst_assoc])
  have hu₁ : sq.inl ≫ u = fst _ _ := sq.isPushout.inl_desc _ _ _
  have hu₂ : sq.inr ≫ u = fst _ _ ≫ A.ι := sq.isPushout.inr_desc _ _ _
  have hΛ : ∀ {U : SimplexCategoryᵒᵖ} (l : ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj U) k,
      (stdSimplex.objEquiv (Λ[1, 0].ι.app U l)).toOrderHom k = 0 := by
    intro U l k
    have hl : (l.1 : (Δ[1] : SSet.{u}).obj U) ∈ (stdSimplex.face ({0} : Finset (Fin 2))).obj U :=
      (le_of_eq horn_one_zero) U l.2
    have := (stdSimplex.mem_face_iff _ _).1 hl k
    exact Finset.mem_singleton.1 this
  have hinl : sq.inl ≫ sq.ι = C ◁ Λ[1, 0].ι := sq.inl_ι
  have hinr : sq.inr ≫ sq.ι = A.ι ▷ Δ[1] := sq.inr_ι
  have hsq : u ≫ π = sq.ι ≫ (π ▷ Δ[1]) ≫ c := by
    refine sq.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hu₁, ← Category.assoc, hinl]
      ext U ⟨x, l⟩
      change π.app U x = c.app U ((π.app U x, Λ[1, 0].ι.app U l) : (K ⊗ Δ[1] : SSet.{u}).obj U)
      exact (hc.zero _ _ (hΛ l)).symm
    · rw [← Category.assoc, hu₂, Category.assoc, hAπ, ← Category.assoc, hinr]
      ext U ⟨x, ε⟩
      change dv v U = c.app U ((π.app U (A.ι.app U x), ε) : (K ⊗ Δ[1] : SSet.{u}).obj U)
      have hx : π.app U (A.ι.app U x) = dv v U := congrArg (fun F => F.app U x) hAπ
      rw [hx, hc.fix]
  have := leftFibration_lifts_leftCylinder A.ι sq π hπ
  let csq : CommSq u sq.ι π ((π ▷ Δ[1]) ≫ c) := ⟨hsq⟩
  let H := csq.lift
  have hH₁ : sq.ι ≫ H = u := csq.fac_left
  have hH₂ : H ≫ π = (π ▷ Δ[1]) ≫ c := csq.fac_right
  have h1 : (endIncl C 1 ≫ H) ≫ π = SSet.const v := by
    rw [Category.assoc, hH₂]
    ext U x
    change c.app U ((π.app U x, (Δ[1] : SSet.{u}).map (U.unop.const ⦋0⦌ 0).op (vtx 1)) :
      (K ⊗ Δ[1] : SSet.{u}).obj U) = _
    exact hc.one _ _ (fun k => objEquiv_vtx_apply _ k)
  let ρ : C ⟶ (A : SSet.{u}) := ContrFiber.fibLift π _ _ h1
  have hρ : ρ ≫ A.ι = endIncl C 1 ≫ H := ContrFiber.fibLift_ι _ _ _ _
  have hAH : (A.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ A.ι := by
    rw [← hinr, Category.assoc, hH₁, hu₂]
  have h0 : endIncl C 0 ≫ H = 𝟙 C := by
    let j : C ⟶ C ⊗ ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
      lift (𝟙 C) (SSet.const ⟨vtx 0, by rw [horn_one_zero]; exact (stdSimplex.mem_face_iff _ _).2 (fun _ => Finset.mem_singleton.2 rfl)⟩)
    have hj : j ≫ (C ◁ Λ[1, 0].ι) = endIncl C 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst]; exact lift_fst _ _
      · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd]; rfl
    rw [← hj, ← hinl, Category.assoc, Category.assoc, hH₁, hu₁, lift_fst]
  refine ⟨ρ, H, ?_, h0, hρ.symm, hAH, hH₂⟩
  rw [← cancel_mono A.ι, Category.assoc, hρ, Category.id_comp]
  have hA1 : A.ι ≫ endIncl C 1 = endIncl (A : SSet.{u}) 1 ≫ (A.ι ▷ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [← Category.assoc, hA1, Category.assoc, hAH, ← Category.assoc]
  rw [endIncl, lift_fst, Category.id_comp]

end BaseContr

end StableAdams.SectionedFibrationClassification
