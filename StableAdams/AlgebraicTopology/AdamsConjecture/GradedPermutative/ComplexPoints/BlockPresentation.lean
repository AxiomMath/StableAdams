module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.ProjectionHomeomorph
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.BlockConcatenation
public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of a graded algebraic permutative category with split cone-block presentations

A `BlockPres P` presents each analytic point simplicial space `anSO (P.X n)` as a delivered degreewise
cone smash `coneSmash (f n)` (an empty family in rank zero), naturally and based. The realization
`Xr n = |P.X n (ℂ)^{an}| = Qk (anSO (P.X n))` then has realized finite k-products of blocks
(`realProd`, the canonical projection homeomorphism `canonHomeo` composed with the presentations):
every finite tuple of realized points with a constant factor is represented by one coend generator
(`exists_common`), and the realization of a simplicial map out of a block product acts on such a
tuple by the degreewise map (`opR_mk`). All realized structure maps are realizations of the actual
analytic point maps.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-! ### `KSpace` and `kify` agree -/

/-- The compactly generated product topology `KSpace Y` is the test-generated `kify Y`. -/
def kspaceKify (Y : Type) [TopologicalSpace Y] : KSpace Y ≃ₜ kify.{0} Y where
  toEquiv := Equiv.refl Y
  continuous_toFun := by
    have h := generatedBy_tests_eq_compactlyGenerated.{0} Y
    refine continuous_def.2 fun U hU => ?_
    have : @IsOpen Y (TopologicalSpace.generatedBy tests.{0} (Y := Y)) U := hU
    rw [h] at this
    exact this
  continuous_invFun := by
    have h := generatedBy_tests_eq_compactlyGenerated.{0} Y
    refine continuous_def.2 fun U hU => ?_
    have : @IsOpen Y (TopologicalSpace.compactlyGenerated.{0} Y) U := hU
    rw [← h] at this
    exact this

/-! ### Block presentations -/

/-- A natural based presentation of the analytic point simplicial spaces by delivered cone smashes. -/
structure BlockPres (P : GradedPermCat (Over SpecC)) where
  κ : ℕ → Type
  [finκ : ∀ n, Fintype (κ n)]
  U : ∀ n, κ n → Type
  A : ∀ n, κ n → Type
  [topU : ∀ n j, TopologicalSpace (U n j)]
  [topA : ∀ n j, TopologicalSpace (A n j)]
  [genU : ∀ n j, IsGeneratedBy tests.{0} (U n j)]
  [genA : ∀ n j, IsGeneratedBy tests.{0} (A n j)]
  [t2U : ∀ n j, T2Space (U n j)]
  [t2A : ∀ n j, T2Space (A n j)]
  f : ∀ n j, C(U n j, A n j)
  e : ∀ n, anSO (P.X n) ≅ StableAdams.SimplicialSpaceRealization.coneSmash (f n)
  e_pt : ∀ n, (e n).hom.app (op (SimplexCategory.mk 0)) (P.ptAn n (op (SimplexCategory.mk 0))) =
    StableAdams.SimplicialSpaceRealization.smashBase _ _

attribute [instance] BlockPres.finκ BlockPres.topU BlockPres.topA BlockPres.genU BlockPres.genA
  BlockPres.t2U BlockPres.t2A

namespace BlockPres

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P)

/-- The realization `|Xⁿ(ℂ)^{an}|`. -/
abbrev Xr (_ : BlockPres P) (n : ℕ) : Type := StableAdams.SimplicialSpaceRealization.Qk (anSO (P.X n))

/-- A coend generator. -/
def mkR {n : ℕ} (s : SimplexCategory) (x : P.XP n (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) : B.Xr n :=
  WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (P.X n)) s x t)

lemma mkR_surjective {n : ℕ} (a : B.Xr n) : ∃ s x t, B.mkR (n := n) s x t = a := by
  obtain ⟨s, x, t, h⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv a)
  refine ⟨s, x, t, ?_⟩
  show WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s x t) = a
  rw [h]; exact Equiv.symm_apply_apply _ _

/-- The realized presentation `|Xⁿ| ≃ₜ |⋀ C(f n)|`. -/
def qe (n : ℕ) : B.Xr n ≃ₜ StableAdams.SimplicialSpaceRealization.Qk (StableAdams.SimplicialSpaceRealization.coneSmash (B.f n)) :=
  kifyHomeomorph (StableAdams.SimplicialSpaceRealization.qIso (B.e n))

lemma e_inv_hom (n : ℕ) (s : SimplexCategory) (x : (anSO (P.X n)).obj (op s)) :
    (B.e n).inv.app (op s) ((B.e n).hom.app (op s) x) = x := by
  rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id_app]; rfl

lemma qe_symm_mk {n : ℕ} (s : SimplexCategory) (d : StableAdams.SimplicialSpaceRealization.DPt (U := B.U n) (A := B.A n) s)
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    (B.qe n).symm (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s d t)) =
      B.mkR s ((B.e n).inv.app (op s) d) t := rfl

lemma qe_mk {n : ℕ} (s : SimplexCategory) (x : P.XP n (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    B.qe n (B.mkR s x t) = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s ((B.e n).hom.app (op s) x) t) :=
  rfl

/-! ### Realized block products -/

variable {β : Type} [Fintype β] (r : β → ℕ) (K : Type) [TopologicalSpace K]

/-- The block product `K ×ₖ ∏ₖ_b ⋀ C(f (r b))`. -/
abbrev BP : SimplexCategoryᵒᵖ ⥤ TopCat.{0} :=
  StableAdams.SimplicialSpaceRealization.blockProd (fun b => B.f (r b)) K

/-- The realized block product: `|K ×ₖ ∏ₖ_b Z_b| ≃ₜ K ×ₖ ∏ₖ_b |X^{r b}|`, the canonical projection
homeomorphism followed by the presentations. -/
def realProd : StableAdams.SimplicialSpaceRealization.Qk (B.BP r K) ≃ₜ kify.{0} (K × ∀ b, B.Xr (r b)) :=
  (StableAdams.SimplicialSpaceRealization.canonHomeo (fun b => B.f (r b)) K).trans
    (kifyHomeomorph ((Homeomorph.refl K).prodCongr (Homeomorph.piCongrRight fun b => (B.qe (r b)).symm)))

variable {r K}

/-- The generator formula of the realized block product. -/
theorem realProd_mk (s : SimplexCategory) (w : StableAdams.SimplicialSpaceRealization.BPt (κ := fun b => B.κ (r b)) (U := fun b => B.U (r b))
    (A := fun b => B.A (r b)) K s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    B.realProd r K (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := B.BP r K) s w t)) =
      WithGeneratedByTopology.equiv.symm ((WithGeneratedByTopology.equiv w).1,
        fun b => B.mkR s ((B.e (r b)).inv.app (op s) ((WithGeneratedByTopology.equiv w).2 b)) t) := by
  rw [realProd, Homeomorph.trans_apply, StableAdams.SimplicialSpaceRealization.coe_canonHomeo]
  rfl

/-- The block-product point with constant coordinate `k` and coordinates `x`. -/
def bw (s : SimplexCategory) (k : K) (x : ∀ b, P.XP (r b) (op s)) :
    StableAdams.SimplicialSpaceRealization.BPt (κ := fun b => B.κ (r b)) (U := fun b => B.U (r b)) (A := fun b => B.A (r b)) K s :=
  WithGeneratedByTopology.equiv.symm (k, fun b => (B.e (r b)).hom.app (op s) (x b))

theorem realProd_symm_mk (s : SimplexCategory) (k : K) (x : ∀ b, P.XP (r b) (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    (B.realProd r K).symm (WithGeneratedByTopology.equiv.symm (k, fun b => B.mkR s (x b) t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := B.BP r K) s (B.bw s k x) t) := by
  rw [Homeomorph.symm_apply_eq, realProd_mk]
  congr 2
  funext b
  show _ = B.mkR s ((B.e (r b)).inv.app (op s) ((B.e (r b)).hom.app (op s) (x b))) t
  erw [B.e_inv_hom]

/-- Every finite tuple of realized
points, with a constant coordinate, is represented by one coend generator. -/
theorem exists_common (k : K) (a : ∀ b, B.Xr (r b)) :
    ∃ (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) (x : ∀ b, P.XP (r b) (op s)),
      ∀ b, a b = B.mkR s (x b) t := by
  set z := (B.realProd r K).symm (WithGeneratedByTopology.equiv.symm (k, a))
  obtain ⟨s, w, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv z)
  have hz' : z = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := B.BP r K) s w t) :=
    (Equiv.eq_symm_apply _).2 hz.symm
  have h := congrArg (B.realProd r K) hz'
  rw [Homeomorph.apply_symm_apply] at h
  erw [realProd_mk] at h
  have h2 := congrArg Prod.snd (WithGeneratedByTopology.equiv.symm.injective h)
  exact ⟨s, t, _, fun b => congrFun h2 b⟩

/-! ### Realizing natural degreewise operations -/

/-- The coordinates of a block-product point. -/
def bq {s : SimplexCategoryᵒᵖ} (w : (B.BP r K).obj s) :
    K × ∀ b, StableAdams.SimplicialSpaceRealization.DPt (U := B.U (r b)) (A := B.A (r b)) s.unop :=
  (WithGeneratedByTopology.equiv (X := tests.{0})
    (Y := K × ∀ b, StableAdams.SimplicialSpaceRealization.DPt (U := B.U (r b)) (A := B.A (r b)) s.unop)) w

lemma continuous_bq (s : SimplexCategoryᵒᵖ) : Continuous (B.bq (r := r) (K := K) (s := s)) :=
  WithGeneratedByTopology.continuous_equiv (X := tests.{0})

lemma bq_map {s s' : SimplexCategoryᵒᵖ} (θ : s ⟶ s') (w : (B.BP r K).obj s) :
    B.bq ((B.BP r K).map θ w) =
      ((B.bq w).1, fun b => (StableAdams.SimplicialSpaceRealization.coneSmash (B.f (r b))).map θ ((B.bq w).2 b)) := rfl

/-- The coordinate map of a block product in degree `s`, after the presentations. -/
def bcoord (s : SimplexCategoryᵒᵖ) : C((B.BP r K).obj s, K × ∀ b, P.XP (r b) s) :=
  ⟨fun w => ((B.bq w).1, fun b => (B.e (r b)).inv.app s ((B.bq w).2 b)),
    (continuous_fst.comp (B.continuous_bq s)).prodMk
      (continuous_pi fun b => ((B.e (r b)).inv.app s).hom.continuous.comp
        ((continuous_apply b).comp (continuous_snd.comp (B.continuous_bq s))))⟩

/-- The simplicial map out of a block product induced by a natural continuous degreewise operation. -/
def opMap (m : ℕ) (φ : ∀ s : SimplexCategory, C(K × (∀ b, P.XP (r b) (op s)), P.XP m (op s)))
    (nat : ∀ {s s' : SimplexCategory} (θ : s' ⟶ s) (k : K) (x : ∀ b, P.XP (r b) (op s)),
      φ s' (k, fun b => GradedPermCat.opAn θ.op (x b)) = GradedPermCat.opAn θ.op (φ s (k, x))) :
    B.BP r K ⟶ anSO (P.X m) where
  app s := TopCat.ofHom ((φ s.unop).comp (B.bcoord s))
  naturality s s' θ := by
    ext w
    have key : ∀ b (d : (StableAdams.SimplicialSpaceRealization.coneSmash (B.f (r b))).obj s),
        (B.e (r b)).inv.app s' ((StableAdams.SimplicialSpaceRealization.coneSmash (B.f (r b))).map θ d) =
          (anSO (P.X (r b))).map θ ((B.e (r b)).inv.app s d) := fun b d =>
      ConcreteCategory.congr_hom ((B.e (r b)).inv.naturality θ) d
    exact (congrArg (fun x => φ s'.unop ((B.bq w).1, x)) (funext fun b => key b _)).trans (nat θ.unop _ _)

/-- The realized operation `|K ×ₖ ∏ₖ Z_b| → |Xᵐ|` on a constant coordinate and realized points. -/
def opR {m : ℕ} (Φ : B.BP r K ⟶ anSO (P.X m)) (k : K) (a : ∀ b, B.Xr (r b)) : B.Xr m :=
  StableAdams.SimplicialSpaceRealization.kmap Φ ((B.realProd r K).symm (WithGeneratedByTopology.equiv.symm (k, a)))

theorem opR_mk {m : ℕ} (Φ : B.BP r K ⟶ anSO (P.X m)) (s : SimplexCategory) (k : K)
    (x : ∀ b, P.XP (r b) (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    B.opR Φ k (fun b => B.mkR s (x b) t) = B.mkR s (Φ.app (op s) (B.bw s k x)) t := by
  rw [opR, realProd_symm_mk]; rfl

theorem opMap_bw (m : ℕ) (φ : ∀ s : SimplexCategory, C(K × (∀ b, P.XP (r b) (op s)), P.XP m (op s))) nat
    (s : SimplexCategory) (k : K) (x : ∀ b, P.XP (r b) (op s)) :
    (B.opMap m φ nat).app (op s) (B.bw s k x) = φ s (k, x) := by
  show φ s ((B.bq (B.bw s k x)).1, fun b => (B.e (r b)).inv.app (op s) ((B.bq (B.bw s k x)).2 b)) = _
  simp only [bw, bq, Equiv.apply_symm_apply]
  congr 2
  funext b
  exact B.e_inv_hom _ _ _

theorem continuous_opR {m : ℕ} (Φ : B.BP r K ⟶ anSO (P.X m)) :
    Continuous fun p : kify.{0} (K × ∀ b, B.Xr (r b)) =>
      B.opR Φ (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2 := by
  have : (fun p : kify.{0} (K × ∀ b, B.Xr (r b)) =>
      B.opR Φ (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2) =
      fun p => StableAdams.SimplicialSpaceRealization.kmap Φ ((B.realProd r K).symm p) := by
    funext p; rw [opR]; congr 2
  rw [this]
  exact (StableAdams.SimplicialSpaceRealization.kmap Φ).continuous.comp (B.realProd r K).symm.continuous

/-! ### Constant targets -/

/-- The simplicial map to a constant space induced by a continuous degreewise operation invariant
under the operators. -/
def opMapc (Y : Type) [TopologicalSpace Y] (ψ : ∀ s : SimplexCategory, C(K × (∀ b, P.XP (r b) (op s)), Y))
    (nat : ∀ {s s' : SimplexCategory} (θ : s' ⟶ s) (k : K) (x : ∀ b, P.XP (r b) (op s)),
      ψ s' (k, fun b => GradedPermCat.opAn θ.op (x b)) = ψ s (k, x)) :
    B.BP r K ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of Y) where
  app s := TopCat.ofHom ((ψ s.unop).comp (B.bcoord s))
  naturality s s' θ := by
    ext w
    have key : ∀ b (d : (StableAdams.SimplicialSpaceRealization.coneSmash (B.f (r b))).obj s),
        (B.e (r b)).inv.app s' ((StableAdams.SimplicialSpaceRealization.coneSmash (B.f (r b))).map θ d) =
          (anSO (P.X (r b))).map θ ((B.e (r b)).inv.app s d) := fun b d =>
      ConcreteCategory.congr_hom ((B.e (r b)).inv.naturality θ) d
    exact (congrArg (fun x => ψ s'.unop ((B.bq w).1, x)) (funext fun b => key b _)).trans (nat θ.unop _ _)

/-- The realized constant-target operation. -/
def opRc {Y : Type} [TopologicalSpace Y] (Ψ : B.BP r K ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of Y))
    (k : K) (a : ∀ b, B.Xr (r b)) : Y :=
  StableAdams.SimplicialSpaceRealization.constHomeo (TopCat.of Y) (StableAdams.SimplicialSpaceRealization.map Ψ
    (WithGeneratedByTopology.equiv ((B.realProd r K).symm (WithGeneratedByTopology.equiv.symm (k, a)))))

theorem opRc_mk {Y : Type} [TopologicalSpace Y]
    (Ψ : B.BP r K ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of Y)) (s : SimplexCategory) (k : K)
    (x : ∀ b, P.XP (r b) (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    B.opRc Ψ k (fun b => B.mkR s (x b) t) = Ψ.app (op s) (B.bw s k x) := by
  rw [opRc, realProd_symm_mk]; rfl

theorem opMapc_bw (Y : Type) [TopologicalSpace Y] (ψ : ∀ s : SimplexCategory, C(K × (∀ b, P.XP (r b) (op s)), Y))
    nat (s : SimplexCategory) (k : K) (x : ∀ b, P.XP (r b) (op s)) :
    (B.opMapc Y ψ nat).app (op s) (B.bw s k x) = ψ s (k, x) := by
  show ψ s ((B.bq (B.bw s k x)).1, fun b => (B.e (r b)).inv.app (op s) ((B.bq (B.bw s k x)).2 b)) = _
  simp only [bw, bq, Equiv.apply_symm_apply]
  congr 2
  funext b
  exact B.e_inv_hom _ _ _

theorem continuous_opRc {Y : Type} [TopologicalSpace Y]
    (Ψ : B.BP r K ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of Y)) :
    Continuous fun p : kify.{0} (K × ∀ b, B.Xr (r b)) =>
      B.opRc Ψ (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2 := by
  have : (fun p : kify.{0} (K × ∀ b, B.Xr (r b)) =>
      B.opRc Ψ (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2) =
      fun p => StableAdams.SimplicialSpaceRealization.constHomeo (TopCat.of Y) (StableAdams.SimplicialSpaceRealization.map Ψ
        (WithGeneratedByTopology.equiv ((B.realProd r K).symm p))) := by
    funext p; rw [opRc]; congr 3
  rw [this]
  exact (StableAdams.SimplicialSpaceRealization.constHomeo (TopCat.of Y)).continuous.comp ((StableAdams.SimplicialSpaceRealization.map Ψ).continuous.comp
    (WithGeneratedByTopology.continuous_equiv.comp (B.realProd r K).symm.continuous))

end BlockPres

end

end StableAdams.AlgebraicPermutativeCategories
