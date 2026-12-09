module

public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.InverseTrackPrismLifting
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.CylinderLifting
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.EdgeInverse

@[expose] public section

/-!
# Right fibrations with contractible fibers lift every boundary

Let `q : E → B` be a right fibration over a quasicategory whose strict fibers lift every boundary to
the point. For a boundary problem `u : ∂Δ[k] → E` over `σ : Δ[k] → B` (`k ≥ 1`), contract the base by
`R(j, 0) = 0`, `R(j, 1) = j`; lift `σR` on `∂Δ[k] × Δ[1]` from the final face `u`
(right-endpoint cylinder lifting); fill the initial boundary in the fiber over `σ(0)`; the first
vertical track lies in that (Kan) fiber, so has an inverse with both triangles; relative
initial-inverse-track prism lifting extends over `Δ[k] × Δ[1]`, and its final face solves the
original problem. Hence `q` lifts every boundary, and so every monomorphism.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace ContrFiber

universe u

open SSet Staircase

variable (k : ℕ)

/-- **The contraction** `R : Δ[k] × Δ[1] → Δ[k]`, `R(j, 0) = 0`, `R(j, 1) = j`. -/
def contr0 : (Δ[k] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[k] where
  app U := ↾fun xt => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if (stdSimplex.objEquiv xt.2).toOrderHom i = 0 then 0 else (stdSimplex.objEquiv xt.1).toOrderHom i,
      fun a b hab => by
        dsimp only
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact Fin.zero_le _
        · exfalso
          have := (stdSimplex.objEquiv xt.2).toOrderHom.monotone hab
          rw [h2] at this
          exact h1 (le_antisymm this (Fin.zero_le _))
        · exact (stdSimplex.objEquiv xt.1).toOrderHom.monotone hab⟩)
  naturality U V θ := by
    ext xt
    rfl

lemma contr0_apply {U : SimplexCategoryᵒᵖ} (xt : ((Δ[k] : SSet.{u}) ⊗ Δ[1]).obj U) (i : Fin (U.unop.len + 1)) :
    (stdSimplex.objEquiv ((contr0 k).app U xt)).toOrderHom i =
      if (stdSimplex.objEquiv xt.2).toOrderHom i = 0 then 0 else (stdSimplex.objEquiv xt.1).toOrderHom i := rfl

/-- The final face `x ↦ (x, 1)`. -/
noncomputable def top1 : (Δ[k] : SSet.{u}) ⟶ (Δ[k] : SSet.{u}) ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.const 1 1 _))

/-- The initial face `x ↦ (x, 0)`. -/
noncomputable def bot0 : (Δ[k] : SSet.{u}) ⟶ (Δ[k] : SSet.{u}) ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.const 1 0 _))

lemma top1_contr0 : top1 k ≫ contr0.{u} k = 𝟙 _ := by
  ext U x
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change (if (1 : Fin 2) = 0 then 0 else (stdSimplex.objEquiv x).toOrderHom i) = (stdSimplex.objEquiv x).toOrderHom i
  rw [ite_eq_right (by decide)]

lemma bot0_contr0 : bot0 k ≫ contr0.{u} k = SSet.const (stdSimplex.const k 0 _) := by
  ext U x
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change (if (0 : Fin 2) = 0 then 0 else (stdSimplex.objEquiv x).toOrderHom i) = (0 : Fin (k + 1))
  rw [ite_eq_left rfl]

/-! ### Strict fibers -/

section Fiber

variable {E B : SSet.{u}} (q : E ⟶ B)

/-- **The strict fiber** of `q` over a vertex `b`. -/
def fib (b : B _⦋0⦌) : E.Subcomplex := (Subcomplex.range (yonedaEquiv.symm b : (Δ[0] : SSet.{u}) ⟶ B)).preimage q

lemma const_mem_range (b : B _⦋0⦌) {U : SimplexCategoryᵒᵖ} :
    B.map (U.unop.const _ 0).op b ∈ (Subcomplex.range (yonedaEquiv.symm b : (Δ[0] : SSet.{u}) ⟶ B)).obj U :=
  ⟨stdSimplex.objEquiv.symm (U.unop.const _ 0), rfl⟩

/-- Maps over a vertex factor through the strict fiber. -/
def fibLift {X : SSet.{u}} (b : B _⦋0⦌) (f : X ⟶ E) (hf : f ≫ q = SSet.const b) : X ⟶ (fib q b : SSet.{u}) :=
  Subcomplex.lift f (by
    rintro U _ ⟨x, rfl⟩
    refine ⟨stdSimplex.objEquiv.symm (U.unop.const _ 0), ?_⟩
    exact (congrArg (fun F => F.app U x) hf).symm)

@[reassoc (attr := simp)]
lemma fibLift_ι {X : SSet.{u}} (b : B _⦋0⦌) (f : X ⟶ E) (hf : f ≫ q = SSet.const b) :
    fibLift q b f hf ≫ (fib q b).ι = f := rfl

lemma fib_ι_q (b : B _⦋0⦌) : (fib q b).ι ≫ q = SSet.const b := by
  ext U x
  obtain ⟨s, hs⟩ := x.2
  change q.app U x.1 = B.map (U.unop.const _ 0).op b
  rw [← hs]
  change B.map (stdSimplex.objEquiv s).op b = _
  have e : stdSimplex.objEquiv s = U.unop.const _ 0 := by
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [e]

/-- **Fibers lift every boundary**: the hypothesis that each strict fiber lifts every boundary to the
point. -/
def FiberLiftsAt (b : B _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (u : (boundary.{u} n : SSet.{u}) ⟶ E), u ≫ q = SSet.const b →
    ∃ v : (Δ[n] : SSet.{u}) ⟶ E, (boundary n).ι ≫ v = u ∧ v ≫ q = SSet.const b

/-- Every strict fiber lifts every boundary to the point. -/
def FibersLiftBoundaries : Prop := ∀ b : B _⦋0⦌, FiberLiftsAt q b

open SSet.modelCategoryQuillen in
/-- **A strict fiber lifting every boundary is a Kan complex.** -/
theorem fib_kanComplex {b : B _⦋0⦌} (hF : FiberLiftsAt q b) : KanComplex (fib q b : SSet.{u}) := by
  have hI : (monomorphisms SSet.{u}).rlp (terminal.from (fib q b : SSet.{u})) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    constructor
    intro a t sq
    obtain ⟨v, hv₁, hv₂⟩ := hF n (a ≫ (fib q b).ι) (by rw [Category.assoc, fib_ι_q, comp_const])
    have hl : (boundary n).ι ≫ fibLift q b v hv₂ = a := by
      rw [← cancel_mono (fib q b).ι, Category.assoc, fibLift_ι, hv₁]
    exact ⟨⟨{ l := fibLift q b v hv₂, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩
  change HomotopicalAlgebra.Fibration _
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro X Y i hi
  exact hI i (J_le_monomorphisms _ hi)

end Fiber

/-! ### The boundary lift -/

section Lift

variable {E B : SSet.{u}} (q : E ⟶ B) {k}

/-- `∂Δ[k] × Δ[1] → Δ[k] × Δ[1]`. -/
noncomputable abbrev bdTimes : (boundary.{u} k : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[k] : SSet.{u}) ⊗ Δ[1] :=
  (boundary k).ι ▷ Δ[1]

lemma end₁_bdTimes : lift (𝟙 _) (RightCyl.end₁ (boundary.{u} k)) ≫ bdTimes =
    (boundary k).ι ≫ top1 k := by
  apply CartesianMonoidalCategory.hom_ext <;> rfl

/-- The initial face of `∂Δ[k] × Δ[1]`. -/
noncomputable def end₀ : (boundary.{u} k : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.const 1 0 _)

lemma end₀_bdTimes : lift (𝟙 _) (end₀.{u} (k := k)) ≫ bdTimes = (boundary k).ι ≫ bot0 k := by
  apply CartesianMonoidalCategory.hom_ext <;> rfl

/-- `side k → ∂Δ[k] × Δ[1]`. -/
noncomputable def sideMap : (side.{u} k : SSet.{u}) ⟶ (boundary.{u} k : SSet.{u}) ⊗ Δ[1] :=
  lift (Subcomplex.lift ((side k).ι ≫ fst _ _) (by rintro U _ ⟨z, rfl⟩; exact z.2.1)) ((side k).ι ≫ snd _ _)

lemma sideMap_bdTimes : sideMap.{u} (k := k) ≫ bdTimes = (side k).ι := by
  apply CartesianMonoidalCategory.hom_ext <;> rfl

/-- The pieces of `A = (Δ[k] × {0}) ∪ (∂Δ[k] × Δ[1])`. -/
lemma bottom_bicartSq : Subcomplex.BicartSq (layer.{u} k 0 ⊓ side k) (layer k 0) (side k) (bottomSide k) :=
  ⟨rfl, rfl⟩

lemma layer_contr0 : (layer.{u} k 0).ι ≫ contr0 k = SSet.const (stdSimplex.const k 0 _) := by
  ext U z
  apply stdSimplex.objEquiv.injective
  ext i : 3
  have hz := (mem_layer _ z.1).1 z.2
  have h0 : (stdSimplex.objEquiv z.1.2).toOrderHom i = 0 := by
    have := hz _ ((mem_vtx z.1 _).2 ⟨i, rfl⟩)
    exact this
  change (if (stdSimplex.objEquiv z.1.2).toOrderHom i = 0 then 0 else _) = (0 : Fin (k + 1))
  rw [ite_eq_left h0]

lemma trackEdge_contr0 : trackEdge.{u} k ≫ contr0 k = SSet.const (stdSimplex.const k 0 _) := by
  ext U x
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change (if _ = 0 then 0 else (0 : Fin (k + 1))) = (0 : Fin (k + 1))
  split_ifs <;> rfl

lemma map_const_eq {X Y : SSet.{u}} (σ : (Δ[k] : SSet.{u}) ⟶ X) :
    SSet.const (X := Y) (stdSimplex.const k 0 _) ≫ σ = SSet.const (σ.app _ (stdSimplex.const k 0 (op ⦋0⦌))) :=
  SSet.const_comp _ _

variable (hq : rightFibrations q) [Quasicategory B] (hF : FibersLiftBoundaries q)

include hq in
/-- **The boundary lift** for `k ≥ 1`; only the fiber over the initial vertex `σ(0)` is used. -/
theorem boundary_lift_pos (hk : 1 ≤ k) (u : (boundary.{u} k : SSet.{u}) ⟶ E) (σ : (Δ[k] : SSet.{u}) ⟶ B)
    (hF : FiberLiftsAt q (σ.app _ (stdSimplex.const k 0 (op ⦋0⦌))))
    (hu : u ≫ q = (boundary k).ι ≫ σ) : ∃ v : (Δ[k] : SSet.{u}) ⟶ E, (boundary k).ι ≫ v = u ∧ v ≫ q = σ := by
  have : InnerFibration q := ⟨rightFibrations_closure.2.2.1 _ hq⟩
  let H : (boundary.{u} k : SSet.{u}) ⊗ Δ[1] ⟶ B := bdTimes ≫ contr0 k ≫ σ
  obtain ⟨Ht, hHt₁, hHt₂⟩ := RightCyl.rightEndpoint_lift (boundary k) q hq H u (by
    rw [hu, ← Category.assoc, end₁_bdTimes, Category.assoc, ← Category.assoc (top1 k), top1_contr0,
      Category.id_comp])
  let b : B _⦋0⦌ := σ.app _ (stdSimplex.const k 0 (op ⦋0⦌))
  have hτ₀ : (lift (𝟙 _) end₀ ≫ Ht) ≫ q = SSet.const b := by
    rw [Category.assoc, hHt₁, ← Category.assoc, end₀_bdTimes, Category.assoc, ← Category.assoc (bot0 k),
      bot0_contr0, map_const_eq, comp_const]
  obtain ⟨τ, hτ₁, hτ₂⟩ := hF k _ hτ₀
  -- the map on `A`
  let hL : (layer.{u} k 0 : SSet.{u}) ⟶ E := (layer k 0).ι ≫ fst _ _ ≫ τ
  let hS : (side.{u} k : SSet.{u}) ⟶ E := sideMap ≫ Ht
  have agree : Subcomplex.homOfLE (bottom_bicartSq (k := k)).le₁₂ ≫ hL =
      Subcomplex.homOfLE (bottom_bicartSq (k := k)).le₁₃ ≫ hS := by
    ext U z
    have hz := (mem_layer _ z.1).1 z.2.1
    have ht : z.1.2 = (end₀.{u} (k := k)).app U ⟨z.1.1, z.2.2.1⟩ := by
      apply stdSimplex.objEquiv.injective
      ext i : 3
      exact hz _ ((mem_vtx z.1 _).2 ⟨i, rfl⟩)
    have e := congrArg (fun F => F.app U (⟨z.1.1, z.2.2.1⟩ : (boundary.{u} k : SSet.{u}).obj U)) hτ₁
    change τ.app U z.1.1 = Ht.app U (⟨z.1.1, z.2.2.1⟩, z.1.2)
    rw [ht]
    exact e
  let h : (bottomSide.{u} k : SSet.{u}) ⟶ E := (bottom_bicartSq (k := k)).isPushout.desc hL hS agree
  have hhL : Subcomplex.homOfLE (bottom_bicartSq (k := k)).le₂₄ ≫ h = hL := (bottom_bicartSq (k := k)).isPushout.inl_desc _ _ _
  have hhS : Subcomplex.homOfLE (bottom_bicartSq (k := k)).le₃₄ ≫ h = hS := (bottom_bicartSq (k := k)).isPushout.inr_desc _ _ _
  have hh : h ≫ q = (bottomSide k).ι ≫ contr0 k ≫ σ := by
    refine (bottom_bicartSq (k := k)).isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hhL]
      change (layer k 0).ι ≫ fst _ _ ≫ τ ≫ q = (layer k 0).ι ≫ contr0 k ≫ σ
      rw [hτ₂, comp_const, comp_const, ← Category.assoc, layer_contr0, map_const_eq]
    · rw [← Category.assoc, hhS]
      change sideMap ≫ Ht ≫ q = (side k).ι ≫ contr0 k ≫ σ
      rw [hHt₁, ← sideMap_bdTimes, Category.assoc]
  -- the track lies in the fiber over `σ(0)`
  have htr : (trackLift hk ≫ h) ≫ q = SSet.const b := by
    rw [Category.assoc, hh, ← Category.assoc, ← Category.assoc]
    change (trackEdge k ≫ contr0 k) ≫ σ = _
    rw [trackEdge_contr0, map_const_eq]
  have := fib_kanComplex q hF
  obtain ⟨g, α, β, hα₂, hα₀, hα₁, hβ₂, hβ₀, hβ₁⟩ := kanComplex_edge_inverse (fibLift q b _ htr)
  obtain ⟨l, hl₁, hl₂⟩ := prism_lift q hk (contr0 k ≫ σ) h hh (g ≫ (fib q b).ι) (α ≫ (fib q b).ι) (β ≫ (fib q b).ι)
    (by rw [← Category.assoc, hα₂, fibLift_ι]) (by rw [← Category.assoc, hα₀])
    (by rw [← Category.assoc, hα₁, Category.assoc, Category.assoc, fibLift_ι])
    (by rw [← Category.assoc, hβ₂]) (by rw [← Category.assoc, hβ₀, fibLift_ι])
    (by rw [← Category.assoc, hβ₁, Category.assoc, Category.assoc, fibLift_ι])
  refine ⟨top1 k ≫ l, ?_, ?_⟩
  · let ts : (boundary.{u} k : SSet.{u}) ⟶ (side.{u} k : SSet.{u}) :=
      Subcomplex.lift ((boundary k).ι ≫ top1 k) (by
        rintro U _ ⟨x, rfl⟩
        exact ⟨x.2, trivial⟩)
    have e1 : (boundary k).ι ≫ top1 k = ts ≫ (side k).ι := rfl
    have e2 : ts ≫ sideMap = lift (𝟙 _) (RightCyl.end₁ (boundary.{u} k)) := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    calc (boundary k).ι ≫ top1 k ≫ l = ts ≫ Subcomplex.homOfLE (bottom_bicartSq (k := k)).le₃₄ ≫
          (bottomSide k).ι ≫ l := by rw [← Category.assoc, e1]; rfl
      _ = ts ≫ sideMap ≫ Ht := by rw [hl₁, hhS]
      _ = u := by rw [← Category.assoc, e2, hHt₂]
  · rw [Category.assoc, hl₂, ← Category.assoc, top1_contr0, Category.id_comp]

lemma eq_const_of_stdSimplex_zero {X : SSet.{u}} (σ : (Δ[0] : SSet.{u}) ⟶ X) :
    σ = SSet.const (σ.app _ (stdSimplex.const 0 0 (op ⦋0⦌))) := by
  ext U x
  have hx : x = (Δ[0] : SSet.{u}).map (U.unop.const ⦋0⦌ 0).op (stdSimplex.const 0 0 (op ⦋0⦌)) := by
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [hx]
  exact NatTrans.naturality_apply σ (U.unop.const ⦋0⦌ 0).op (stdSimplex.const 0 0 (op ⦋0⦌))

end Lift

/-! ### Fibers as pullbacks, and reversal -/

section Op

variable {E B : SSet.{u}} (q : E ⟶ B)

lemma comp_yonedaEquiv_symm {X : SSet.{u}} (g : X ⟶ Δ[0]) (b : B _⦋0⦌) :
    g ≫ (yonedaEquiv.symm b : (Δ[0] : SSet.{u}) ⟶ B) = SSet.const b := by
  rw [eq_const_of_stdSimplex_zero (yonedaEquiv.symm b : (Δ[0] : SSet.{u}) ⟶ B), comp_const]
  congr 1
  change B.map (stdSimplex.objEquiv (stdSimplex.const 0 0 (op ⦋0⦌))).op b = b
  have e : stdSimplex.objEquiv.{u} (stdSimplex.const 0 0 (op ⦋0⦌)) = 𝟙 ⦋0⦌ := by
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [e, op_id, Functor.map_id_apply]

/-- The map to the point. -/
def toPt0 (X : SSet.{u}) : X ⟶ Δ[0] := SSet.const (stdSimplex.const 0 0 (op ⦋0⦌))

lemma fib_isPullback (b : B _⦋0⦌) :
    IsPullback (fib q b).ι (toPt0 _) q (yonedaEquiv.symm b : (Δ[0] : SSet.{u}) ⟶ B) := by
  have w : (fib q b).ι ≫ q = toPt0 _ ≫ (yonedaEquiv.symm b : (Δ[0] : SSet.{u}) ⟶ B) := by
    rw [fib_ι_q, comp_yonedaEquiv_symm]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => fibLift q b s.fst (by rw [s.condition, comp_yonedaEquiv_symm])) (fun _ => rfl) (fun s => ?_)
    (fun s m h₁ _ => ?_))
  · ext
  · rw [← cancel_mono (fib q b).ι, fibLift_ι]
    exact h₁

end Op

/-! ### Both one-sided versions -/

end ContrFiber

end StableAdams.SectionedFibrationClassification
