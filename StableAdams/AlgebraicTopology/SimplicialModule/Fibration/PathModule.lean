module

public import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.MappingModule
public import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.Relative
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Surjection
import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The based path fibration of a simplicial module

For a simplicial `R`-module `N`, with `PN = Map(Δ[1], N)` (`mapMod`):

* `ev N j : PN ⟶ N`, evaluation at the vertex `j` of `Δ[1]`;
* `P0 N = ker (ev N 0)`, the paths starting at `0`, and `pq N : P0 N ⟶ N` the evaluation at `1`;
  its kernel is the loop module `ΩN = ker₂ (ev 0) (ev 1)`;
* **`loopRelMapIso`**: `U (ΩN) ≅ RelMap N 0` (paths vanishing on `∂Δ[1]`), hence
  `π_k(U ΩN)` is trivial when `H_j(N) = 0` for `j ≤ k + 1` (`subsingleton_π_loop`);
* **`subsingleton_NH_P0`**: `U (P0 N)` is contractible (the homotopy `λ ↦ λ(min(-, t))`), so its
  normalized homology vanishes in positive degrees.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### Evaluation at the vertices -/

section Eval

/-- The identity `r`-simplex of `Δ[r]`. -/
abbrev idS (r : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.obj r.unop).obj r :=
  SSet.stdSimplex.objEquiv.symm (𝟙 r.unop)

/-- The constant `r`-simplex of `Δ[1]` at the vertex `j`. -/
abbrev cst (r : SimplexCategoryᵒᵖ) (j : Fin 2) : (Δ[1] : SSet.{u}).obj r :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const r.unop ⦋1⦌ j)

variable {R : Type u} [Ring R] (N : SimplicialObject (ModuleCat.{u} R))

/-- The path module `Map(Δ[1], N)`. -/
abbrev PN : SimplicialObject (ModuleCat.{u} R) := BKCompleteness.mapMod Δ[1] N

/-- Evaluation of a family at `(id, j)`. -/
def evL (r : SimplexCategoryᵒᵖ) (j : Fin 2) : (PN N).obj r →ₗ[R] N.obj r where
  toFun g := g.1 r (idS r, cst r j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma map_idS {r m : SimplexCategoryᵒᵖ} (θ : r ⟶ m) :
    (SSet.stdSimplex.obj r.unop).map θ (idS r) = SSet.stdSimplex.objEquiv.symm θ.unop := by
  apply SSet.stdSimplex.objEquiv.injective
  simp [SSet.stdSimplex.map_objEquiv_symm]

lemma map_idS' {r m : SimplexCategoryᵒᵖ} (θ : r ⟶ m) :
    (SSet.stdSimplex.map θ.unop).app m (idS m) = SSet.stdSimplex.objEquiv.symm θ.unop := by
  apply SSet.stdSimplex.objEquiv.injective
  simp [← SSet.stdSimplex.objEquiv_symm_comp]

lemma map_cst {r m : SimplexCategoryᵒᵖ} (θ : r ⟶ m) (j : Fin 2) :
    (Δ[1] : SSet.{u}).map θ (cst r j) = cst m j := by
  apply SSet.stdSimplex.objEquiv.injective
  rw [SSet.stdSimplex.map_objEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

lemma family_map_eq (r : SimplexCategoryᵒᵖ) (g : (PN N).obj r) {m : SimplexCategoryᵒᵖ}
    (θ : r ⟶ m) (j : Fin 2) :
    g.1 m (SSet.stdSimplex.objEquiv.symm θ.unop, cst m j) =
      (N.map θ).hom (g.1 r (idS r, cst r j)) := by
  have hp : (SSet.stdSimplex.obj r.unop ⊗ Δ[1]).map θ (idS r, cst r j) =
      (SSet.stdSimplex.objEquiv.symm θ.unop, cst m j) := by
    refine Prod.ext ?_ ?_
    · exact map_idS θ
    · exact map_cst θ j
  refine Eq.trans ?_ (g.2 θ (idS r, cst r j))
  exact congrArg (g.1 m) hp.symm

/-- **Evaluation at the vertex `j`**, `PN ⟶ N`. -/
def ev (j : Fin 2) : PN N ⟶ N where
  app r := ModuleCat.ofHom (evL N r j)
  naturality r r' θ := by
    ext g
    change g.1 r' ((SSet.stdSimplex.map θ.unop).app r' (idS r'), cst r' j) =
      (N.map θ).hom (g.1 r (idS r, cst r j))
    rw [map_idS']
    exact family_map_eq N r g θ j

@[simp] lemma ev_app (j : Fin 2) (r : SimplexCategoryᵒᵖ) (g : (PN N).obj r) :
    ((ev N j).app r).hom g = g.1 r (idS r, cst r j) := rfl

/-- The paths starting at `0`. -/
abbrev P0 : SimplicialObject (ModuleCat.{u} R) := kerObj (ev N 0)

/-- **The based path fibration** `P0 N ⟶ N`, evaluation at `1`. -/
abbrev pq : P0 N ⟶ N := kerι (ev N 0) ≫ ev N 1

/-- The loop module `ΩN`. -/
abbrev ΩN : SimplicialObject (ModuleCat.{u} R) := kerObj (pq N)

end Eval

/-! ### Loops are the relative mapping space -/

section Loop

variable {R : Type u} [Ring R] (N : SimplicialObject (ModuleCat.{u} R))

lemma cst_mem_boundary (r : SimplexCategoryᵒᵖ) (j : Fin 2) :
    cst r j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj r := by
  intro hs
  fin_cases j
  · obtain ⟨k, hk⟩ := hs 1
    have : (0 : Fin 2) = 1 := hk
    exact absurd this (by decide)
  · obtain ⟨k, hk⟩ := hs 0
    have : (1 : Fin 2) = 0 := hk
    exact absurd this (by decide)

lemma eq_cst_of_mem_boundary {r : SimplexCategoryᵒᵖ} (β : (Δ[1] : SSet.{u}).obj r)
    (hβ : β ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj r) : ∃ j, β = cst r j := by
  induction r using Opposite.rec with
  | op r =>
  obtain ⟨m⟩ := r
  have hns : ¬ Function.Surjective (stdSimplex.asOrderHom β) := hβ
  by_cases h0 : ∀ i, β i = 0
  · refine ⟨0, SSet.stdSimplex.ext _ _ fun i => h0 i⟩
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    refine ⟨1, SSet.stdSimplex.ext _ _ fun k => ?_⟩
    show β k = 1
    by_contra hk
    have two : ∀ x : Fin 2, x ≠ 1 → x = 0 := by decide
    have two' : ∀ x : Fin 2, x ≠ 0 → x = 1 := by decide
    have hk0 : β k = 0 := two _ hk
    have hi1 : β i = 1 := two' _ hi
    apply hns
    intro t
    fin_cases t
    · exact ⟨k, hk0⟩
    · exact ⟨i, hi1⟩

/-- A family at `(x, j)` is the pullback of its value at `(id, j)`. -/
lemma family_at_cst (r : SimplexCategoryᵒᵖ) (g : (PN N).obj r) {m : SimplexCategoryᵒᵖ}
    (x : (SSet.stdSimplex.obj r.unop).obj m) (j : Fin 2) :
    g.1 m (x, cst m j) = (N.map (SSet.stdSimplex.objEquiv x).op).hom (g.1 r (idS r, cst r j)) := by
  have key := g.2 (SSet.stdSimplex.objEquiv x).op (idS r, cst r j)
  refine Eq.trans ?_ key
  refine congrArg (g.1 m) ?_
  refine Prod.ext ?_ ?_
  · exact ((map_idS _).trans (SSet.stdSimplex.objEquiv.symm_apply_apply x)).symm
  · exact (map_cst _ j).symm

/-- The vertex evaluations of a loop vanish on all of `Δ[r] ⊗ ∂Δ[1]`. -/
lemma loop_vanish (r : SimplexCategoryᵒᵖ) (g : (PN N).obj r) (h0 : g.1 r (idS r, cst r 0) = 0)
    (h1 : g.1 r (idS r, cst r 1) = 0) {m : SimplexCategoryᵒᵖ}
    (x : (SSet.stdSimplex.obj r.unop).obj m) (β : (Δ[1] : SSet.{u}).obj m)
    (hβ : β ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m) : g.1 m (x, β) = 0 := by
  obtain ⟨j, rfl⟩ := eq_cst_of_mem_boundary β hβ
  have key := g.2 (SSet.stdSimplex.objEquiv x).op (idS r, cst r j)
  have hpt : g.1 m (x, cst m j) = g.1 m ((SSet.stdSimplex.obj r.unop ⊗ Δ[1]).map
      (SSet.stdSimplex.objEquiv x).op (idS r, cst r j)) := by
    refine congrArg (g.1 m) ?_
    refine Prod.ext ?_ ?_
    · exact ((map_idS _).trans (SSet.stdSimplex.objEquiv.symm_apply_apply x)).symm
    · exact (map_cst _ j).symm
  refine hpt.trans (key.trans ?_)
  fin_cases j
  · change (N.map _).hom (g.1 r (idS r, cst r 0)) = 0
    rw [h0, map_zero]
  · change (N.map _).hom (g.1 r (idS r, cst r 1)) = 0
    rw [h1, map_zero]

/-- **Loops are the relative mapping space**: `U (ΩN) ≅ RelMap N 0`. -/
def loopRelMapIso : UM (ΩN N) ≅ RelMap N 0 where
  hom :=
    { app r := TypeCat.ofHom fun x => ⟨homSubToHom x.1.1, by
        change SSet.stdSimplex.obj r.unop ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫
          homSubToHom x.1.1 = SSet.const (zeroV N)
        ext m ⟨y, β, hβ⟩
        change x.1.1.1 m (y, β) = (N.map _).hom 0
        rw [map_zero]
        exact loop_vanish N r x.1.1 x.1.2 x.2 y β hβ⟩
      naturality _ _ _ := rfl }
  inv :=
    { app r := TypeCat.ofHom fun y => ⟨⟨homToHomSub y.1, by
        have := congrArg (fun f => f.app r (idS r, ⟨cst r 0, cst_mem_boundary r 0⟩)) y.2
        change (y.1 : _ ⟶ UM N).app r (idS r, cst r 0) = (N.map _).hom 0 at this
        rw [map_zero] at this
        exact this⟩, by
        have := congrArg (fun f => f.app r (idS r, ⟨cst r 1, cst_mem_boundary r 1⟩)) y.2
        change (y.1 : _ ⟶ UM N).app r (idS r, cst r 1) = (N.map _).hom 0 at this
        rw [map_zero] at this
        exact this⟩
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem subsingleton_π_loop (k : ℕ) (hN : ∀ j ≤ k + 1, Subsingleton ((moore N).homology j))
    (v : (UM (ΩN N)) _⦋0⦌) : Subsingleton (StableAdams.GammaSpaceHomotopyTheory.KanCx.π (UM (ΩN N)) k v) := by
  let _ := kanComplex_relMap (N := N) (s := 0)
  have h := subsingleton_π_relMap (N := N) (s := 0) k (fun j hj => hN j (by omega))
    ((loopRelMapIso N).hom.app _ v)
  exact (BKCompleteness.mapπ_bijective_of_iso (loopRelMapIso N) k v).1.subsingleton

end Loop

/-! ### The point -/

section Point

instance hasDimensionLT_stdSimplex_zero : (Δ[0] : SSet.{u}).HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    ext x
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    rw [degenerate_eq_iUnion_range_σ]
    refine Set.mem_iUnion.2 ⟨0,
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) : (Δ[0] : SSet.{u}) _⦋k⦌), ?_⟩
    apply stdSimplex.objEquiv.injective
    exact SimplexCategory.eq_const_to_zero _ |>.trans (SimplexCategory.eq_const_to_zero _).symm

lemma subsingleton_NH_stdSimplex_zero (R : Type u) [CommRing R] (b : ℕ) (hb : 1 ≤ b) :
    Subsingleton (NH R b (Δ[0] : SSet.{u})) := by
  have hZ : IsZero (((Δ[0] : SSet.{u}).normalizedChainComplex (ModuleCat.of R R)).X b) :=
    (Δ[0] : SSet.{u}).isZero_normalizedChainComplex_X_of_hasDimensionLT _ b 1 hb
  exact ModuleCat.subsingleton_of_isZero
    (ShortComplex.isZero_homology_of_isZero_X₂ _ hZ)

/-- A constant map induces zero on positive-degree normalized homology. -/
lemma nH_const_eq_zero (R : Type u) [CommRing R] (b : ℕ) (hb : 1 ≤ b) {Z W : SSet.{u}}
    (w : W _⦋0⦌) : nH R b (SSet.const w : Z ⟶ W) = 0 := by
  have : (SSet.const w : Z ⟶ W) =
      stdSimplex.isTerminalObj₀.from Z ≫ (SSet.yonedaEquiv.symm w : Δ[0] ⟶ W) := by
    ext n z
    change W.map (n.unop.const _ 0).op w =
      (SSet.yonedaEquiv.symm w).app n ((stdSimplex.isTerminalObj₀.from Z).app n z)
    rw [SSet.yonedaEquiv_symm_app, SimplexCategory.eq_const_to_zero (stdSimplex.objEquiv _)]
  have hs := subsingleton_NH_stdSimplex_zero R b hb
  have hB : IsZero (NH R b (Δ[0] : SSet.{u})) := ModuleCat.isZero_of_subsingleton _
  rw [this, nH_comp, hB.eq_of_tgt (nH R b _) 0, Limits.zero_comp]

end Point

/-! ### The based paths are contractible -/

section Contract

/-- `min : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
def minS : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app m := TypeCat.ofHom fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => min ((stdSimplex.objEquiv x.1).toOrderHom i) ((stdSimplex.objEquiv x.2).toOrderHom i),
      fun _ _ h => min_le_min ((stdSimplex.objEquiv x.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

variable {R : Type u} [Ring R] (N : SimplicialObject (ModuleCat.{u} R))

/-- The reparametrization `(α, β) ↦ (α, min(β, t ∘ α))` of `Δ[r] ⊗ Δ[1]`. -/
def reparam {r : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj r) :
    SSet.stdSimplex.obj r.unop ⊗ Δ[1] ⟶ SSet.stdSimplex.obj r.unop ⊗ Δ[1] :=
  lift (fst _ _) (lift (snd _ _) (fst _ _ ≫ SSet.yonedaEquiv.symm t) ≫ minS)

lemma objEquiv_minS {m : SimplexCategoryᵒᵖ} (x y : (Δ[1] : SSet.{u}).obj m)
    (i : Fin (m.unop.len + 1)) : (stdSimplex.objEquiv (minS.app m (x, y))).toOrderHom i =
      min ((stdSimplex.objEquiv x).toOrderHom i) ((stdSimplex.objEquiv y).toOrderHom i) := rfl

lemma minS_cst_zero {m : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj m) :
    minS.app m (cst m 0, x) = cst m 0 := by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact min_eq_left (Fin.zero_le _)

lemma minS_cst_one {m : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj m) :
    minS.app m (x, cst m 1) = x := by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact min_eq_left (Fin.le_last _)

lemma minS_zero {m : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj m) :
    minS.app m (x, cst m 0) = cst m 0 := by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact min_eq_right (Fin.zero_le _)

/-- The contraction `(λ, t) ↦ λ ∘ reparam t` on `U (P0 N)`. -/
def contrH : UM (P0 N) ⊗ Δ[1] ⟶ UM (P0 N) where
  app r := TypeCat.ofHom fun x => ⟨homSubPre (reparam x.2) N x.1.1, by
    change x.1.1.1 r (idS r, minS.app r (cst r 0, _)) = 0
    rw [minS_cst_zero]
    exact x.1.2⟩
  naturality r r' θ := by
    ext x
    apply Subtype.ext
    apply Subtype.ext
    rfl

lemma contrH_zero : ι₀ ≫ contrH N = SSet.const (zeroV (P0 N)) := by
  ext r x
  apply Subtype.ext
  apply Subtype.ext
  funext m y
  change x.1.1 m (y.1, minS.app m (y.2, (SSet.yonedaEquiv.symm (cst r 0)).app m y.1)) = 0
  have hc : (SSet.yonedaEquiv.symm (cst r 0)).app m y.1 = cst m 0 := by
    rw [SSet.yonedaEquiv_symm_app]
    exact map_cst _ 0
  rw [hc, minS_zero, family_at_cst]
  change (N.map _).hom (x.1.1 r (idS r, cst r 0)) = 0
  rw [show x.1.1 r (idS r, cst r 0) = 0 from x.2, map_zero]

lemma contrH_one : ι₁ ≫ contrH N = 𝟙 _ := by
  ext r x
  apply Subtype.ext
  apply Subtype.ext
  funext m y
  change x.1.1 m (y.1, minS.app m (y.2, (SSet.yonedaEquiv.symm (cst r 1)).app m y.1)) = x.1.1 m y
  have hc : (SSet.yonedaEquiv.symm (cst r 1)).app m y.1 = cst m 1 := by
    rw [SSet.yonedaEquiv_symm_app]
    exact map_cst _ 1
  rw [hc, minS_cst_one]
  rfl

/-- **The based paths are contractible**: `H_b(U (P0 N)) = 0` for `b ≥ 1`. -/
theorem subsingleton_NH_P0 (R' : Type u) [CommRing R'] (N' : SimplicialObject (ModuleCat.{u} R'))
    (b : ℕ) (hb : 1 ≤ b) : Subsingleton (NH R' b (UM (P0 N'))) := by
  have h := mkHomotopy_aux (R := R') (contrH N') (contrH_zero N') (contrH_one N') b
  rw [nH_const_eq_zero R' b hb, nH_id] at h
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := by
    have := congrArg (fun f => f.hom x) h
    simpa using this.symm
  have hy : y = 0 := by
    have := congrArg (fun f => f.hom y) h
    simpa using this.symm
  rw [hx, hy]

end Contract

/-! ### The cone construction: the based path fibration is surjective -/

section Cone

/-- `(α, β) ↦ (i ↦ 0 if β i = 0, else α i + 1)`, the cone `Δ[n] ⊗ Δ[1] ⟶ Δ[n+1]`. -/
def coneHom {n : ℕ} {m : SimplexCategory} (α : m ⟶ ⦋n⦌) (β : m ⟶ ⦋1⦌) : m ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if β.toOrderHom i = 0 then 0 else (α.toOrderHom i).succ,
    fun i j hij => by
      have hβ := β.toOrderHom.monotone hij
      by_cases hi : β.toOrderHom i = 0
      · simp only [hi, ↓reduceIte]
        exact Fin.zero_le _
      · have hj : β.toOrderHom j ≠ 0 := fun h => hi (le_antisymm (h ▸ hβ) (Fin.zero_le _))
        simp only [hi, hj, ↓reduceIte, Fin.succ_le_succ_iff]
        exact α.toOrderHom.monotone hij⟩

lemma comp_coneHom {n : ℕ} {m m' : SimplexCategory} (θ : m' ⟶ m) (α : m ⟶ ⦋n⦌) (β : m ⟶ ⦋1⦌) :
    θ ≫ coneHom α β = coneHom (θ ≫ α) (θ ≫ β) := rfl

lemma coneHom_zero (n : ℕ) :
    coneHom (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) = SimplexCategory.const ⦋n⦌ ⦋n + 1⦌ 0 := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; rfl

lemma coneHom_one (n : ℕ) :
    coneHom (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) = SimplexCategory.δ 0 := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change (if (1 : Fin 2) = 0 then 0 else i.succ) = Fin.succAbove 0 i
  simp

variable {R : Type u} [Ring R] (N : SimplicialObject (ModuleCat.{u} R))

/-- The path `λ(α, β) = (cone α β)^* ν` of an `(n+1)`-simplex `ν`. -/
def conePath {n : ℕ} (ν : N _⦋n + 1⦌) : (PN N).obj (op ⦋n⦌) :=
  ⟨fun m x => (N.map (coneHom (SSet.stdSimplex.objEquiv x.1) (SSet.stdSimplex.objEquiv x.2)).op).hom ν,
    fun m m' θ x => by
      change (N.map (coneHom (θ.unop ≫ SSet.stdSimplex.objEquiv x.1)
        (θ.unop ≫ SSet.stdSimplex.objEquiv x.2)).op).hom ν = _
      rw [← comp_coneHom, op_comp, Functor.map_comp]
      rfl⟩

lemma conePath_ev0 {n : ℕ} (ν : N _⦋n + 1⦌) :
    ((ev N 0).app _).hom (conePath N ν) =
      (N.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).hom
        ((N.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op).hom ν) := by
  change (N.map (coneHom (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0)).op).hom ν = _
  rw [coneHom_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    SimplexCategory.const_comp]
  rfl

lemma conePath_ev1 {n : ℕ} (ν : N _⦋n + 1⦌) :
    ((ev N 1).app _).hom (conePath N ν) = (N.δ 0).hom ν := by
  change (N.map (coneHom (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1)).op).hom ν = _
  rw [coneHom_one]
  rfl

/-- `ρ : [n+1] ⟶ [1]`, `0 ↦ 0`, `i > 0 ↦ 1`. -/
def rhoHom (n : ℕ) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then 0 else 1, fun i j hij => by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact Fin.zero_le _
    · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij) (Fin.zero_le _))
      simp [hi, hj]⟩

lemma map_comp_apply' {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (x : N.obj (op c)) :
    (N.map f.op).hom ((N.map g.op).hom x) = (N.map (f ≫ g).op).hom x := by
  rw [op_comp, Functor.map_comp]; rfl

end Cone

section ConeSurj

/-- **The based path fibration is surjective** in every degree when `N` is connected. -/
theorem pq_surjective {R : Type u} [CommRing R] (N : SimplicialObject (ModuleCat.{u} R))
    (hN : Subsingleton ((moore N).homology 0)) (r : SimplexCategoryᵒᵖ) :
    Function.Surjective ((pq N).app r).hom := by
  induction r using Opposite.rec with
  | op r =>
  obtain ⟨n⟩ := r
  intro n₀
  let v : N _⦋0⦌ := (N.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op).hom n₀
  obtain ⟨κ, hκ₁, hκ₀⟩ := (StableRange.subsingleton_homology_zero_iff (G := N)).1 hN v
  let κ' : N _⦋1⦌ := (N.σ 0).hom v - κ
  let ν : N _⦋n + 1⦌ := (N.σ 0).hom n₀ - (N.map (rhoHom n).op).hom κ'
  have hδ1 : (N.δ 1).hom κ' = v := by
    change (N.δ 1).hom ((N.σ 0).hom v - κ) = v
    rw [map_sub, hκ₁, sub_zero]
    exact SSet.δ_comp_σ_succ_apply (S := UM N) 0 v
  have hδ0 : (N.δ 0).hom κ' = 0 := by
    change (N.δ 0).hom ((N.σ 0).hom v - κ) = 0
    rw [map_sub, hκ₀]
    have : (N.δ 0).hom ((N.σ 0).hom v) = v := SSet.δ_comp_σ_self_apply (S := UM N) 0 v
    rw [this, sub_self]
  have hv0 : (N.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op).hom ν = 0 := by
    change (N.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op).hom
      ((N.σ 0).hom n₀ - (N.map (rhoHom n).op).hom κ') = 0
    rw [map_sub]
    change (N.map _).hom ((N.map (SimplexCategory.σ 0).op).hom n₀) -
      (N.map _).hom ((N.map (rhoHom n).op).hom κ') = 0
    rw [map_comp_apply', map_comp_apply', SimplexCategory.const_comp, SimplexCategory.const_comp]
    have e1 : (N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ((rhoHom n).toOrderHom 0)).op).hom κ' =
        (N.δ 1).hom κ' := by
      rw [show (rhoHom n).toOrderHom 0 = 0 from rfl, const_zero_eq_δ_one]; rfl
    rw [e1, hδ1]
    exact sub_self _
  have hd0 : (N.δ 0).hom ν = n₀ := by
    change (N.δ 0).hom ((N.σ 0).hom n₀ - (N.map (rhoHom n).op).hom κ') = n₀
    rw [map_sub]
    have h1 : (N.δ 0).hom ((N.σ 0).hom n₀) = n₀ := SSet.δ_comp_σ_self_apply (S := UM N) 0 n₀
    have h2 : (N.δ 0).hom ((N.map (rhoHom n).op).hom κ') = 0 := by
      change (N.map (SimplexCategory.δ 0).op).hom ((N.map (rhoHom n).op).hom κ') = 0
      rw [map_comp_apply']
      have : SimplexCategory.δ 0 ≫ rhoHom n =
          SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
        change (if Fin.succAbove 0 i = 0 then 0 else 1) = (1 : Fin 2)
        simp
      rw [this, ← map_comp_apply']
      have e : (N.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).hom κ' = (N.δ 0).hom κ' := by
        rw [const_one_eq_δ_zero]; rfl
      rw [e, hδ0, map_zero]
    rw [h1, h2, sub_zero]
  refine ⟨⟨conePath N ν, ?_⟩, ?_⟩
  · change ((ev N 0).app _).hom (conePath N ν) = 0
    rw [conePath_ev0, hv0, map_zero]
  · change ((ev N 1).app _).hom (conePath N ν) = n₀
    rw [conePath_ev1, hd0]

end ConeSurj

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
