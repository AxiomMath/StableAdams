module

public import StableAdams.Topology.CWComplex.Abstract.Attachment
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The collapse from a deformation-retract base to an attachment

Let `(B_i, A_i)` be categorical relative CW pairs and `a_i : A_i → X`, with attachment
`Y = X ∪_A B`. Suppose `N` contains `X` (via `ι`) as a strong deformation retract, with retraction
`ρ`, deformation `D : 1_N ≃ ι ρ` rel `X` and `ρ D_t = ρ`, and suppose `e_i : A_i → N` are maps with
`ρ e_i = a_i`. Then for `M = N ∪_A B` (attached along the `e_i`) the collapse `q : M → Y`
(`ρ` on `N`, the identity on the cells) is a homotopy equivalence relative to `X`: the HEP of
`A_i → B_i` applied to the initial map `B_i → M` and the homotopy `(z, t) ↦ D_t (e_i z)` gives
`h_i : B_i × I → M`, the inverse `r` glues `ι` and `h_i(-, 1)`, and the two homotopies are
`1_Y ≃ q r` (gluing `1_X` and `q h_i(-, t)`) and `1_M ≃ r q` (gluing `D_t` and `h_i(-, t)`).

The double mapping cylinder and its reduced quotient
(`StableAdams/Topology/CWComplex/Abstract/HomotopyPushout.lean`) are the two
instances.
-/

open CategoryTheory Topology Set unitInterval
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-! ### Maps out of an attachment times the interval -/

section Prod

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  {X : Type u} [TopologicalSpace X] (hj : ∀ i, IsEmbedding (j i)) (a : ∀ i, C(A i, X))

/-- Induction over the points of an attachment. -/
theorem catAttach_induction {P : CatAttach hj a → Prop} (hB : ∀ i b, P (catInCell hj a i b))
    (hX : ∀ x, P (catInBase hj a x)) : ∀ y, P y :=
  Pushout.ind (fun p => hB p.1 p.2) hX

/-- Continuity on `(Σ i, B_i) × I` is tested on each `B_i × I`. -/
theorem continuous_sigma_prod {W : Type*} [TopologicalSpace W] (h : ∀ i, C(B i × I, W)) :
    Continuous fun p : (Σ i, B i) × I => h p.1.1 (p.1.2, p.2) := by
  have e : (fun p : (Σ i, B i) × I => h p.1.1 (p.1.2, p.2)) =
      (fun q : Σ i, B i × I => h q.1 q.2) ∘ Homeomorph.sigmaProdDistrib := by
    funext ⟨⟨i, b⟩, t⟩; rfl
  rw [e]
  exact (continuous_sigma fun i => (h i).continuous).comp (Homeomorph.continuous _)

/-- The map `Y × I → W` induced by compatible maps `X × I → W` and `B_i × I → W`. -/
def catAttachDescProd {W : Type*} [TopologicalSpace W] (g : C(X × I, W))
    (h : ∀ i, C(B i × I, W)) (hc : ∀ i (z : A i) t, h i (j i z, t) = g (a i z, t)) :
    C(CatAttach hj a × I, W) where
  toFun p := catAttachDesc hj a (g.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X p.2)))
    (fun i => (h i).comp ((ContinuousMap.id (B i)).prodMk (ContinuousMap.const (B i) p.2)))
    (fun i z => hc i z p.2) p.1
  continuous_toFun :=
    Pushout.continuous_prod_of (continuous_sigma_prod h) g.continuous

@[simp] theorem catAttachDescProd_cell {W : Type*} [TopologicalSpace W] (g : C(X × I, W))
    (h : ∀ i, C(B i × I, W)) (hc : ∀ i (z : A i) t, h i (j i z, t) = g (a i z, t)) (i : ι)
    (b : B i) (t : I) : catAttachDescProd hj a g h hc (catInCell hj a i b, t) = h i (b, t) := rfl

@[simp] theorem catAttachDescProd_base {W : Type*} [TopologicalSpace W] (g : C(X × I, W))
    (h : ∀ i, C(B i × I, W)) (hc : ∀ i (z : A i) t, h i (j i z, t) = g (a i z, t)) (x : X)
    (t : I) : catAttachDescProd hj a g h hc (catInBase hj a x, t) = g (x, t) := rfl

@[simp] theorem catAttachDesc_cell {W : Type*} [TopologicalSpace W] (g : C(X, W))
    (h : ∀ i, C(B i, W)) (hc : ∀ i (z : A i), h i (j i z) = g (a i z)) (i : ι) (b : B i) :
    catAttachDesc hj a g h hc (catInCell hj a i b) = h i b := rfl

@[simp] theorem catAttachDesc_base {W : Type*} [TopologicalSpace W] (g : C(X, W))
    (h : ∀ i, C(B i, W)) (hc : ∀ i (z : A i), h i (j i z) = g (a i z)) (x : X) :
    catAttachDesc hj a g h hc (catInBase hj a x) = g x := rfl

end Prod

/-! ### Deformation-retract data -/

/-- `X` as a strong deformation retract of `N`, with the retraction constant along the
deformation. -/
structure DefRetract (X N : Type*) [TopologicalSpace X] [TopologicalSpace N] where
  /-- The inclusion `X → N`. -/
  incl : C(X, N)
  /-- The retraction `N → X`. -/
  retr : C(N, X)
  /-- The deformation `1_N ≃ ι ρ`, fixed on `X`. -/
  defo : ContinuousMap.HomotopyRel (ContinuousMap.id N) (incl.comp retr) (range incl)
  retr_incl : ∀ x, retr (incl x) = x
  retr_defo : ∀ t n, retr (defo (t, n)) = retr n

/-! ### The collapse and its inverse -/

section Generic

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))
  {N : Type u} [TopologicalSpace N] (R : DefRetract X N) (e : ∀ i, C(A i, N))
  (he : ∀ i z, R.retr (e i z) = a i z)

local notation "hj" => isEmbedding_of_relCW c

/-- The homotopy `(z, t) ↦ D_t (e_i z)` on `A_i`, in `M = N ∪_A B`. -/
def genPath (i : ι) : C(A i × I, CatAttach hj e) :=
  (catInBase hj e).comp (R.defo.toContinuousMap.comp
    ((ContinuousMap.snd).prodMk ((e i).comp ContinuousMap.fst)))

theorem genPath_apply (i : ι) (z : A i) (t : I) :
    genPath c R e i (z, t) = catInBase hj e (R.defo (t, e i z)) := rfl

theorem exists_genExt (i : ι) : ∃ G : C(B i × I, CatAttach hj e),
    (∀ b, G (b, 0) = catInCell hj e i b) ∧
      ∀ z t, G (j i z, t) = genPath c R e i (z, t) :=
  relativeCW_topology.{u, u} (j i) (c i) |>.2.1.1 (CatAttach hj e) (catInCell hj e i)
    (genPath c R e i) fun z => by
      rw [genPath_apply, R.defo.apply_zero]
      exact (catInCell_j hj e i z).symm

/-- **The HEP extension** `h_i : B_i × I → M` with `h_i(b, 0) = b` and
`h_i(j z, t) = D_t (e_i z)`. -/
def genExt (i : ι) : C(B i × I, CatAttach hj e) := (exists_genExt c R e i).choose

theorem genExt_zero (i : ι) (b : B i) : genExt c R e i (b, 0) = catInCell hj e i b :=
  (exists_genExt c R e i).choose_spec.1 b

theorem genExt_j (i : ι) (z : A i) (t : I) :
    genExt c R e i (j i z, t) = catInBase hj e (R.defo (t, e i z)) :=
  (exists_genExt c R e i).choose_spec.2 z t

/-- `X → M`. -/
def genInX : C(X, CatAttach hj e) := (catInBase hj e).comp R.incl

include he in
theorem genCollapse_compat (i : ι) (z : A i) :
    catInCell hj a i (j i z) = ((catInBase hj a).comp R.retr) (e i z) := by
  rw [catInCell_j]; simp [he]

/-- **The collapse** `q : M → Y`: `ρ` on `N`, the identity on the cells. -/
def genCollapse : C(CatAttach hj e, CatAttach hj a) :=
  catAttachDesc hj e ((catInBase hj a).comp R.retr) (catInCell hj a) (genCollapse_compat c a R e he)

include he in
theorem genInv_compat (i : ι) (z : A i) :
    ((genExt c R e i).comp ((ContinuousMap.id (B i)).prodMk (ContinuousMap.const (B i) 1)))
      (j i z) = genInX c R e (a i z) := by
  change genExt c R e i (j i z, 1) = _
  rw [genExt_j, R.defo.apply_one]
  simp [genInX, he]

/-- **The inverse** `r : Y → M`: the inclusion on `X`, `h_i(-, 1)` on the cells. -/
def genInv : C(CatAttach hj a, CatAttach hj e) :=
  catAttachDesc hj a (genInX c R e)
    (fun i => (genExt c R e i).comp ((ContinuousMap.id (B i)).prodMk (ContinuousMap.const (B i) 1)))
    (genInv_compat c a R e he)

theorem genInv_cell (i : ι) (b : B i) :
    genInv c a R e he (catInCell hj a i b) = genExt c R e i (b, 1) := rfl

theorem genInv_base (x : X) : genInv c a R e he (catInBase hj a x) = genInX c R e x := rfl

theorem genCollapse_cell (i : ι) (b : B i) :
    genCollapse c a R e he (catInCell hj e i b) = catInCell hj a i b := rfl

theorem genCollapse_base (n : N) :
    genCollapse c a R e he (catInBase hj e n) = catInBase hj a (R.retr n) := rfl

/-- `q` restricts to the identity on `X`. -/
theorem genCollapse_comp_inX :
    (genCollapse c a R e he).comp (genInX c R e) = catInBase hj a := by
  ext x
  change catInBase hj a (R.retr (R.incl x)) = _
  rw [R.retr_incl]

/-- `r` restricts to the identity on `X`. -/
theorem genInv_comp_inBase : (genInv c a R e he).comp (catInBase hj a) = genInX c R e := rfl

theorem genRight_compat (i : ι) (z : A i) (t : I) :
    ((genCollapse c a R e he).comp (genExt c R e i)) (j i z, t) =
      ((catInBase hj a).comp ContinuousMap.fst) (a i z, t) := by
  change genCollapse c a R e he (genExt c R e i (j i z, t)) = catInBase hj a (a i z)
  rw [genExt_j, genCollapse_base, R.retr_defo, he]

/-- The map `Y × I → Y` of the homotopy `1_Y ≃ q r`: `1_X` on `X`, `q h_i(-, t)` on the cells. -/
def genRightMap : C(CatAttach hj a × I, CatAttach hj a) :=
  catAttachDescProd hj a ((catInBase hj a).comp ContinuousMap.fst)
    (fun i => (genCollapse c a R e he).comp (genExt c R e i)) (genRight_compat c a R e he)

/-- **The homotopy** `1_Y ≃ q r`, fixed on `X`. -/
def genRightHomotopy : ContinuousMap.HomotopyRel (ContinuousMap.id (CatAttach hj a))
    ((genCollapse c a R e he).comp (genInv c a R e he)) (range (catInBase hj a)) where
  toFun p := genRightMap c a R e he (p.2, p.1)
  continuous_toFun := (genRightMap c a R e he).continuous.comp continuous_swap
  map_zero_left y := by
    induction y using catAttach_induction with
    | hB i b =>
      change genCollapse c a R e he (genExt c R e i (b, 0)) = _
      rw [genExt_zero]; rfl
    | hX x => rfl
  map_one_left y := by
    induction y using catAttach_induction with
    | hB i b => rfl
    | hX x =>
      change catInBase hj a x = genCollapse c a R e he (genInX c R e x)
      exact (DFunLike.congr_fun (genCollapse_comp_inX c a R e he) x).symm
  prop' t := by
    rintro _ ⟨x, rfl⟩
    rfl

theorem genRightHomotopy_cell (t : I) (i : ι) (b : B i) :
    genRightHomotopy c a R e he (t, catInCell hj a i b) =
      genCollapse c a R e he (genExt c R e i (b, t)) := rfl

theorem genRightHomotopy_base (t : I) (x : X) :
    genRightHomotopy c a R e he (t, catInBase hj a x) = catInBase hj a x := rfl

theorem genLeft_compat (i : ι) (z : A i) (t : I) :
    genExt c R e i (j i z, t) =
      ((catInBase hj e).comp (R.defo.toContinuousMap.comp ContinuousMap.prodSwap)) (e i z, t) :=
  genExt_j c R e i z t

/-- The map `M × I → M` of the homotopy `1_M ≃ r q`: `D_t` on `N`, `h_i(-, t)` on the cells. -/
def genLeftMap : C(CatAttach hj e × I, CatAttach hj e) :=
  catAttachDescProd hj e ((catInBase hj e).comp (R.defo.toContinuousMap.comp ContinuousMap.prodSwap))
    (genExt c R e) (genLeft_compat c R e)

/-- **The homotopy** `1_M ≃ r q`, fixed on `X`. -/
def genLeftHomotopy : ContinuousMap.HomotopyRel (ContinuousMap.id (CatAttach hj e))
    ((genInv c a R e he).comp (genCollapse c a R e he)) (range (genInX c R e)) where
  toFun p := genLeftMap c R e (p.2, p.1)
  continuous_toFun := (genLeftMap c R e).continuous.comp continuous_swap
  map_zero_left y := by
    induction y using catAttach_induction with
    | hB i b => exact genExt_zero c R e i b
    | hX n =>
      change catInBase hj e (R.defo (0, n)) = _
      rw [R.defo.apply_zero]; rfl
  map_one_left y := by
    induction y using catAttach_induction with
    | hB i b => rfl
    | hX n =>
      change catInBase hj e (R.defo (1, n)) = _
      rw [R.defo.apply_one]; rfl
  prop' t := by
    rintro _ ⟨x, rfl⟩
    change catInBase hj e (R.defo (t, R.incl x)) = catInBase hj e (R.incl x)
    rw [R.defo.eq_fst t ⟨x, rfl⟩]; rfl

theorem genLeftHomotopy_cell (t : I) (i : ι) (b : B i) :
    genLeftHomotopy c a R e he (t, catInCell hj e i b) = genExt c R e i (b, t) := rfl

theorem genLeftHomotopy_base (t : I) (n : N) :
    genLeftHomotopy c a R e he (t, catInBase hj e n) = catInBase hj e (R.defo (t, n)) := rfl

/-- **The collapse is a homotopy equivalence** `M ≃ Y` with inverse `r`. -/
def genHomotopyEquiv : ContinuousMap.HomotopyEquiv (CatAttach hj e) (CatAttach hj a) where
  toFun := genCollapse c a R e he
  invFun := genInv c a R e he
  left_inv := ⟨(genLeftHomotopy c a R e he).toHomotopy.symm⟩
  right_inv := ⟨(genRightHomotopy c a R e he).toHomotopy.symm⟩

end Generic

end StableAdams.ArithmeticFractureSquare.CWCat
