module

public import StableAdams.Topology.CWComplex.Abstract.PointSetTopology
public import StableAdams.Topology.CWComplex.Abstract.DiskAttachment

@[expose] public section

/-!
# Attaching a family of categorical relative CW pairs, without separation axioms

A relative CW pair `(B_i, A_i)` is a morphism `j i : A i ⟶ B i` in `TopCat.{u}` with a categorical
relative CW structure `c i : TopCat.RelativeCWComplex (j i)`. For continuous `a_i : A_i → X` the
quotient `Y = (Σ i, B_i ⊕ X)/(j_i z ∼ a_i z)` is `CatAttach`, the ordinary pushout `NDR.Pushout`
of the disjoint union of the relative inclusions along the disjoint union of the `a_i`, with its
quotient topology.

Hausdorffness and weak Hausdorffness of `Y` are proved by exhibiting `Y` as the colimit of a
concrete tower of disk attachments over `X` (the cellwise pushout of the skeletal towers of the
pairs), so no separation axiom is needed on any `A_i` or `B_i`.
-/

open CategoryTheory Limits HomotopicalAlgebra Topology Set Metric unitInterval
open StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

noncomputable section

universe u v x

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-! ### The attachment space -/

section Defs

variable {ι : Type u} {A B : ι → TopCat.{u}} (j : ∀ i, A i ⟶ B i)

/-- The disjoint union of the images of the bases, as a subset of `Σ i, B_i`. -/
def catBase : Set (Σ i, B i) := {p | p.2 ∈ range (j p.1)}

/-- The disjoint union of the relative inclusions, onto its image `catBase`. -/
def catBaseMap : (Σ i, A i) → catBase j := fun p => ⟨⟨p.1, j p.1 p.2⟩, ⟨p.2, rfl⟩⟩

variable {j}

theorem isEmbedding_catBaseMap (hj : ∀ i, IsEmbedding (j i)) :
    IsEmbedding (catBaseMap j) := by
  have h : IsEmbedding (Subtype.val ∘ catBaseMap j) := by
    have e : Subtype.val ∘ catBaseMap j =
        Sigma.map (id : ι → ι) (fun i => (j i : A i → B i)) := by
      funext ⟨i, z⟩; rfl
    rw [e]
    exact (isEmbedding_sigmaMap Function.injective_id).2 hj
  exact (IsEmbedding.subtypeVal.of_comp_iff).1 h

/-- `Σ i, A_i` is homeomorphic to the subspace `catBase` of `Σ i, B_i`. -/
def catBaseHomeo (hj : ∀ i, IsEmbedding (j i)) : (Σ i, A i) ≃ₜ catBase j :=
  (isEmbedding_catBaseMap hj).toHomeomorphOfSurjective (by
    intro p
    exact ⟨⟨p.1.1, p.2.choose⟩, Subtype.ext (Sigma.ext rfl (heq_of_eq p.2.choose_spec))⟩)

variable {X : Type u} [TopologicalSpace X]

/-- The disjoint union of the attaching maps, on the subspace `catBase`. -/
def catSigmaAttach (hj : ∀ i, IsEmbedding (j i)) (a : ∀ i, C(A i, X)) : C(catBase j, X) :=
  (ContinuousMap.mk (fun q : Σ i, A i => a q.1 q.2)
    (continuous_sigma fun i => (a i).continuous)).comp
    ((catBaseHomeo hj).symm : C(catBase j, Σ i, A i))

theorem catSigmaAttach_apply (hj : ∀ i, IsEmbedding (j i)) (a : ∀ i, C(A i, X)) (i : ι)
    (z : A i) (h : j i z ∈ range (j i)) :
    catSigmaAttach hj a ⟨⟨i, j i z⟩, h⟩ = a i z := by
  have e : (catBaseHomeo hj).symm ⟨⟨i, j i z⟩, h⟩ = ⟨i, z⟩ :=
    (catBaseHomeo hj).symm_apply_eq.2 rfl
  change a ((catBaseHomeo hj).symm ⟨⟨i, j i z⟩, h⟩).1
    ((catBaseHomeo hj).symm ⟨⟨i, j i z⟩, h⟩).2 = a i z
  rw [e]

/-- **The attachment space** `Y = (X ⊔ ⊔_i B_i)/(j_i z ∼ a_i z)`: the ordinary pushout of
`⊔_i A_i ↪ ⊔_i B_i` along `⊔_i a_i`, with the quotient topology of `(Σ i, B_i) ⊕ X`. -/
abbrev CatAttach (hj : ∀ i, IsEmbedding (j i)) (a : ∀ i, C(A i, X)) : Type u :=
  NDR.Pushout (catSigmaAttach hj a)

/-- The map `B_i → Y`. -/
def catInCell (hj : ∀ i, IsEmbedding (j i)) (a : ∀ i, C(A i, X)) (i : ι) :
    C(B i, CatAttach hj a) :=
  (Pushout.inB (catSigmaAttach hj a)).comp
    (ContinuousMap.mk (fun b : B i => (⟨i, b⟩ : Σ k, B k))
      (@continuous_sigmaMk ι (fun k => B k) _ i))

/-- The map `X → Y`. -/
abbrev catInBase (hj : ∀ i, IsEmbedding (j i)) (a : ∀ i, C(A i, X)) : C(X, CatAttach hj a) :=
  Pushout.inX (catSigmaAttach hj a)

end Defs

/-! ### The ordinary pushout -/

section Pushout

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  {X : Type u} [TopologicalSpace X] (hj : ∀ i, IsEmbedding (j i)) (a : ∀ i, C(A i, X))

theorem catInCell_j (i : ι) (z : A i) :
    catInCell hj a i (j i z) = catInBase hj a (a i z) :=
  (Pushout.inB_eq_inX (f := catSigmaAttach hj a) ⟨⟨i, j i z⟩, z, rfl⟩).trans
    (congrArg _ (catSigmaAttach_apply hj a i z _))

/-- The map out of `Y` induced by compatible maps on `X` and the `B_i`. -/
def catAttachDesc {W : Type x} [TopologicalSpace W] (g : C(X, W)) (h : ∀ i, C(B i, W))
    (hc : ∀ i (z : A i), h i (j i z) = g (a i z)) : C(CatAttach hj a, W) :=
  ⟨Pushout.desc (fun p => h p.1 p.2) g (by
      have key : ∀ (i : ι) (z : A i) (b : B i) (hz : j i z = b),
          h i b = g (catSigmaAttach hj a ⟨⟨i, b⟩, z, hz⟩) := by
        rintro i z _ rfl
        exact (hc i z).trans (congrArg g (catSigmaAttach_apply hj a i z _).symm)
      intro p
      exact key p.1.1 p.2.choose p.1.2 p.2.choose_spec),
    Pushout.continuous_of (continuous_sigma fun i => (h i).continuous) g.continuous⟩

theorem catAttach_ext {W : Type x} [TopologicalSpace W] {φ ψ : C(CatAttach hj a, W)}
    (hX : φ.comp (catInBase hj a) = ψ.comp (catInBase hj a))
    (hB : ∀ i, φ.comp (catInCell hj a i) = ψ.comp (catInCell hj a i)) : φ = ψ := by
  ext p
  induction p using Pushout.ind with
  | hB b =>
    obtain ⟨i, b⟩ := b
    exact DFunLike.congr_fun (hB i) b
  | hX y => exact DFunLike.congr_fun hX y

end Pushout

/-! ### Wedges and the pointed pushout -/

/-! ### Closed HEP, well-pointedness, compact generation -/

section HEP

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

include c

/-- The relative inclusions of the pairs are embeddings. -/
theorem isEmbedding_of_relCW : ∀ i, IsEmbedding (j i) :=
  fun i => (isClosedEmbedding (c i)).isEmbedding

/-- The disjoint union of the bases is a closed HEP subspace of `Σ i, B_i`. -/
theorem isClosedHEP_catBase : IsClosedHEP.{x} (catBase j) :=
  isClosedHEP_sigma fun i => isClosedHEP_range.{u, x} (c i)

/-- `X → Y` is a closed embedding with the HEP, and its image is a closed HEP subspace. -/
theorem catInBase_isClosedHEP :
    IsClosedEmbedding (catInBase (isEmbedding_of_relCW c) a) ∧
      HasHEP.{x} (catInBase (isEmbedding_of_relCW c) a) ∧
      IsClosedHEP.{x} (range (catInBase (isEmbedding_of_relCW c) a)) :=
  Pushout.pushout_isClosedHEP (isClosedHEP_catBase.{u, u} c)

/-- **Well-pointed.** -/
theorem isClosedHEP_singleton_catAttach (x₀ : X) (h : IsClosedHEP.{u} ({x₀} : Set X)) :
    IsClosedHEP.{x} ({catInBase (isEmbedding_of_relCW c) a x₀} :
      Set (CatAttach (isEmbedding_of_relCW c) a)) := by
  have hR := (catInBase_isClosedHEP.{u, u} c a).2.2
  let e := (catInBase_isClosedHEP.{u, u} c a).1.isEmbedding.toHomeomorph
  have hT : IsClosedHEP.{u} (Subtype.val ⁻¹' {catInBase (isEmbedding_of_relCW c) a x₀} :
      Set (range (catInBase (isEmbedding_of_relCW c) a))) := by
    refine isClosedHEP_of_homeomorph e (T := {x₀}) ?_ (ndr_of_closed_hep h).some.isClosedHEP
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    exact (Pushout.inX_injective (f := catSigmaAttach (isEmbedding_of_relCW c) a)).eq_iff
  exact isClosedHEP_trans (by rintro _ rfl; exact ⟨x₀, rfl⟩) hR hT

end HEP

/-! ### Categorical attachments: cells -/

section CellLemmas

variable {P Q : TopCat.{u}} {φ : P ⟶ Q} {d : ℕ}
  (A : AttachCells.{u} (fun _ : Unit => TopCat.diskBoundaryInclusion.{u} d) φ)

theorem diskAttachHomeo_cell (k : A.ι) (b : closedBall (0 : Fin d → ℝ) 1) :
    diskAttachHomeo A (A.cell k (diskHomeo.{u} d b)) = diskCell (attachMaps A) k b := by
  change toDiskAttach A ((A.cofan₂.inj k ≫ A.g₂) (diskHomeo.{u} d b)) = _
  rw [← ConcreteCategory.comp_apply, Category.assoc, toDiskAttach, IsPushout.inr_desc,
    Cofan.IsColimit.fac]
  change diskCell (attachMaps A) k ((diskHomeo.{u} d).symm (diskHomeo.{u} d b)) = _
  rw [Homeomorph.symm_apply_apply]

/-- The boundary of a cell lands where its attaching map sends it. -/
theorem cell_boundary (k : A.ι) (z : sphere (0 : Fin d → ℝ) 1) :
    A.cell k (diskHomeo.{u} d ⟨z.1, sphere_subset_closedBall z.2⟩) = φ (attachMaps A k z) := by
  rw [diskHomeo_incl]
  change (TopCat.diskBoundaryInclusion d ≫ A.cofan₂.inj k ≫ A.g₂) (sphereHomeo.{u} d z) =
    ((A.cofan₁.inj k ≫ A.g₁) ≫ φ) (sphereHomeo.{u} d z)
  congr 1
  rw [Category.assoc, A.isPushout.w, ← Category.assoc, ← Category.assoc, A.hm]

end CellLemmas

/-! ### The pushed-out tower -/

section Tower

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

/-- The cells attached at step `n` of the pair `i`. -/
abbrev pairCells (n : ℕ) (i : ι) := (c i).attachCells n (not_isMax n)

/-- A stage of the pushed-out tower: a space with maps from the `n`-skeleta of the pairs. -/
abbrev TowerData (n : ℕ) : Type (u + 1) := Σ Y : TopCat.{u}, ∀ i, C((c i).F.obj n, Y)

/-- The attaching maps of the step-`n` cells of all pairs, into a stage. -/
def towerAtt (n : ℕ) (S : TowerData c n) (k : Σ i, (pairCells c n i).ι) :
    C(sphere (0 : Fin ((fun _ : (Σ i, (pairCells c n i).ι) => n) k) → ℝ) 1, S.1) :=
  (S.2 k.1).comp (attachMaps (pairCells c n k.1) k.2)

/-- The next stage: attach all step-`n` cells of all pairs. -/
abbrev TowerNext (n : ℕ) (S : TowerData c n) : Type u :=
  DiskAttach (fun _ : (Σ i, (pairCells c n i).ι) => n) (towerAtt c n S)

/-- The `(n+1)`-skeleton of the pair `i`, pushed into the next stage. -/
def cellPush (n : ℕ) (S : TowerData c n) (i : ι) :
    C(DiskAttach (fun _ : (pairCells c n i).ι => n) (attachMaps (pairCells c n i)),
      TowerNext c n S) :=
  attachDesc (Z := fun _ : (pairCells c n i).ι => Fin n → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall)
    (attachMaps (pairCells c n i))
    ((diskBase (towerAtt c n S)).comp (S.2 i)) (fun k => diskCell (towerAtt c n S) ⟨i, k⟩)
    (fun k z => inCell_eq_inBase (Z := fun _ : (Σ i, (pairCells c n i).ι) => Fin n → ℝ)
      (Bs := fun _ => closedBall 0 1) (As := fun _ => sphere 0 1)
      (fun _ => sphere_subset_closedBall) (towerAtt c n S) ⟨i, k⟩ z)

/-- The next tower datum. -/
def towerNext (n : ℕ) (S : TowerData c n) : TowerData c (n + 1) :=
  ⟨TopCat.of (TowerNext c n S), fun i => (cellPush c n S i).comp
    ((diskAttachHomeo (pairCells c n i) : C((c i).F.obj (Order.succ n), _)))⟩

/-- **The pushed-out tower**: `Y_0 = X`, and `Y_{n+1}` attaches to `Y_n` the step-`n` cells of all
pairs along the pushed-forward attaching maps. -/
def tower : (n : ℕ) → TowerData c n
  | 0 => ⟨TopCat.of X, fun i => (a i).comp ((botHomeo (c i) : C((c i).F.obj 0, A i)))⟩
  | n + 1 => towerNext c n (tower n)

/-- The step map `Y_n → Y_{n+1}`. -/
def towerStep (n : ℕ) : C((tower c a n).1, (tower c a (n + 1)).1) :=
  diskBase (towerAtt c n (tower c a n))

theorem tower_succ_map (n : ℕ) (i : ι) (z : (c i).F.obj n) :
    (tower c a (n + 1)).2 i (stepMap (c i).F n z) = towerStep c a n ((tower c a n).2 i z) := by
  change cellPush c n (tower c a n) i (diskAttachHomeo (pairCells c n i)
    ((c i).F.map (homOfLE (Order.le_succ n)) z)) = _
  rw [diskAttachHomeo_base]
  rfl

theorem tower_cell (n : ℕ) (i : ι) (k : (pairCells c n i).ι)
    (b : closedBall (0 : Fin n → ℝ) 1) :
    (tower c a (n + 1)).2 i ((pairCells c n i).cell k (diskHomeo.{u} n b)) =
      diskCell (towerAtt c n (tower c a n)) ⟨i, k⟩ b := by
  change cellPush c n (tower c a n) i (diskAttachHomeo (pairCells c n i)
    ((pairCells c n i).cell k (diskHomeo.{u} n b))) = _
  rw [diskAttachHomeo_cell]
  rfl

/-- The bottom skeleton inclusion of a pair is its relative inclusion. -/
theorem incl_zero (i : ι) (z : (c i).F.obj 0) :
    (c i).incl.app 0 z = j i (botHomeo (c i) z) := by
  rw [f_eq (c i), Homeomorph.symm_apply_apply, apexHomeo_stage]

/-- The successor compatibility of the skeleton inclusions of a pair. -/
theorem incl_succ (i : ι) (n : ℕ) (z : (c i).F.obj n) :
    (c i).incl.app (n + 1) (stepMap (c i).F n z) = (c i).incl.app n z :=
  cocone_succ (ι := (c i).incl) n z

/-- The predicate on a map from a stage: it restricts on each skeleton to the inclusion of that
skeleton into the pair followed by `B_i → Y`. -/
def TowerCompat (n : ℕ) (ψ : C((tower c a n).1, CatAttach (isEmbedding_of_relCW c) a)) : Prop :=
  ∀ i z, ψ ((tower c a n).2 i z) = catInCell (isEmbedding_of_relCW c) a i ((c i).incl.app n z)

/-- The next map from a stage to `Y`. -/
def towerToAttachSucc (n : ℕ) (ψ : {ψ : C((tower c a n).1, CatAttach (isEmbedding_of_relCW c) a)
    // TowerCompat c a n ψ}) :
    C((tower c a (n + 1)).1, CatAttach (isEmbedding_of_relCW c) a) :=
  attachDesc (Z := fun _ : (Σ i, (pairCells c n i).ι) => Fin n → ℝ)
    (Bs := fun _ => closedBall 0 1) (As := fun _ => sphere 0 1)
    (fun _ => sphere_subset_closedBall) (towerAtt c n (tower c a n)) ψ.1
    (fun k => (catInCell (isEmbedding_of_relCW c) a k.1).comp
      ((((pairCells c n k.1).cell k.2 ≫ (c k.1).incl.app (Order.succ n)).hom).comp
        ((diskHomeo.{u} n : C(closedBall (0 : Fin n → ℝ) 1, TopCat.disk.{u} n)))))
    (fun k z => by
      change catInCell (isEmbedding_of_relCW c) a k.1 ((c k.1).incl.app (n + 1)
        ((pairCells c n k.1).cell k.2 (diskHomeo.{u} n ⟨z.1, sphere_subset_closedBall z.2⟩))) =
        ψ.1 ((tower c a n).2 k.1 (attachMaps (pairCells c n k.1) k.2 z))
      rw [ψ.2, cell_boundary]
      exact congrArg _ (incl_succ c k.1 n _))

theorem towerToAttachSucc_compat (n : ℕ) (ψ : {ψ : C((tower c a n).1,
    CatAttach (isEmbedding_of_relCW c) a) // TowerCompat c a n ψ}) :
    TowerCompat c a (n + 1) (towerToAttachSucc c a n ψ) := by
  intro i z
  have key : ∀ p : DiskAttach (fun _ : (pairCells c n i).ι => n) (attachMaps (pairCells c n i)),
      towerToAttachSucc c a n ψ (cellPush c n (tower c a n) i p) =
        catInCell (isEmbedding_of_relCW c) a i
          ((c i).incl.app (n + 1) ((diskAttachHomeo (pairCells c n i)).symm p)) := by
    intro p
    induction p using Pushout.ind with
    | hB b => rfl
    | hX w =>
      change ψ.1 ((tower c a n).2 i w) = catInCell (isEmbedding_of_relCW c) a i
        ((c i).incl.app (n + 1) (stepMap (c i).F n w))
      rw [ψ.2, incl_succ]
  refine (key (diskAttachHomeo (pairCells c n i) z)).trans ?_
  congr 2
  exact (diskAttachHomeo (pairCells c n i)).symm_apply_apply z

/-- The maps from the stages of the tower to `Y`. -/
def towerToAttach : (n : ℕ) →
    {ψ : C((tower c a n).1, CatAttach (isEmbedding_of_relCW c) a) // TowerCompat c a n ψ}
  | 0 => ⟨catInBase (isEmbedding_of_relCW c) a, fun i z => by
      change catInBase (isEmbedding_of_relCW c) a (a i (botHomeo (c i) z)) = _
      rw [incl_zero, catInCell_j]⟩
  | n + 1 => ⟨towerToAttachSucc c a n (towerToAttach n),
      towerToAttachSucc_compat c a n (towerToAttach n)⟩

/-- The map from the colimit of the tower to `Y`. -/
def colimToAttach : C(Colim (towerStep c a), CatAttach (isEmbedding_of_relCW c) a) :=
  colimDesc (towerStep c a) (fun n => (towerToAttach c a n).1) (fun _ _ => rfl)

/-- The skeleta of the pair `i`, pushed into the colimit of the tower. -/
def colimPush (i : ι) : C(Colim (stepMap (c i).F), Colim (towerStep c a)) :=
  colimDesc (stepMap (c i).F) (fun n => (stage (towerStep c a) n).comp ((tower c a n).2 i))
    (fun n z => by
      change stage (towerStep c a) (n + 1) ((tower c a (n + 1)).2 i (stepMap (c i).F n z)) = _
      rw [tower_succ_map]
      exact stage_succ _ n _)

/-- The map `B_i → colim`. -/
def cellToColim (i : ι) : C(B i, Colim (towerStep c a)) :=
  (colimPush c a i).comp ((apexHomeo (c i)).symm : C(B i, Colim (stepMap (c i).F)))

theorem cellToColim_incl (i : ι) (n : ℕ) (z : (c i).F.obj n) :
    cellToColim c a i ((c i).incl.app n z) = stage (towerStep c a) n ((tower c a n).2 i z) := by
  change colimPush c a i ((apexHomeo (c i)).symm ((c i).incl.app n z)) = _
  rw [← apexHomeo_stage, Homeomorph.symm_apply_apply]
  rfl

/-- The map from `Y` to the colimit of the tower. -/
def attachToColim : C(CatAttach (isEmbedding_of_relCW c) a, Colim (towerStep c a)) :=
  catAttachDesc (isEmbedding_of_relCW c) a (stage (towerStep c a) 0 : C(X, _))
    (cellToColim c a) (fun i z => by
      rw [← Homeomorph.apply_symm_apply (botHomeo (c i)) z, ← incl_zero, cellToColim_incl]
      rfl)

theorem attachToColim_colimToAttach (p : Colim (towerStep c a)) :
    attachToColim c a (colimToAttach c a p) = p := by
  obtain ⟨n, y, rfl⟩ := stage_surjective _ p
  change attachToColim c a ((towerToAttach c a n).1 y) = stage (towerStep c a) n y
  induction n with
  | zero => rfl
  | succ n ih =>
    revert y
    refine fun y : TowerNext c n (tower c a n) => ?_
    induction y using Pushout.ind with
    | hX w =>
      change attachToColim c a ((towerToAttach c a n).1 w) =
        stage (towerStep c a) (n + 1) (towerStep c a n w)
      rw [ih, stage_succ]
    | hB b =>
      obtain ⟨⟨i, k⟩, b⟩ := b
      change cellToColim c a i ((c i).incl.app (n + 1)
        ((pairCells c n i).cell k (diskHomeo.{u} n b))) = _
      exact (cellToColim_incl c a i (n + 1) ((pairCells c n i).cell k (diskHomeo.{u} n b))).trans
        (congrArg (stage (towerStep c a) (n + 1)) (tower_cell c a n i k b))

theorem colimToAttach_attachToColim (q : CatAttach (isEmbedding_of_relCW c) a) :
    colimToAttach c a (attachToColim c a q) = q := by
  induction q using Pushout.ind with
  | hX x => rfl
  | hB b =>
    obtain ⟨i, b⟩ := b
    obtain ⟨n, z, hz⟩ := stage_surjective _ ((apexHomeo (c i)).symm b)
    have hb : b = (c i).incl.app n z := by
      rw [← apexHomeo_stage, hz, Homeomorph.apply_symm_apply]
    change colimToAttach c a (cellToColim c a i b) = catInCell (isEmbedding_of_relCW c) a i b
    rw [hb, cellToColim_incl]
    exact (towerToAttach c a n).2 i z

/-- **`Y` is the colimit of the pushed-out tower.** -/
def towerHomeo : Colim (towerStep c a) ≃ₜ CatAttach (isEmbedding_of_relCW c) a where
  toFun := colimToAttach c a
  invFun := attachToColim c a
  left_inv := attachToColim_colimToAttach c a
  right_inv := colimToAttach_attachToColim c a
  continuous_toFun := (colimToAttach c a).continuous
  continuous_invFun := (attachToColim c a).continuous

theorem towerHomeo_stage_zero (x : X) :
    towerHomeo c a (stage (towerStep c a) 0 x) = catInBase (isEmbedding_of_relCW c) a x := rfl

/-- Each step of the tower is an attachment of disks. -/
theorem isCGAttachStep_towerStep (n : ℕ) : IsCGAttachStep.{u, 0} (towerStep c a n) :=
  isCGAttachStep_diskAttach (fun _ : (Σ i, (pairCells c n i).ι) => n) (towerAtt c n (tower c a n))

/-- **Hausdorff.** `Y` is Hausdorff when `X` is (no separation on the pairs). -/
theorem t2Space_catAttach [T2Space X] : T2Space (CatAttach (isEmbedding_of_relCW c) a) := by
  have h0 : T2Space (tower c a 0).1 := ‹T2Space X›
  have := (cw_closed_sequential_attachment_topology.{u, 0, u} (towerStep c a)
    (fun n => (isCGAttachStep_towerStep c a n).isAttachStep)).2.2.2.1 h0
  exact (towerHomeo c a).symm.isEmbedding.t2Space

/-- **Weak Hausdorff.** `Y` is weak Hausdorff when `X` is compactly generated weak Hausdorff (no
separation or compact generation is needed on the pairs). -/
theorem isWeakHausdorff_catAttach [UCompactlyGeneratedSpace.{u} X] (hX : IsWeakHausdorff X) :
    IsWeakHausdorff (CatAttach (isEmbedding_of_relCW c) a) := by
  have : UCompactlyGeneratedSpace.{u} (tower c a 0).1 := ‹UCompactlyGeneratedSpace.{u} X›
  have h := (cw_closed_sequential_attachment_cgwh.{u, 0} (towerStep c a)
    (isCGAttachStep_towerStep c a)).2 hX
  exact isWeakHausdorff_of_homeomorph (towerHomeo c a) h

end Tower

/-! ### Empty family, HEP in compactly generated spaces, disk attachments -/

/-! ### The bundled statement -/

end StableAdams.ArithmeticFractureSquare.CWCat
