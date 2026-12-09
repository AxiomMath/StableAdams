module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.BlockPresentation
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized structure maps of a block-presented graded permutative category

For a block presentation `B` of `P : GradedPermCat (Over SpecC)`:
* `actR i : |Xⁱ| × G_i → |Xⁱ|` is the realization of the analytic action, through the realized block
  product `|G_i ×ₖ Zⁱ| ≃ₜ G_i ×ₖ |Xⁱ|`;
* `tXR i j : |Xⁱ| × |Xʲ| → |X^{i+j}|` is the realization of the analytic tensor, through the
  realized two-block product;
* `sigR i j : |Xⁱ| × |Xʲ| → G_{i+j}` is the realization of the analytic symmetry lift (a map to a
  constant simplicial space);
* `ptR i` is the class of the degree-zero analytic basepoint.
On coend generators sharing a simplex coordinate all of them are the degreewise analytic maps
(`actR_mk`, `tXR_mk`, `sigR_mk`), and any two or three realized points share one (`common2`,
`common3`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace GradedPermCat

variable {P : GradedPermCat (Over SpecC)}

lemma continuous_ptBin {Y Z W : Over SpecC} (m : Y ⊗ Z ⟶ W) :
    Continuous fun p : Pt Y.hom × Pt Z.hom => (ptE W).symm (lift (ptE Y p.1) (ptE Z p.2) ≫ m) := by
  have : (fun p : Pt Y.hom × Pt Z.hom => (ptE W).symm (lift (ptE Y p.1) (ptE Z p.2) ≫ m)) =
      fun p => Pt.map (prodStr Y.hom Z.hom) m.left (Over.w m) (prodPtInv Y.hom Z.hom p) := by
    funext p; rfl
  rw [this]
  exact (continuous_Pt_map _ _ _ _).comp (continuous_prodPtInv _ _)

theorem continuous_actAn (i : ℕ) (s : SimplexCategoryᵒᵖ) :
    Continuous fun p : P.XP i s × P.GP i => actAn p.1 p.2 := by
  unfold actAn; exact continuous_ptBin _

theorem continuous_tXAn (i j : ℕ) (s : SimplexCategoryᵒᵖ) :
    Continuous fun p : P.XP i s × P.XP j s => tXAn p.1 p.2 := by
  unfold tXAn; exact continuous_ptBin _

theorem continuous_sigAn (i j : ℕ) (s : SimplexCategoryᵒᵖ) :
    Continuous fun p : P.XP i s × P.XP j s => sigAn p.1 p.2 := by
  unfold sigAn; exact continuous_ptBin _

theorem continuous_tGAn (i j : ℕ) : Continuous fun p : P.GP i × P.GP j => tGAn p.1 p.2 := by
  unfold tGAn; exact continuous_ptBin _

/-- The analytic action as a bundled map, arguments in block-product order. -/
def actAnC (i : ℕ) (s : SimplexCategoryᵒᵖ) : C(P.GP i × (Unit → P.XP i s), P.XP i s) :=
  (⟨fun p : P.XP i s × P.GP i => actAn p.1 p.2, continuous_actAn i s⟩ : C(P.XP i s × P.GP i, P.XP i s)).comp
    ⟨fun p => (p.2 (), p.1), ((continuous_apply ()).comp continuous_snd).prodMk continuous_fst⟩

/-- The analytic tensor as a bundled map on two-block tuples. -/
def tXAnC (i j : ℕ) (s : SimplexCategoryᵒᵖ) :
    C(Unit × (∀ b : Bool, P.XP (cond b i j) s), P.XP (i + j) s) :=
  (⟨fun p : P.XP i s × P.XP j s => tXAn p.1 p.2, continuous_tXAn i j s⟩ : C(P.XP i s × P.XP j s, P.XP (i + j) s)).comp
    ⟨fun p => (p.2 true, p.2 false),
      ((continuous_apply true).comp continuous_snd).prodMk ((continuous_apply false).comp continuous_snd)⟩

/-- The analytic symmetry lift as a bundled map on two-block tuples. -/
def sigAnC (i j : ℕ) (s : SimplexCategoryᵒᵖ) :
    C(Unit × (∀ b : Bool, P.XP (cond b i j) s), P.GP (i + j)) :=
  (⟨fun p : P.XP i s × P.XP j s => sigAn p.1 p.2, continuous_sigAn i j s⟩ : C(P.XP i s × P.XP j s, P.GP (i + j))).comp
    ⟨fun p => (p.2 true, p.2 false),
      ((continuous_apply true).comp continuous_snd).prodMk ((continuous_apply false).comp continuous_snd)⟩

end GradedPermCat

namespace BlockPres

open GradedPermCat

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P)

/-- One rank. -/
abbrev r1 (i : ℕ) : Unit → ℕ := fun _ => i

/-- Two ranks. -/
abbrev r2 (i j : ℕ) : Bool → ℕ := fun b => cond b i j

/-- Three ranks. -/
abbrev r3 (i j k : ℕ) : Option Bool → ℕ := fun o => Option.elim o i fun b => cond b j k

/-- A pair over two ranks. -/
abbrev pr {T : ℕ → Type} {i j : ℕ} (x : T i) (y : T j) : ∀ b, T (r2 i j b) :=
  fun b => Bool.rec (motive := fun b => T (r2 i j b)) y x b

/-- A triple over three ranks. -/
abbrev tr {T : ℕ → Type} {i j k : ℕ} (x : T i) (y : T j) (z : T k) : ∀ o, T (r3 i j k o) :=
  fun o => Option.rec (motive := fun o => T (r3 i j k o)) x (fun b => Bool.rec (motive := fun b => T (r3 i j k (some b))) z y b) o

/-! ### The simplicial maps -/

/-- The analytic action as a simplicial map out of the block product `G_i ×ₖ Zⁱ`. -/
def actMap (i : ℕ) : B.BP (r1 i) (P.GP i) ⟶ anSO (P.X i) :=
  B.opMap (r := r1 i) (K := P.GP i) i (fun s => actAnC i (op s))
    (fun θ g x => (opAn_actAn θ.op (x ()) g).symm)

/-- The analytic tensor as a simplicial map out of the two-block product. -/
def tXMap (i j : ℕ) : B.BP (r2 i j) Unit ⟶ anSO (P.X (i + j)) :=
  B.opMap (r := r2 i j) (K := Unit) (i + j) (fun s => tXAnC i j (op s))
    (fun θ _ x => (opAn_tXAn θ.op (x true) (x false)).symm)

/-- The analytic symmetry lift as a simplicial map to the constant `G_{i+j}`. -/
def sigMap (i j : ℕ) :
    B.BP (r2 i j) Unit ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of (P.GP (i + j))) :=
  B.opMapc (r := r2 i j) (K := Unit) (P.GP (i + j)) (fun s => sigAnC i j (op s))
    (fun θ _ x => sigAn_opAn θ.op (x true) (x false))

/-! ### The realized maps -/

/-- The realized action. -/
def actR (i : ℕ) (x : B.Xr i) (g : P.GP i) : B.Xr i := B.opR (B.actMap i) g fun _ => x

/-- The realized object tensor. -/
def tXR (i j : ℕ) (x : B.Xr i) (y : B.Xr j) : B.Xr (i + j) := B.opR (B.tXMap i j) () (pr x y)

/-- The realized symmetry lift. -/
def sigR (i j : ℕ) (x : B.Xr i) (y : B.Xr j) : P.GP (i + j) := B.opRc (B.sigMap i j) () (pr x y)

/-- The realized basepoint. -/
def ptR (i : ℕ) : B.Xr i := B.mkR (SimplexCategory.mk 0) (P.ptAn i _) StableAdams.SimplicialSpaceRealization.pt0

variable {B}

theorem actR_mk {i : ℕ} (s : SimplexCategory) (x : P.XP i (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) (g : P.GP i) :
    B.actR i (B.mkR s x t) g = B.mkR s (actAn x g) t := by
  rw [actR, show (fun _ : Unit => B.mkR s x t) = fun b => B.mkR s ((fun _ => x) b) t from rfl, opR_mk]
  exact congrArg (fun z => B.mkR s z t) (B.opMap_bw (r := r1 i) (K := P.GP i) i _ _ s g _)

lemma pr_mk {i j : ℕ} (s : SimplexCategory) (x : P.XP i (op s)) (y : P.XP j (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    (pr (T := B.Xr) (B.mkR s x t) (B.mkR s y t)) =
      fun b => B.mkR s (pr (T := fun n => P.XP n (op s)) x y b) t := by
  funext b; cases b <;> rfl

theorem tXR_mk {i j : ℕ} (s : SimplexCategory) (x : P.XP i (op s)) (y : P.XP j (op s))
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) : B.tXR i j (B.mkR s x t) (B.mkR s y t) = B.mkR s (tXAn x y) t := by
  rw [tXR, pr_mk, opR_mk]
  exact congrArg (fun z => B.mkR s z t) (B.opMap_bw (r := r2 i j) (K := Unit) (i + j) _ _ s () _)

theorem sigR_mk {i j : ℕ} (s : SimplexCategory) (x : P.XP i (op s)) (y : P.XP j (op s))
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) : B.sigR i j (B.mkR s x t) (B.mkR s y t) = sigAn x y := by
  rw [sigR, pr_mk, opRc_mk]
  exact B.opMapc_bw (r := r2 i j) (K := Unit) _ _ _ s () _

/-- The realized basepoint is represented in every simplex. -/
theorem ptR_eq (i : ℕ) (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    B.ptR i = B.mkR s (P.ptAn i (op s)) t := by
  have h := StableAdams.SimplicialSpaceRealization.mk_rel (Z := anSO (P.X i)) (SimplexCategory.const s (SimplexCategory.mk 0) 0)
    (P.ptAn i (op (SimplexCategory.mk 0))) t
  rw [show StableAdams.SimplicialSpaceRealization.simplexMap (SimplexCategory.const s (SimplexCategory.mk 0) 0) t =
    StableAdams.SimplicialSpaceRealization.pt0 from Subsingleton.elim _ _] at h
  show _ = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (P.X i)) s (P.ptAn i (op s)) t)
  rw [← opAn_ptAn (P := P) (i := i) (SimplexCategory.const s (SimplexCategory.mk 0) 0).op]
  exact congrArg WithGeneratedByTopology.equiv.symm h.symm

theorem cast_mkR {i j : ℕ} (h : i = j) (s : SimplexCategory) (x : P.XP i (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    (h ▸ B.mkR s x t : B.Xr j) = B.mkR s (h ▸ x) t := by
  subst h; rfl

/-! ### Common generators -/

theorem common1 {i : ℕ} (x : B.Xr i) : ∃ (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s)
    (x' : P.XP i (op s)), x = B.mkR s x' t := by
  obtain ⟨s, x', t, h⟩ := B.mkR_surjective x
  exact ⟨s, t, x', h.symm⟩

theorem common2 {i j : ℕ} (x : B.Xr i) (y : B.Xr j) :
    ∃ (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) (x' : P.XP i (op s)) (y' : P.XP j (op s)),
      x = B.mkR s x' t ∧ y = B.mkR s y' t := by
  obtain ⟨s, t, z, hz⟩ := B.exists_common (r := r2 i j) () (pr (T := B.Xr) x y)
  exact ⟨s, t, z true, z false, hz true, hz false⟩

theorem common3 {i j k : ℕ} (x : B.Xr i) (y : B.Xr j) (z : B.Xr k) :
    ∃ (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) (x' : P.XP i (op s)) (y' : P.XP j (op s))
      (z' : P.XP k (op s)),
      x = B.mkR s x' t ∧ y = B.mkR s y' t ∧ z = B.mkR s z' t := by
  obtain ⟨s, t, w, hw⟩ := B.exists_common (r := r3 i j k) () (tr (T := B.Xr) x y z)
  exact ⟨s, t, w none, w (some true), w (some false), hw none, hw (some true), hw (some false)⟩

end BlockPres

end

end StableAdams.AlgebraicPermutativeCategories
