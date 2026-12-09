module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.Pushout
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.Topology.Category.CGWH.Colimits
public import StableAdams.Topology.Category.CGWH.SequentialColimit
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stages of the skeletal filtration (`proper-simplicial-skeletal-coend`, part 3)

For a proper simplicial CGWH space `Z` (`IsCGWHSimplicial Z`, `IsProperSimplicialSpace Z`):

* `isClosedHEP_degenUnion`: the latching inclusion `Lₙ Z ⊂ Zₙ` is closed HEP (from properness);
* `isClosedHEP_attachSet`: `P_n(Z) ⊂ Zₙ × Δⁿ` is closed HEP (product-union with `∂Δⁿ`);
* `isClosedEmbedding_stage`: `Q_{n-1}(Z) → Q_n(Z)` is a closed embedding;
* `cgwh_QT`: every `Q_n(Z)` is compactly generated weak Hausdorff;
* `qDiag` / `qCocone` / **`isColimit_qCocone`**: `Q(Z)` is the ordinary sequential colimit (weak
  union) of the closed stages `Q_n(Z)` in `TopCat`;
* **`cgwh_Q`**: `Q(Z)` is CGWH, and **`qkHomeo : Q_k(Z) ≃ₜ Q(Z)`** is the identity: no reflection or
  topology change.
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}}

open StableAdams.ArithmeticFractureSquare.NDR

/-- Transfer of HEP from an embedding to its range. -/
theorem hasHEP_range {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] (j : C(A, X))
    (hj : StableAdams.ArithmeticFractureSquare.Telescope.HasHEP.{u} j) :
    StableAdams.ArithmeticFractureSquare.Telescope.HasHEP.{u} (incl (Set.range j)) := by
  intro W _ g H hH
  let e : C(A, Set.range j) := ⟨fun x => ⟨j x, x, rfl⟩, Continuous.subtype_mk j.continuous _⟩
  obtain ⟨G, hG0, hGj⟩ := hj W g (H.comp (e.prodMap (ContinuousMap.id I))) fun x => hH (e x)
  refine ⟨G, hG0, fun s t => ?_⟩
  obtain ⟨x, hx⟩ := s.2
  have hs : s = e x := Subtype.ext hx.symm
  rw [hs]
  exact hGj x t

theorem isClosedHEP_degenUnion (hZ : IsCGWHSimplicial Z) (hP : IsProperSimplicialSpace Z) (n : ℕ) :
    IsClosedHEP.{u} (degenUnion Z n) := by
  rw [← range_latchMap]
  exact ⟨(isClosedEmbedding_latchMap n hZ).isClosed_range, hasHEP_range (latchMap Z n).hom (hP n).2⟩

theorem isClosedHEP_attachSet (hZ : IsCGWHSimplicial Z) (hP : IsProperSimplicialSpace Z) (n : ℕ) :
    IsClosedHEP.{u} (attachSet Z n) :=
  isClosedHEP_coordUnion_bdry (isClosedHEP_degenUnion hZ hP n) _

theorem truncMap_eq_skel (hZ : IsCGWHSimplicial Z) (n : ℕ) :
    (truncMap Z (by omega : (n : ℤ) - 1 ≤ n) : QT Z ((n : ℤ) - 1) → QT Z n) =
      skelHomeo hZ n ∘ Pushout.inX (phi hZ n) := rfl

/-- **The stage inclusion `Q_{n-1} → Q_n` is a closed embedding.** -/
theorem isClosedEmbedding_stage (hZ : IsCGWHSimplicial Z) (n : ℕ) :
    IsClosedEmbedding (truncMap Z (by omega : (n : ℤ) - 1 ≤ n)) := by
  rw [truncMap_eq_skel hZ n]
  exact (skelHomeo hZ n).isClosedEmbedding.comp
    (Pushout.isClosedEmbedding_inX (isClosed_attachSet hZ n))

/-! ### Compact generation and weak Hausdorffness -/

/-- Compactly generated weak Hausdorff spaces. -/
structure IsCGWH (X : Type u) [TopologicalSpace X] : Prop where
  cg : UCompactlyGeneratedSpace.{u} X
  wh : WH X

theorem isCGWH_of_isEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] : IsCGWH X where
  cg := uCompactlyGeneratedSpace_of_isClosed fun s _ => by
    rw [Set.eq_empty_of_isEmpty s]; exact isClosed_empty
  wh K f := by
    rw [Set.range_eq_empty_iff.2]
    · exact isClosed_empty
    · exact ⟨fun k => isEmptyElim (f k)⟩

theorem isCGWH_of_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : IsCGWH X) : IsCGWH Y where
  cg := by
    haveI := h.cg
    exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.coinduced_eq.symm
  wh := StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.IsWeakHausdorff.of_homeomorph e h.wh

theorem isCGWH_prod_Δ {X : Type u} [TopologicalSpace X] (h : IsCGWH X) (n : SimplexCategory) :
    IsCGWH (X × Δ.{u} n) where
  cg := by
    haveI := h.cg
    haveI : IsGeneratedBy tests.{u} X :=
      (StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_iff_uCompactlyGeneratedSpace.{u} X).2 inferInstance
    haveI := isGeneratedBy_prod_Δ X n
    exact (StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_iff_uCompactlyGeneratedSpace.{u} _).1 inferInstance
  wh := StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff.prod h.wh StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.isWeakHausdorff_of_t2

theorem isEmpty_QT_of_neg {N : ℤ} (hN : N < 0) : IsEmpty (QT Z N) :=
  ⟨fun x => by
    obtain ⟨n, hn, -, -, -⟩ := mkT_surjective N x
    omega⟩

theorem cgwh_QT_succ (hZ : IsCGWHSimplicial Z) (hP : IsProperSimplicialSpace Z) (n : ℕ)
    (h : IsCGWH (QT Z ((n : ℤ) - 1))) : IsCGWH (QT Z n) := by
  have hB : IsCGWH (Z.obj (op (SimplexCategory.mk n)) × Δ.{u} (SimplexCategory.mk n)) :=
    isCGWH_prod_Δ ⟨hZ.cg _, hZ.wh _⟩ _
  haveI := hB.cg
  haveI := h.cg
  refine isCGWH_of_homeomorph (skelHomeo hZ n) ⟨?_, ?_⟩
  · exact Pushout.uCompactlyGeneratedSpace_pushout (f := phi hZ n)
  · exact Pushout.isWeakHausdorff_pushout hB.wh h.wh (isClosedHEP_attachSet hZ hP n)

/-- **Every `Q_n(Z)` is CGWH.** -/
theorem cgwh_QT (hZ : IsCGWHSimplicial Z) (hP : IsProperSimplicialSpace Z) :
    ∀ n : ℕ, IsCGWH (QT Z n) := by
  intro n
  induction n with
  | zero =>
    refine cgwh_QT_succ hZ hP 0 ?_
    haveI : IsEmpty (QT Z (((0 : ℕ) : ℤ) - 1)) := isEmpty_QT_of_neg (by omega)
    exact isCGWH_of_isEmpty _
  | succ n ih =>
    refine cgwh_QT_succ hZ hP (n + 1) ?_
    have : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    rw [this]
    exact ih

/-! ### `Q(Z)` is the weak union of its stages -/

variable (Z) in
/-- The sequential diagram of stages `Q_0 → Q_1 → ⋯`. -/
def qDiag : ℕ ⥤ TopCat.{u} where
  obj n := TopCat.of (QT Z n)
  map {i j} f := TopCat.ofHom (truncMap Z (by exact_mod_cast leOfHom f))
  map_id n := by ext x; exact truncMap_refl x
  map_comp f g := by
    ext x
    exact (truncMap_trans (Z := Z) (by exact_mod_cast leOfHom f) (by exact_mod_cast leOfHom g) x).symm

variable (Z) in
/-- The cocone of stage inclusions into `Q(Z)`. -/
def qCocone : Cocone (qDiag Z) where
  pt := TopCat.of (Q Z)
  ι := { app := fun n => TopCat.ofHom (truncToQ Z n)
         naturality := fun i j f => by
           ext x
           exact truncToQ_truncMap (Z := Z) (by exact_mod_cast leOfHom f) x }

theorem qCocone_mkT_le (s : Cocone (qDiag Z)) {a b : ℕ} (hab : a ≤ b) (k : SimplexCategory)
    (hk : (k.len : ℤ) ≤ a) (z : Z.obj (op k)) (t : Δ.{u} k) :
    s.ι.app a (mkT a k hk z t) = s.ι.app b (mkT b k (le_trans hk (by exact_mod_cast hab)) z t) := by
  have := s.w (homOfLE hab)
  rw [← this]
  rfl

/-- **`Q(Z)` is the ordinary colimit of its stages** (exact weak union topology). -/
def isColimit_qCocone : IsColimit (qCocone Z) where
  desc s := TopCat.ofHom (lift (Z := Z)
    (fun k => ⟨fun p => s.ι.app k.len (mkT k.len k le_rfl p.1 p.2),
      (s.ι.app k.len).hom.continuous.comp (continuous_mkT _ k _)⟩) fun {m n} α z t => by
      change s.ι.app m.len (mkT m.len m le_rfl (Z.map α.op z) t) =
        s.ι.app n.len (mkT n.len n le_rfl z (simplexMap α t))
      rw [qCocone_mkT_le s (le_max_left m.len n.len), qCocone_mkT_le s (le_max_right m.len n.len),
        mkT_rel])
  fac s n := by
    ext x
    obtain ⟨k, hk, z, t, rfl⟩ := mkT_surjective _ x
    change s.ι.app k.len (mkT k.len k le_rfl z t) = s.ι.app n (mkT n k hk z t)
    exact qCocone_mkT_le s (by exact_mod_cast hk) k le_rfl z t
  uniq s m hm := by
    ext x
    obtain ⟨k, z, t, rfl⟩ := mk_surjective x
    have := ConcreteCategory.congr_hom (hm k.len) (mkT k.len k le_rfl z t)
    exact this

theorem isClosedEmbedding_truncMap_congr {N1 N2 M : ℤ} (e : N1 = N2) (h1 : N1 ≤ M) (h2 : N2 ≤ M)
    (h : IsClosedEmbedding (truncMap Z h1)) : IsClosedEmbedding (truncMap Z h2) := by
  subst e; exact h

theorem isClosedEmbedding_qDiag (hZ : IsCGWHSimplicial Z) (n : ℕ) :
    IsClosedEmbedding ((qDiag Z).map (homOfLE (Nat.le_succ n))) :=
  isClosedEmbedding_truncMap_congr (by push_cast; ring) _ (by push_cast; omega)
    (isClosedEmbedding_stage hZ (n + 1))

/-- **`Q(Z)` is CGWH.** -/
theorem cgwh_Q (hZ : IsCGWHSimplicial Z) (hP : IsProperSimplicialSpace Z) : IsCGWH (Q Z) where
  cg := StableAdams.GammaSpaceHomotopyTheory.TopModel.uCompactlyGeneratedSpace_of_isColimit (F := qDiag Z)
    (fun n => (cgwh_QT hZ hP n).cg) (c := qCocone Z) isColimit_qCocone
  wh := StableAdams.GammaSpaceHomotopyTheory.TopModel.isWeakHausdorff_of_isColimit (OrderIso.refl ℕ)
    (fun n => isClosedEmbedding_qDiag hZ n) (fun n => (cgwh_QT hZ hP n).wh) isColimit_qCocone

/-- **`Q_k(Z) = Q(Z)`**: for a proper simplicial CGWH space the kification changes nothing. -/
def qkHomeo (hZ : IsCGWHSimplicial Z) (hP : IsProperSimplicialSpace Z) : Qk Z ≃ₜ Q Z :=
  haveI := (cgwh_Q hZ hP).cg
  haveI : IsGeneratedBy tests.{u} (Q Z) :=
    (StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_iff_uCompactlyGeneratedSpace.{u} _).2 inferInstance
  IsGeneratedBy.homeomorph (X := tests.{u}) (Y := Q Z)

theorem qkHomeo_apply (hZ : IsCGWHSimplicial Z) (hP : IsProperSimplicialSpace Z) (x : Qk Z) :
    qkHomeo hZ hP x = WithGeneratedByTopology.equiv x := rfl

end StableAdams.SimplicialSpaceRealization
