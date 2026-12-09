module

public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.Topology.CWComplex.Classical.Cylinder
import StableAdams.Topology.CWComplex.Classical.SubcomplexLattice
import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting

@[expose] public section

/-!
# Triad lifting against weak equivalences and the Whitehead theorem for CW triads

* `triad_relative_weak_equivalence_lifting`: for a (relative) CW complex `C` in a Hausdorff space
  with subcomplexes `A, B, D`, and a map of ordinary triads `f : (X; X₀, X₁) → (Y; Y₀, Y₁)` which is
  a weak homotopy equivalence on the whole spaces, on `X₀ → Y₀`, on `X₁ → Y₁` and on
  `X₀ ∩ X₁ → Y₀ ∩ Y₁`, a triad map `g : (C; A, B) → (Y; Y₀, Y₁)`, a map `a : D → X` respecting
  the induced subspaces and a homotopy `H_D : f a ≃ g|_D` respecting them at every time lift to a
  triad map `h` and triad homotopy `H : f h ≃ g` restricting on `D` to `a` and `H_D` exactly.
  Four relative liftings (`relative_cw_weak_equivalence_homotopy_lifting` on nested subcomplex
  pairs `relCWOfNested`): over `A ∩ B` relative to `D ∩ A ∩ B`, over `A` relative to
  `(D ∩ A) ∪ (A ∩ B)`, over `B` relative to `(D ∩ B) ∪ (A ∩ B)`, and over `C` relative to
  `D ∪ A ∪ B`, the boundary data glued by closed pasting.
* `cw_triad_weak_equivalence_whitehead`: a map of Hausdorff CW triads which is a weak equivalence
  on the whole complexes, on both subcomplexes and on their intersection is a triad homotopy
  equivalence, with inverse and both homotopies preserving the subcomplexes at every time.
* `whitehead_cw`: the ordinary Whitehead theorem for Hausdorff CW complexes.

No finiteness of cells or dimension is assumed; all subcomplexes may be empty.
-/

open scoped unitInterval Topology ContinuousMap
open Set Topology RelCWComplex StableAdams.ArithmeticFractureSquare.CWCylinder

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.Serre

section Restrict

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The restriction-corestriction `X₀ → Y₀` of `f : X → Y` along `f(X₀) ⊆ Y₀`, with the subspace
topologies. -/
def triadRestrict (f : C(X, Y)) (S : Set X) (T : Set Y) (h : MapsTo f S T) : C(S, T) :=
  ⟨h.restrict f S T, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp]
theorem triadRestrict_apply_coe (f : C(X, Y)) (S : Set X) (T : Set Y) (h : MapsTo f S T)
    (x : S) : (triadRestrict f S T h x : Y) = f x := rfl

/-- A map between empty spaces is a cubical weak homotopy equivalence. -/
theorem isCubicalWeakEquivalence_of_isEmpty [IsEmpty X] [IsEmpty Y] (p : C(X, Y)) :
    IsCubicalWeakEquivalence p :=
  ⟨fun b => isEmptyElim b, fun e => isEmptyElim e, fun _ e => isEmptyElim e⟩

end Restrict

section Stages

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] {C K : Set Z} [RelCWComplex C K]
  {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

omit [T2Space Z] in
theorem isClosed_setOf_mem_subcomplex (E : Subcomplex C) :
    IsClosed {c : C | (c : Z) ∈ (E : Set Z)} :=
  E.closed.preimage continuous_subtype_val

omit [T2Space Z] in
theorem isClosed_univ_prod_setOf_mem_subcomplex (E : Subcomplex C) :
    IsClosed (univ ×ˢ {c : C | (c : Z) ∈ (E : Set Z)} : Set (I × C)) :=
  isClosed_univ.prod (isClosed_setOf_mem_subcomplex E)

/-- One relative lifting stage through a restriction `X' → Y'` of `f`, over the nested subcomplex
pair `E ≤ F`. Data and output are total functions on `C`, continuous on the relevant subcomplex;
the output agrees with the input on `E` and off `F`. -/
theorem stage_lift (f : C(X, Y)) {X' : Set X} {Y' : Set Y} (hXY : MapsTo f X' Y')
    (hw : IsCubicalWeakEquivalence (triadRestrict f X' Y' hXY))
    {E F : Subcomplex C} (hEF : E ≤ F) (g : C(C, Y)) (hg : ∀ c : C, (c : Z) ∈ (F : Set Z) → g c ∈ Y')
    (a : C → X) (Γ : I × C → Y)
    (ha : ContinuousOn a {c : C | (c : Z) ∈ (E : Set Z)})
    (hΓ : ContinuousOn Γ (univ ×ˢ {c : C | (c : Z) ∈ (E : Set Z)}))
    (haX : ∀ c : C, (c : Z) ∈ (E : Set Z) → a c ∈ X')
    (hΓY : ∀ (t : I) (c : C), (c : Z) ∈ (E : Set Z) → Γ (t, c) ∈ Y')
    (hΓ0 : ∀ c : C, (c : Z) ∈ (E : Set Z) → Γ (0, c) = f (a c))
    (hΓ1 : ∀ c : C, (c : Z) ∈ (E : Set Z) → Γ (1, c) = g c) :
    ∃ (h : C → X) (H : I × C → Y), ContinuousOn h {c : C | (c : Z) ∈ (F : Set Z)} ∧
      ContinuousOn H (univ ×ˢ {c : C | (c : Z) ∈ (F : Set Z)}) ∧
      (∀ c : C, (c : Z) ∈ (F : Set Z) → h c ∈ X') ∧
      (∀ (t : I) (c : C), (c : Z) ∈ (F : Set Z) → H (t, c) ∈ Y') ∧
      (∀ c : C, (c : Z) ∈ (F : Set Z) → H (0, c) = f (h c)) ∧
      (∀ c : C, (c : Z) ∈ (F : Set Z) → H (1, c) = g c) ∧
      (∀ c : C, ((c : Z) ∉ (F : Set Z) ∨ (c : Z) ∈ (E : Set Z)) → h c = a c) ∧
      (∀ (t : I) (c : C), ((c : Z) ∉ (F : Set Z) ∨ (c : Z) ∈ (E : Set Z)) →
        H (t, c) = Γ (t, c)) := by
  classical
  let _ : RelCWComplex (F : Set Z) (E : Set Z) := relCWOfNested hEF
  have hFC : ∀ {z : Z}, z ∈ (F : Set Z) → z ∈ C := fun hz => F.subset_complex hz
  have hEF' : ∀ {z : Z}, z ∈ (E : Set Z) → z ∈ (F : Set Z) :=
    fun hz => SetLike.coe_subset_coe.2 hEF hz
  let φ : {z : (F : Set Z) | (z : Z) ∈ (E : Set Z)} → C := fun z => ⟨z.1.1, hFC z.1.2⟩
  have hφ : Continuous φ :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let g' : C((F : Set Z), Y') := ⟨fun z => ⟨g ⟨z.1, hFC z.2⟩, hg _ z.2⟩,
    (g.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let a' : C({z : (F : Set Z) | (z : Z) ∈ (E : Set Z)}, X') := ⟨fun z => ⟨a (φ z), haX _ z.2⟩,
    (ha.comp_continuous hφ fun z => z.2).subtype_mk _⟩
  let Γ' : ContinuousMap.Homotopy ((triadRestrict f X' Y' hXY).comp a')
      (g'.comp (NDR.incl {z : (F : Set Z) | (z : Z) ∈ (E : Set Z)})) :=
    { toFun := fun q => ⟨Γ (q.1, φ q.2), hΓY _ _ q.2.2⟩
      continuous_toFun := (hΓ.comp_continuous (continuous_fst.prodMk (hφ.comp continuous_snd))
        fun q => ⟨trivial, q.2.2⟩).subtype_mk _
      map_zero_left := fun z => Subtype.ext (hΓ0 _ z.2)
      map_one_left := fun z => Subtype.ext (hΓ1 _ z.2) }
  obtain ⟨h', H', hh', hH'⟩ := relative_cw_weak_equivalence_homotopy_lifting
    (C := (F : Set Z)) (D := (E : Set Z)) _ hw g' a' Γ'
  refine ⟨fun c => if hc : (c : Z) ∈ (F : Set Z) then (h' ⟨c, hc⟩ : X) else a c,
    fun q => if hc : (q.2 : Z) ∈ (F : Set Z) then (H' (q.1, ⟨q.2, hc⟩) : Y) else Γ q,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : ({c : C | (c : Z) ∈ (F : Set Z)}).domRestrict
        (fun c => if hc : (c : Z) ∈ (F : Set Z) then (h' ⟨c, hc⟩ : X) else a c) =
        fun x => (h' ⟨x.1.1, x.2⟩ : X) := funext fun x => dite_eq_left x.2
    rw [this]
    exact continuous_subtype_val.comp
      (h'.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (univ ×ˢ {c : C | (c : Z) ∈ (F : Set Z)}).domRestrict
        (fun q : I × C => if hc : (q.2 : Z) ∈ (F : Set Z) then (H' (q.1, ⟨q.2, hc⟩) : Y)
          else Γ q) =
        fun x => (H' (x.1.1, ⟨x.1.2.1, x.2.2⟩) : Y) := funext fun x => dite_eq_left x.2.2
    rw [this]
    exact continuous_subtype_val.comp (H'.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))
  · intro c hc
    simp only [dite_eq_left hc]
    exact (h' _).2
  · intro t c hc
    simp only [dite_eq_left hc]
    exact (H' _).2
  · intro c hc
    simp only [dite_eq_left hc]
    exact congrArg Subtype.val (H'.apply_zero ⟨c, hc⟩)
  · intro c hc
    simp only [dite_eq_left hc]
    exact congrArg Subtype.val (H'.apply_one ⟨c, hc⟩)
  · rintro c (hc | hc)
    · simp only [dite_eq_right hc]
    · simp only [dite_eq_left (hEF' hc)]
      exact congrArg Subtype.val (hh' ⟨⟨c, hEF' hc⟩, hc⟩)
  · rintro t c (hc | hc)
    · simp only [dite_eq_right hc]
    · simp only [dite_eq_left (hEF' hc)]
      exact congrArg Subtype.val (hH' ⟨⟨c, hEF' hc⟩, hc⟩ t)

/-- The last lifting stage, through `f` itself over `E ≤ ⊤`. -/
theorem stage_lift_top (f : C(X, Y)) (hf : IsCubicalWeakEquivalence f) (E : Subcomplex C)
    (g : C(C, Y)) (a : C → X) (Γ : I × C → Y)
    (ha : ContinuousOn a {c : C | (c : Z) ∈ (E : Set Z)})
    (hΓ : ContinuousOn Γ (univ ×ˢ {c : C | (c : Z) ∈ (E : Set Z)}))
    (hΓ0 : ∀ c : C, (c : Z) ∈ (E : Set Z) → Γ (0, c) = f (a c))
    (hΓ1 : ∀ c : C, (c : Z) ∈ (E : Set Z) → Γ (1, c) = g c) :
    ∃ (h : C(C, X)) (H : ContinuousMap.Homotopy (f.comp h) g),
      (∀ c : C, (c : Z) ∈ (E : Set Z) → h c = a c) ∧
        ∀ (t : I) (c : C), (c : Z) ∈ (E : Set Z) → H (t, c) = Γ (t, c) := by
  let _ : RelCWComplex ((⊤ : Subcomplex C) : Set Z) (E : Set Z) := relCWOfNested le_top
  let ψ : C(C, ((⊤ : Subcomplex C) : Set Z)) := ⟨fun c => ⟨c.1, c.2⟩, by fun_prop⟩
  let ψ' : C(((⊤ : Subcomplex C) : Set Z), C) := ⟨fun c => ⟨c.1, c.2⟩, by fun_prop⟩
  let φ : {z : ((⊤ : Subcomplex C) : Set Z) | (z : Z) ∈ (E : Set Z)} → C :=
    fun z => ⟨z.1.1, z.1.2⟩
  have hφ : Continuous φ :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let a' : C({z : ((⊤ : Subcomplex C) : Set Z) | (z : Z) ∈ (E : Set Z)}, X) :=
    ⟨fun z => a (φ z), ha.comp_continuous hφ fun z => z.2⟩
  let Γ' : ContinuousMap.Homotopy (f.comp a')
      ((g.comp ψ').comp (NDR.incl {z : ((⊤ : Subcomplex C) : Set Z) | (z : Z) ∈ (E : Set Z)})) :=
    { toFun := fun q => Γ (q.1, φ q.2)
      continuous_toFun := hΓ.comp_continuous (continuous_fst.prodMk (hφ.comp continuous_snd))
        fun q => ⟨trivial, q.2.2⟩
      map_zero_left := fun z => hΓ0 _ z.2
      map_one_left := fun z => hΓ1 _ z.2 }
  obtain ⟨h', H', hh', hH'⟩ := relative_cw_weak_equivalence_homotopy_lifting
    (C := ((⊤ : Subcomplex C) : Set Z)) (D := (E : Set Z)) f hf (g.comp ψ') a' Γ'
  refine ⟨h'.comp ψ,
    { toFun := fun q => H' (q.1, ψ q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun c => H'.apply_zero (ψ c)
      map_one_left := fun c => H'.apply_one (ψ c) }, fun c hc => hh' ⟨ψ c, hc⟩,
    fun t c hc => hH' ⟨ψ c, hc⟩ t⟩

end Stages

/-! ### The triad lifting theorem -/

section Triad

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] {C K : Set Z} [RelCWComplex C K]
  {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Relative triad lifting against a weak equivalence of triads.**
Let `C` be a (relative) CW complex in a Hausdorff
space with subcomplexes `A, B, D` (arbitrary cells; any of them may be empty), and let
`f : (X; X₀, X₁) → (Y; Y₀, Y₁)` be a map of ordinary triads of arbitrary spaces whose restrictions
`X → Y`, `X₀ → Y₀`, `X₁ → Y₁` and `X₀ ∩ X₁ → Y₀ ∩ Y₁` are cubical weak homotopy equivalences.
Given a triad map `g : (C; A, B) → (Y; Y₀, Y₁)`, a map `a : D → X` sending `D ∩ A` into `X₀` and
`D ∩ B` into `X₁`, and a homotopy `H_D : f a ≃ g|_D` keeping `D ∩ A` in `Y₀` and `D ∩ B` in `Y₁` at
every time, there are a triad map `h : (C; A, B) → (X; X₀, X₁)` and a homotopy `H : f h ≃ g`
keeping `A` in `Y₀` and `B` in `Y₁` at every time, with `h|_D = a` and `H|_{I × D} = H_D`. -/
theorem triad_relative_weak_equivalence_lifting (f : C(X, Y)) {X₀ X₁ : Set X} {Y₀ Y₁ : Set Y}
    (h₀ : MapsTo f X₀ Y₀) (h₁ : MapsTo f X₁ Y₁) (hf : IsCubicalWeakEquivalence f)
    (hf₀ : IsCubicalWeakEquivalence (triadRestrict f X₀ Y₀ h₀))
    (hf₁ : IsCubicalWeakEquivalence (triadRestrict f X₁ Y₁ h₁))
    (hf₀₁ : IsCubicalWeakEquivalence (triadRestrict f (X₀ ∩ X₁) (Y₀ ∩ Y₁) (h₀.inter_inter h₁)))
    (A B D : Subcomplex C) (g : C(C, Y))
    (hgA : ∀ c : C, (c : Z) ∈ (A : Set Z) → g c ∈ Y₀)
    (hgB : ∀ c : C, (c : Z) ∈ (B : Set Z) → g c ∈ Y₁)
    (a : C({c : C | (c : Z) ∈ (D : Set Z)}, X))
    (haA : ∀ d : {c : C | (c : Z) ∈ (D : Set Z)}, ((d : C) : Z) ∈ (A : Set Z) → a d ∈ X₀)
    (haB : ∀ d : {c : C | (c : Z) ∈ (D : Set Z)}, ((d : C) : Z) ∈ (B : Set Z) → a d ∈ X₁)
    (H_D : ContinuousMap.Homotopy (f.comp a) (g.comp (NDR.incl {c : C | (c : Z) ∈ (D : Set Z)})))
    (hHA : ∀ (t : I) (d : {c : C | (c : Z) ∈ (D : Set Z)}), ((d : C) : Z) ∈ (A : Set Z) →
      H_D (t, d) ∈ Y₀)
    (hHB : ∀ (t : I) (d : {c : C | (c : Z) ∈ (D : Set Z)}), ((d : C) : Z) ∈ (B : Set Z) →
      H_D (t, d) ∈ Y₁) :
    ∃ (h : C(C, X)) (H : ContinuousMap.Homotopy (f.comp h) g),
      (∀ c : C, (c : Z) ∈ (A : Set Z) → h c ∈ X₀) ∧ (∀ c : C, (c : Z) ∈ (B : Set Z) → h c ∈ X₁) ∧
      (∀ (t : I) (c : C), (c : Z) ∈ (A : Set Z) → H (t, c) ∈ Y₀) ∧
      (∀ (t : I) (c : C), (c : Z) ∈ (B : Set Z) → H (t, c) ∈ Y₁) ∧
      (∀ d : {c : C | (c : Z) ∈ (D : Set Z)}, h (NDR.incl _ d) = a d) ∧
      ∀ (d : {c : C | (c : Z) ∈ (D : Set Z)}) (t : I), H (t, NDR.incl _ d) = H_D (t, d) := by
  classical
  have cl := isClosed_setOf_mem_subcomplex (C := C)
  -- the boundary data, extended to total functions on `C`
  let a₀ : C → X := fun c =>
    if hc : (c : Z) ∈ (D : Set Z) then a ⟨c, hc⟩ else (hf.1 (g c)).choose
  let Γ₀ : I × C → Y := fun q =>
    if hc : (q.2 : Z) ∈ (D : Set Z) then H_D (q.1, ⟨q.2, hc⟩) else g q.2
  have ha₀D : ∀ c : C, ∀ hc : (c : Z) ∈ (D : Set Z), a₀ c = a ⟨c, hc⟩ :=
    fun c hc => dite_eq_left hc
  have hΓ₀D : ∀ (t : I) (c : C), ∀ hc : (c : Z) ∈ (D : Set Z), Γ₀ (t, c) = H_D (t, ⟨c, hc⟩) :=
    fun t c hc => dite_eq_left hc
  have ha₀ : ContinuousOn a₀ {c : C | (c : Z) ∈ (D : Set Z)} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : ({c : C | (c : Z) ∈ (D : Set Z)}).domRestrict a₀ = a := funext fun x => dite_eq_left x.2
    rw [this]; exact a.continuous
  have hΓ₀ : ContinuousOn Γ₀ (univ ×ˢ {c : C | (c : Z) ∈ (D : Set Z)}) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (univ ×ˢ {c : C | (c : Z) ∈ (D : Set Z)}).domRestrict Γ₀ =
        fun x => H_D (x.1.1, ⟨x.1.2, x.2.2⟩) := funext fun x => dite_eq_left x.2.2
    rw [this]
    exact H_D.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have hΓ₀0 : ∀ c : C, (c : Z) ∈ (D : Set Z) → Γ₀ (0, c) = f (a₀ c) := fun c hc => by
    rw [hΓ₀D _ _ hc, ha₀D _ hc]; exact H_D.apply_zero _
  have hΓ₀1 : ∀ c : C, (c : Z) ∈ (D : Set Z) → Γ₀ (1, c) = g c := fun c hc => by
    rw [hΓ₀D _ _ hc]; exact H_D.apply_one _
  -- (i) over `A ∩ B` relative to `D ∩ A ∩ B`, through `X₀ ∩ X₁ → Y₀ ∩ Y₁`
  obtain ⟨k, κ, hk, hκ, hkX, hκY, hκ0, hκ1, hka, hκΓ⟩ := stage_lift f (h₀.inter_inter h₁) hf₀₁
    (inf_le_right : D ⊓ (A ⊓ B) ≤ A ⊓ B) g (fun c hc => ⟨hgA c hc.1, hgB c hc.2⟩) a₀ Γ₀
    (ha₀.mono fun c hc => hc.1) (hΓ₀.mono fun q hq => ⟨trivial, hq.2.1⟩)
    (fun c hc => by rw [ha₀D _ hc.1]; exact ⟨haA _ hc.2.1, haB _ hc.2.2⟩)
    (fun t c hc => by rw [hΓ₀D _ _ hc.1]; exact ⟨hHA _ _ hc.2.1, hHB _ _ hc.2.2⟩)
    (fun c hc => hΓ₀0 c hc.1) (fun c hc => hΓ₀1 c hc.1)
  have hkDA : ∀ c : C, (c : Z) ∈ (D : Set Z) → (c : Z) ∈ (A : Set Z) → k c = a₀ c ∧
      ∀ t, κ (t, c) = Γ₀ (t, c) := fun c hD hA => by
    have : (c : Z) ∉ ((A ⊓ B : Subcomplex C) : Set Z) ∨
        (c : Z) ∈ ((D ⊓ (A ⊓ B) : Subcomplex C) : Set Z) := by
      by_cases hB : (c : Z) ∈ (B : Set Z)
      · exact Or.inr ⟨hD, hA, hB⟩
      · exact Or.inl fun h => hB h.2
    exact ⟨hka c this, fun t => hκΓ t c this⟩
  have hkDB : ∀ c : C, (c : Z) ∈ (D : Set Z) → (c : Z) ∈ (B : Set Z) → k c = a₀ c ∧
      ∀ t, κ (t, c) = Γ₀ (t, c) := fun c hD hB => by
    have : (c : Z) ∉ ((A ⊓ B : Subcomplex C) : Set Z) ∨
        (c : Z) ∈ ((D ⊓ (A ⊓ B) : Subcomplex C) : Set Z) := by
      by_cases hA : (c : Z) ∈ (A : Set Z)
      · exact Or.inr ⟨hD, hA, hB⟩
      · exact Or.inl fun h => hA h.1
    exact ⟨hka c this, fun t => hκΓ t c this⟩
  have hkD : ∀ c : C, (c : Z) ∈ (D : Set Z) → (c : Z) ∉ (A : Set Z) → k c = a₀ c ∧
      ∀ t, κ (t, c) = Γ₀ (t, c) := fun c _ hA => by
    have : (c : Z) ∉ ((A ⊓ B : Subcomplex C) : Set Z) ∨
        (c : Z) ∈ ((D ⊓ (A ⊓ B) : Subcomplex C) : Set Z) := Or.inl fun h => hA h.1
    exact ⟨hka c this, fun t => hκΓ t c this⟩
  -- (ii) over `A` relative to `(D ∩ A) ∪ (A ∩ B)`, through `X₀ → Y₀`
  obtain ⟨p, P, hp, hP, hpX, hPY, hP0, hP1, hpk, hPκ⟩ := stage_lift f h₀ hf₀
    (sup_le inf_le_right inf_le_left : D ⊓ A ⊔ A ⊓ B ≤ A) g hgA k κ
    (((ha₀.mono (t := {c : C | (c : Z) ∈ ((D ⊓ A : Subcomplex C) : Set Z)})
      fun c hc => hc.1).congr fun c hc => (hkDA c hc.1 hc.2).1).union_of_isClosed hk
      (cl _) (cl _))
    (by
      rw [show {c : C | (c : Z) ∈ ((D ⊓ A ⊔ A ⊓ B : Subcomplex C) : Set Z)} =
        {c : C | (c : Z) ∈ ((D ⊓ A : Subcomplex C) : Set Z)} ∪
          {c : C | (c : Z) ∈ ((A ⊓ B : Subcomplex C) : Set Z)} from rfl, prod_union]
      exact ((hΓ₀.mono
        (t := Set.univ ×ˢ {c : C | (c : Z) ∈ ((D ⊓ A : Subcomplex C) : Set Z)})
        fun q hq => ⟨trivial, hq.2.1⟩).congr fun q hq =>
        (hkDA q.2 hq.2.1 hq.2.2).2 q.1).union_of_isClosed hκ
          (isClosed_univ_prod_setOf_mem_subcomplex _) (isClosed_univ_prod_setOf_mem_subcomplex _))
    (by
      rintro c (⟨hD, hA⟩ | hAB)
      · rw [(hkDA c hD hA).1, ha₀D _ hD]; exact haA _ hA
      · exact (hkX c hAB).1)
    (by
      rintro t c (⟨hD, hA⟩ | hAB)
      · rw [(hkDA c hD hA).2, hΓ₀D _ _ hD]; exact hHA _ _ hA
      · exact (hκY t c hAB).1)
    (by
      rintro c (⟨hD, hA⟩ | hAB)
      · rw [(hkDA c hD hA).2, (hkDA c hD hA).1]; exact hΓ₀0 c hD
      · exact hκ0 c hAB)
    (by
      rintro c (⟨hD, hA⟩ | hAB)
      · rw [(hkDA c hD hA).2]; exact hΓ₀1 c hD
      · exact hκ1 c hAB)
  -- (iii) over `B` relative to `(D ∩ B) ∪ (A ∩ B)`, through `X₁ → Y₁`
  obtain ⟨q, Q, hq, hQ, hqX, hQY, hQ0, hQ1, hqk, hQκ⟩ := stage_lift f h₁ hf₁
    (sup_le inf_le_right inf_le_right : D ⊓ B ⊔ A ⊓ B ≤ B) g hgB k κ
    (((ha₀.mono (t := {c : C | (c : Z) ∈ ((D ⊓ B : Subcomplex C) : Set Z)})
      fun c hc => hc.1).congr fun c hc => (hkDB c hc.1 hc.2).1).union_of_isClosed hk
      (cl _) (cl _))
    (by
      rw [show {c : C | (c : Z) ∈ ((D ⊓ B ⊔ A ⊓ B : Subcomplex C) : Set Z)} =
        {c : C | (c : Z) ∈ ((D ⊓ B : Subcomplex C) : Set Z)} ∪
          {c : C | (c : Z) ∈ ((A ⊓ B : Subcomplex C) : Set Z)} from rfl, prod_union]
      exact ((hΓ₀.mono
        (t := Set.univ ×ˢ {c : C | (c : Z) ∈ ((D ⊓ B : Subcomplex C) : Set Z)})
        fun q hq => ⟨trivial, hq.2.1⟩).congr fun q hq =>
        (hkDB q.2 hq.2.1 hq.2.2).2 q.1).union_of_isClosed hκ
          (isClosed_univ_prod_setOf_mem_subcomplex _) (isClosed_univ_prod_setOf_mem_subcomplex _))
    (by
      rintro c (⟨hD, hB⟩ | hAB)
      · rw [(hkDB c hD hB).1, ha₀D _ hD]; exact haB _ hB
      · exact (hkX c hAB).2)
    (by
      rintro t c (⟨hD, hB⟩ | hAB)
      · rw [(hkDB c hD hB).2, hΓ₀D _ _ hD]; exact hHB _ _ hB
      · exact (hκY t c hAB).2)
    (by
      rintro c (⟨hD, hB⟩ | hAB)
      · rw [(hkDB c hD hB).2, (hkDB c hD hB).1]; exact hΓ₀0 c hD
      · exact hκ0 c hAB)
    (by
      rintro c (⟨hD, hB⟩ | hAB)
      · rw [(hkDB c hD hB).2]; exact hΓ₀1 c hD
      · exact hκ1 c hAB)
  -- agreement of the three stages
  have hpAB : ∀ c : C, (c : Z) ∈ (A : Set Z) → (c : Z) ∈ (B : Set Z) →
      p c = q c ∧ ∀ t, P (t, c) = Q (t, c) := fun c hA hB => by
    have h2 : (c : Z) ∉ (A : Set Z) ∨ (c : Z) ∈ ((D ⊓ A ⊔ A ⊓ B : Subcomplex C) : Set Z) :=
      Or.inr (Or.inr ⟨hA, hB⟩)
    have h3 : (c : Z) ∉ (B : Set Z) ∨ (c : Z) ∈ ((D ⊓ B ⊔ A ⊓ B : Subcomplex C) : Set Z) :=
      Or.inr (Or.inr ⟨hA, hB⟩)
    exact ⟨(hpk c h2).trans (hqk c h3).symm, fun t => (hPκ t c h2).trans (hQκ t c h3).symm⟩
  have hpD : ∀ c : C, (c : Z) ∈ (D : Set Z) → (c : Z) ∈ (A : Set Z) →
      p c = a₀ c ∧ ∀ t, P (t, c) = Γ₀ (t, c) := fun c hD hA => by
    have h2 : (c : Z) ∉ (A : Set Z) ∨ (c : Z) ∈ ((D ⊓ A ⊔ A ⊓ B : Subcomplex C) : Set Z) :=
      Or.inr (Or.inl ⟨hD, hA⟩)
    exact ⟨(hpk c h2).trans (hkDA c hD hA).1, fun t => (hPκ t c h2).trans ((hkDA c hD hA).2 t)⟩
  have hqD : ∀ c : C, (c : Z) ∈ (D : Set Z) → (c : Z) ∉ (A : Set Z) →
      q c = a₀ c ∧ ∀ t, Q (t, c) = Γ₀ (t, c) := fun c hD hA => by
    by_cases hB : (c : Z) ∈ (B : Set Z)
    · have h3 : (c : Z) ∉ (B : Set Z) ∨ (c : Z) ∈ ((D ⊓ B ⊔ A ⊓ B : Subcomplex C) : Set Z) :=
        Or.inr (Or.inl ⟨hD, hB⟩)
      exact ⟨(hqk c h3).trans (hkD c hD hA).1, fun t => (hQκ t c h3).trans ((hkD c hD hA).2 t)⟩
    · exact ⟨(hqk c (Or.inl hB)).trans (hkD c hD hA).1,
        fun t => (hQκ t c (Or.inl hB)).trans ((hkD c hD hA).2 t)⟩
  -- (iv) over `C` relative to `D ∪ A ∪ B`, through `f`
  let a₄ : C → X := fun c => if (c : Z) ∈ (A : Set Z) then p c else q c
  let Γ₄ : I × C → Y := fun x => if (x.2 : Z) ∈ (A : Set Z) then P x else Q x
  have h4D : ∀ c : C, (c : Z) ∈ (D : Set Z) → a₄ c = a₀ c ∧ ∀ t, Γ₄ (t, c) = Γ₀ (t, c) :=
    fun c hD => by
      by_cases hA : (c : Z) ∈ (A : Set Z)
      · simp only [a₄, Γ₄, ite_eq_left hA]; exact hpD c hD hA
      · simp only [a₄, Γ₄, ite_eq_right hA]; exact hqD c hD hA
  have h4A : ∀ c : C, (c : Z) ∈ (A : Set Z) → a₄ c = p c ∧ ∀ t, Γ₄ (t, c) = P (t, c) :=
    fun c hA => ⟨ite_eq_left hA, fun _ => ite_eq_left hA⟩
  have h4B : ∀ c : C, (c : Z) ∈ (B : Set Z) → a₄ c = q c ∧ ∀ t, Γ₄ (t, c) = Q (t, c) :=
    fun c hB => by
      by_cases hA : (c : Z) ∈ (A : Set Z)
      · simp only [a₄, Γ₄, ite_eq_left hA]; exact hpAB c hA hB
      · exact ⟨ite_eq_right hA, fun _ => ite_eq_right hA⟩
  have hU : {c : C | (c : Z) ∈ ((D ⊔ A ⊔ B : Subcomplex C) : Set Z)} =
      ({c : C | (c : Z) ∈ (D : Set Z)} ∪ {c : C | (c : Z) ∈ (A : Set Z)}) ∪
        {c : C | (c : Z) ∈ (B : Set Z)} := rfl
  obtain ⟨h, H, hha, hHΓ⟩ := stage_lift_top f hf (D ⊔ A ⊔ B) g a₄ Γ₄
    (by
      rw [hU]
      exact ((ha₀.congr fun c hc => (h4D c hc).1).union_of_isClosed
        (hp.congr fun c hc => (h4A c hc).1) (cl _) (cl _)).union_of_isClosed
          (hq.congr fun c hc => (h4B c hc).1) ((cl _).union (cl _)) (cl _))
    (by
      rw [hU, prod_union, prod_union]
      have cl' := isClosed_univ_prod_setOf_mem_subcomplex (C := C)
      exact ((hΓ₀.congr fun x hx => (h4D x.2 hx.2).2 x.1).union_of_isClosed
        (hP.congr fun x hx => (h4A x.2 hx.2).2 x.1) (cl' _) (cl' _)).union_of_isClosed
          (hQ.congr fun x hx => (h4B x.2 hx.2).2 x.1) ((cl' _).union (cl' _)) (cl' _))
    (by
      rintro c ((hD | hA) | hB)
      · rw [(h4D c hD).2, (h4D c hD).1]; exact hΓ₀0 c hD
      · rw [(h4A c hA).2, (h4A c hA).1]; exact hP0 c hA
      · rw [(h4B c hB).2, (h4B c hB).1]; exact hQ0 c hB)
    (by
      rintro c ((hD | hA) | hB)
      · rw [(h4D c hD).2]; exact hΓ₀1 c hD
      · rw [(h4A c hA).2]; exact hP1 c hA
      · rw [(h4B c hB).2]; exact hQ1 c hB)
  refine ⟨h, H, fun c hA => ?_, fun c hB => ?_, fun t c hA => ?_, fun t c hB => ?_,
    fun d => ?_, fun d t => ?_⟩
  · rw [hha c (Or.inl (Or.inr hA)), (h4A c hA).1]; exact hpX c hA
  · rw [hha c (Or.inr hB), (h4B c hB).1]; exact hqX c hB
  · rw [hHΓ t c (Or.inl (Or.inr hA)), (h4A c hA).2]; exact hPY t c hA
  · rw [hHΓ t c (Or.inr hB), (h4B c hB).2]; exact hQY t c hB
  · show h d.1 = a d
    rw [hha d.1 (Or.inl (Or.inl d.2)), (h4D d.1 d.2).1, ha₀D _ d.2]
  · show H (t, d.1) = H_D (t, d)
    rw [hHΓ t d.1 (Or.inl (Or.inl d.2)), (h4D d.1 d.2).2, hΓ₀D _ _ d.2]

/-- `triad_relative_weak_equivalence_lifting` for an absolute CW complex `C`. -/
theorem cw_triad_relative_weak_equivalence_lifting {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    {C : Set Z} [CWComplex C] (f : C(X, Y)) {X₀ X₁ : Set X} {Y₀ Y₁ : Set Y}
    (h₀ : MapsTo f X₀ Y₀) (h₁ : MapsTo f X₁ Y₁) (hf : IsCubicalWeakEquivalence f)
    (hf₀ : IsCubicalWeakEquivalence (triadRestrict f X₀ Y₀ h₀))
    (hf₁ : IsCubicalWeakEquivalence (triadRestrict f X₁ Y₁ h₁))
    (hf₀₁ : IsCubicalWeakEquivalence (triadRestrict f (X₀ ∩ X₁) (Y₀ ∩ Y₁) (h₀.inter_inter h₁)))
    (A B D : CWComplex.Subcomplex C) (g : C(C, Y))
    (hgA : ∀ c : C, (c : Z) ∈ (A : Set Z) → g c ∈ Y₀)
    (hgB : ∀ c : C, (c : Z) ∈ (B : Set Z) → g c ∈ Y₁)
    (a : C({c : C | (c : Z) ∈ (D : Set Z)}, X))
    (haA : ∀ d : {c : C | (c : Z) ∈ (D : Set Z)}, ((d : C) : Z) ∈ (A : Set Z) → a d ∈ X₀)
    (haB : ∀ d : {c : C | (c : Z) ∈ (D : Set Z)}, ((d : C) : Z) ∈ (B : Set Z) → a d ∈ X₁)
    (H_D : ContinuousMap.Homotopy (f.comp a) (g.comp (NDR.incl {c : C | (c : Z) ∈ (D : Set Z)})))
    (hHA : ∀ (t : I) (d : {c : C | (c : Z) ∈ (D : Set Z)}), ((d : C) : Z) ∈ (A : Set Z) →
      H_D (t, d) ∈ Y₀)
    (hHB : ∀ (t : I) (d : {c : C | (c : Z) ∈ (D : Set Z)}), ((d : C) : Z) ∈ (B : Set Z) →
      H_D (t, d) ∈ Y₁) :
    ∃ (h : C(C, X)) (H : ContinuousMap.Homotopy (f.comp h) g),
      (∀ c : C, (c : Z) ∈ (A : Set Z) → h c ∈ X₀) ∧ (∀ c : C, (c : Z) ∈ (B : Set Z) → h c ∈ X₁) ∧
      (∀ (t : I) (c : C), (c : Z) ∈ (A : Set Z) → H (t, c) ∈ Y₀) ∧
      (∀ (t : I) (c : C), (c : Z) ∈ (B : Set Z) → H (t, c) ∈ Y₁) ∧
      (∀ d : {c : C | (c : Z) ∈ (D : Set Z)}, h (NDR.incl _ d) = a d) ∧
      ∀ (d : {c : C | (c : Z) ∈ (D : Set Z)}) (t : I), H (t, NDR.incl _ d) = H_D (t, d) :=
  triad_relative_weak_equivalence_lifting f h₀ h₁ hf hf₀ hf₁ hf₀₁ A B D g hgA hgB a haA haB H_D
    hHA hHB

end Triad

/-! ### The Whitehead theorem for CW triads -/

section Whitehead

variable {Z₁ : Type u} {Z₂ : Type v} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
  [T2Space Z₁] [T2Space Z₂] {X : Set Z₁} {Y : Set Z₂} [CWComplex X] [CWComplex Y]

/-- **Whitehead theorem for CW triads.** Let
`f : (X; A, B) → (Y; A', B')` be a map of Hausdorff CW triads (`A, B` subcomplexes of `X`,
`A', B'` subcomplexes of `Y`; arbitrary cells, dimensions and components, and empty subcomplexes
allowed). If `f`, `f|_A : A → A'`, `f|_B : B → B'` and `f|_{A ∩ B} : A ∩ B → A' ∩ B'` are cubical
weak homotopy equivalences, then `f` is the forward map of a homotopy equivalence `e` whose inverse
maps `A'` into `A`, `B'` into `B` (hence `A' ∩ B'` into `A ∩ B`), with homotopies
`H : f g ≃ 1_Y` and `J : g f ≃ 1_X` preserving `A', B'` (resp. `A, B`), hence the intersections,
at every time. -/
theorem cw_triad_weak_equivalence_whitehead (f : C(X, Y)) (A B : CWComplex.Subcomplex X)
    (A' B' : CWComplex.Subcomplex Y)
    (hA : MapsTo f {x : X | (x : Z₁) ∈ (A : Set Z₁)} {y : Y | (y : Z₂) ∈ (A' : Set Z₂)})
    (hB : MapsTo f {x : X | (x : Z₁) ∈ (B : Set Z₁)} {y : Y | (y : Z₂) ∈ (B' : Set Z₂)})
    (hf : IsCubicalWeakEquivalence f)
    (hfA : IsCubicalWeakEquivalence (triadRestrict f _ _ hA))
    (hfB : IsCubicalWeakEquivalence (triadRestrict f _ _ hB))
    (hfAB : IsCubicalWeakEquivalence (triadRestrict f _ _ (hA.inter_inter hB))) :
    ∃ (e : ContinuousMap.HomotopyEquiv X Y)
      (H : ContinuousMap.Homotopy (e.toFun.comp e.invFun) (ContinuousMap.id Y))
      (J : ContinuousMap.Homotopy (e.invFun.comp e.toFun) (ContinuousMap.id X)),
      e.toFun = f ∧
      MapsTo e.invFun {y : Y | (y : Z₂) ∈ (A' : Set Z₂)} {x : X | (x : Z₁) ∈ (A : Set Z₁)} ∧
      MapsTo e.invFun {y : Y | (y : Z₂) ∈ (B' : Set Z₂)} {x : X | (x : Z₁) ∈ (B : Set Z₁)} ∧
      MapsTo e.invFun ({y : Y | (y : Z₂) ∈ (A' : Set Z₂)} ∩ {y : Y | (y : Z₂) ∈ (B' : Set Z₂)})
        ({x : X | (x : Z₁) ∈ (A : Set Z₁)} ∩ {x : X | (x : Z₁) ∈ (B : Set Z₁)}) ∧
      (∀ (t : I) (y : Y), (y : Z₂) ∈ (A' : Set Z₂) → (H (t, y) : Z₂) ∈ (A' : Set Z₂)) ∧
      (∀ (t : I) (y : Y), (y : Z₂) ∈ (B' : Set Z₂) → (H (t, y) : Z₂) ∈ (B' : Set Z₂)) ∧
      (∀ (t : I) (y : Y), (y : Z₂) ∈ (A' : Set Z₂) ∩ (B' : Set Z₂) →
        (H (t, y) : Z₂) ∈ (A' : Set Z₂) ∩ (B' : Set Z₂)) ∧
      (∀ (t : I) (x : X), (x : Z₁) ∈ (A : Set Z₁) → (J (t, x) : Z₁) ∈ (A : Set Z₁)) ∧
      (∀ (t : I) (x : X), (x : Z₁) ∈ (B : Set Z₁) → (J (t, x) : Z₁) ∈ (B : Set Z₁)) ∧
      (∀ (t : I) (x : X), (x : Z₁) ∈ (A : Set Z₁) ∩ (B : Set Z₁) →
        (J (t, x) : Z₁) ∈ (A : Set Z₁) ∩ (B : Set Z₁)) := by
  classical
  -- (1) lifting `1_Y` through `f` with empty base: `g` and `H : f g ≃ 1_Y`
  have hE : IsEmpty {c : Y | (c : Z₂) ∈ ((⊥ : CWComplex.Subcomplex Y) : Set Z₂)} :=
    ⟨fun c => Set.notMem_empty (c.1 : Z₂) c.2⟩
  let a₁ : C({c : Y | (c : Z₂) ∈ ((⊥ : CWComplex.Subcomplex Y) : Set Z₂)}, X) :=
    ⟨isEmptyElim, continuous_of_discreteTopology⟩
  let H₁ : ContinuousMap.Homotopy (f.comp a₁) ((ContinuousMap.id Y).comp
      (NDR.incl {c : Y | (c : Z₂) ∈ ((⊥ : CWComplex.Subcomplex Y) : Set Z₂)})) :=
    { toFun := fun q => isEmptyElim q.2
      continuous_toFun := continuous_of_discreteTopology
      map_zero_left := fun d => isEmptyElim d
      map_one_left := fun d => isEmptyElim d }
  obtain ⟨g, H, hgA, hgB, hHA, hHB, -, -⟩ := cw_triad_relative_weak_equivalence_lifting f hA hB hf
    hfA hfB hfAB A' B' ⊥ (ContinuousMap.id Y) (fun _ hc => hc) (fun _ hc => hc) a₁
    (fun d => isEmptyElim d) (fun d => isEmptyElim d) H₁ (fun _ d => isEmptyElim d)
    (fun _ d => isEmptyElim d)
  -- (2) lifting on the cylinder `X × I` relative to `X × ∂I`
  let pr : C((X ×ˢ (univ : Set I) : Set (Z₁ × I)), X) :=
    ⟨fun c => ⟨c.1.1, c.2.1⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let G : C((X ×ˢ (univ : Set I) : Set (Z₁ × I)), Y) :=
    ⟨fun c => H (c.1.2, f (pr c)),
      H.continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
        (f.continuous.comp pr.continuous))⟩
  let S := {c : (X ×ˢ (univ : Set I) : Set (Z₁ × I)) |
    (c : Z₁ × I) ∈ ((endsSubcomplex X : CWComplex.Subcomplex _) : Set (Z₁ × I))}
  have hS : ∀ d : S, (d.1.1.2 : I) = 0 ∨ d.1.1.2 = 1 := fun d => d.2.2
  have hclopen : IsClopen {d : S | (d.1.1.2 : I) = 0} := by
    have hc : Continuous fun d : S => (d.1.1.2 : I) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    refine ⟨isClosed_eq hc continuous_const, ?_⟩
    have : {d : S | (d.1.1.2 : I) = 0}ᶜ = {d : S | (d.1.1.2 : I) = 1} := by
      ext d
      simp only [mem_compl_iff, mem_ofPred_eq]
      rcases hS d with h | h <;> simp [h]
    rw [← isClosed_compl_iff, this]
    exact isClosed_eq hc continuous_const
  let a : C(S, X) :=
    ⟨fun d => if (d.1.1.2 : I) = 0 then g (f (pr d.1)) else pr d.1,
      Continuous.if (fun d hd => by rw [hclopen.frontier_eq] at hd; exact hd.elim)
        (g.continuous.comp (f.continuous.comp (pr.continuous.comp continuous_subtype_val)))
        (pr.continuous.comp continuous_subtype_val)⟩
  have hfa : ∀ d : S, f (a d) = G d.1 := fun d => by
    show f (if (d.1.1.2 : I) = 0 then g (f (pr d.1)) else pr d.1) = H (d.1.1.2, f (pr d.1))
    split_ifs with ht
    · rw [ht, H.apply_zero]; rfl
    · rw [(hS d).resolve_left ht, H.apply_one]; rfl
  have haA : ∀ d : S, ((d : (X ×ˢ (univ : Set I) : Set (Z₁ × I))) : Z₁ × I) ∈
      ((prodSubcomplexOf A : CWComplex.Subcomplex _) : Set (Z₁ × I)) →
      a d ∈ {x : X | (x : Z₁) ∈ (A : Set Z₁)} := fun d hd => by
    show (if (d.1.1.2 : I) = 0 then g (f (pr d.1)) else pr d.1) ∈ _
    split_ifs
    · exact hgA _ (hA hd.1)
    · exact hd.1
  have haB : ∀ d : S, ((d : (X ×ˢ (univ : Set I) : Set (Z₁ × I))) : Z₁ × I) ∈
      ((prodSubcomplexOf B : CWComplex.Subcomplex _) : Set (Z₁ × I)) →
      a d ∈ {x : X | (x : Z₁) ∈ (B : Set Z₁)} := fun d hd => by
    show (if (d.1.1.2 : I) = 0 then g (f (pr d.1)) else pr d.1) ∈ _
    split_ifs
    · exact hgB _ (hB hd.1)
    · exact hd.1
  let H₂ : ContinuousMap.Homotopy (f.comp a) (G.comp (NDR.incl S)) :=
    { toFun := fun q => f (a q.2)
      continuous_toFun := f.continuous.comp (a.continuous.comp continuous_snd)
      map_zero_left := fun _ => rfl
      map_one_left := hfa }
  obtain ⟨L, -, hLA, hLB, -, -, hLa, -⟩ := cw_triad_relative_weak_equivalence_lifting f hA hB hf
    hfA hfB hfAB (prodSubcomplexOf A) (prodSubcomplexOf B) (endsSubcomplex X) G
    (fun c hc => hHA _ _ (hA hc.1)) (fun c hc => hHB _ _ (hB hc.1)) a haA haB H₂
    (fun _ d hd => hA (haA d hd)) (fun _ d hd => hB (haB d hd))
  let J : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X) :=
    { toFun := fun q => L ⟨(q.2.1, q.1), ⟨q.2.2, trivial⟩⟩
      continuous_toFun := L.continuous.comp
        (((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).subtype_mk _)
      map_zero_left := fun x => (hLa ⟨⟨(x.1, 0), ⟨x.2, trivial⟩⟩, ⟨x.2, Or.inl rfl⟩⟩).trans
        (ite_eq_left rfl)
      map_one_left := fun x => (hLa ⟨⟨(x.1, 1), ⟨x.2, trivial⟩⟩, ⟨x.2, Or.inr rfl⟩⟩).trans
        (ite_eq_right one_ne_zero) }
  have hJA : ∀ (t : I) (x : X), (x : Z₁) ∈ (A : Set Z₁) → (J (t, x) : Z₁) ∈ (A : Set Z₁) :=
    fun t x hx => hLA _ ⟨hx, trivial⟩
  have hJB : ∀ (t : I) (x : X), (x : Z₁) ∈ (B : Set Z₁) → (J (t, x) : Z₁) ∈ (B : Set Z₁) :=
    fun t x hx => hLB _ ⟨hx, trivial⟩
  exact ⟨⟨f, g, ⟨J⟩, ⟨H⟩⟩, H, J, rfl, fun y hy => hgA y hy, fun y hy => hgB y hy,
    fun y hy => ⟨hgA y hy.1, hgB y hy.2⟩, hHA, hHB,
    fun t y hy => ⟨hHA t y hy.1, hHB t y hy.2⟩, hJA, hJB,
    fun t x hx => ⟨hJA t x hx.1, hJB t x hx.2⟩⟩

/-- **Whitehead theorem** for Hausdorff CW complexes (arbitrary cells and dimensions): a cubical
weak homotopy equivalence `f : X → Y` is the forward map of a homotopy equivalence. -/
theorem whitehead_cw (f : C(X, Y)) (hf : IsCubicalWeakEquivalence f) :
    ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f := by
  have hA : MapsTo f {x : X | (x : Z₁) ∈ ((⊥ : CWComplex.Subcomplex X) : Set Z₁)}
      {y : Y | (y : Z₂) ∈ ((⊥ : CWComplex.Subcomplex Y) : Set Z₂)} :=
    fun x hx => absurd hx (Set.notMem_empty (x : Z₁))
  have : IsEmpty {x : X | (x : Z₁) ∈ ((⊥ : CWComplex.Subcomplex X) : Set Z₁)} :=
    ⟨fun c => Set.notMem_empty (c.1 : Z₁) c.2⟩
  have : IsEmpty {y : Y | (y : Z₂) ∈ ((⊥ : CWComplex.Subcomplex Y) : Set Z₂)} :=
    ⟨fun c => Set.notMem_empty (c.1 : Z₂) c.2⟩
  have : IsEmpty ({x : X | (x : Z₁) ∈ ((⊥ : CWComplex.Subcomplex X) : Set Z₁)} ∩
      {x : X | (x : Z₁) ∈ ((⊥ : CWComplex.Subcomplex X) : Set Z₁)} : Set X) :=
    ⟨fun c => Set.notMem_empty (c.1 : Z₁) c.2.1⟩
  have : IsEmpty ({y : Y | (y : Z₂) ∈ ((⊥ : CWComplex.Subcomplex Y) : Set Z₂)} ∩
      {y : Y | (y : Z₂) ∈ ((⊥ : CWComplex.Subcomplex Y) : Set Z₂)} : Set Y) :=
    ⟨fun c => Set.notMem_empty (c.1 : Z₂) c.2.1⟩
  obtain ⟨e, -, -, he, -⟩ := cw_triad_weak_equivalence_whitehead f ⊥ ⊥ ⊥ ⊥ hA hA hf
    (isCubicalWeakEquivalence_of_isEmpty _) (isCubicalWeakEquivalence_of_isEmpty _)
    (isCubicalWeakEquivalence_of_isEmpty _)
  exact ⟨e, he⟩

end Whitehead

end StableAdams.ArithmeticFractureSquare.Serre
