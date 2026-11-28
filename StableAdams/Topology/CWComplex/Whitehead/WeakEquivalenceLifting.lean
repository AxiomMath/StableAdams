module

public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.Topology.Homotopy.MappingPathSpace.WellPointed
public import Mathlib.Tactic.Linter.Style
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex
import StableAdams.Topology.Homotopy.Cube.OpenBox.Retraction

@[expose] public section

/-!
# Relative CW homotopy lifting against weak homotopy equivalences

For a relative CW complex
`(C, D)` in a Hausdorff space (arbitrary cells, possibly empty) and a cubical weak homotopy
equivalence `f : X → Y` of arbitrary spaces, given `g : C → Y`, `a : D → X` and a homotopy
`H_D : f a ≃ g|_D`, there are `h : C → X` extending `a` and a homotopy `H : f h ≃ g` restricting
on `D` to the given track `H_D` (`relative_cw_weak_equivalence_homotopy_lifting`).

The route: the endpoint map `M_f → Y`, `(x, γ) ↦ γ 1`, of the mapping-path space is a Serre
fibration (`isSerreFibration_endpointMap`), and at the points `(x, const_{f x})` it is bijective on
every cubical homotopy group, since it is based-homotopic to `f ∘ pr` and `pr` is a based homotopy
inverse of the constant section. Every point of `M_f` is joined to such a point, so the jar argument
of `StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration` gives right lifting against
every `∂I^k ⊆ I^k` (`hasRLPSet_cubeBoundary_endpoint`); cell-by-cell lifting over arbitrary
relative CW complexes
(`StableAdams.ArithmeticFractureSquare.CWHEP.exists_lift_relCW_general`) then lifts `g` relative to the prescribed lift
`d ↦ (a d, H_D(·, d))` on `D`.
-/

open scoped unitInterval Topology Topology.Homotopy
open Set StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.Serre

/-! ### The endpoint map of the mapping-path space -/

theorem projI_zero_eq : projI 0 = 0 := projI_eq (by simp)

theorem projI_one_eq : projI 1 = 1 := projI_eq (by simp)

section Endpoint

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The endpoint map `M_f → Y`, `(x, γ) ↦ γ 1`. -/
def endpointMap (f : C(X, Y)) : C(mappingPath f, Y) :=
  ⟨fun q => q.1.2 1, by fun_prop⟩

@[simp]
theorem endpointMap_apply (f : C(X, Y)) (q : mappingPath f) : endpointMap f q = q.1.2 1 := rfl

/-- The projection `M_f → X`. -/
def mappingPathPr (f : C(X, Y)) : C(mappingPath f, X) :=
  ⟨fun q => q.1.1, by fun_prop⟩

/-- The constant section `X → M_f`, `x ↦ (x, const_{f x})`. -/
def mappingPathConst (f : C(X, Y)) : C(X, mappingPath f) :=
  ⟨fun x => ⟨(x, ContinuousMap.const I (f x)), rfl⟩,
    (continuous_id.prodMk (ContinuousMap.curry ⟨fun q : X × I => f q.1, by fun_prop⟩).continuous
      ).subtype_mk _⟩

/-- A point of `M_f` from a continuous family of paths starting at `f`. -/
def mappingPathMk (f : C(X, Y)) {Z : Type*} [TopologicalSpace Z] (x : C(Z, X)) (Γ : C(Z × I, Y))
    (h0 : ∀ z, Γ (z, 0) = f (x z)) : C(Z, mappingPath f) :=
  ⟨fun z => ⟨(x z, Γ.curry z), h0 z⟩, (x.continuous.prodMk Γ.curry.continuous).subtype_mk _⟩

@[simp]
theorem mappingPathMk_fst (f : C(X, Y)) {Z : Type*} [TopologicalSpace Z] (x : C(Z, X))
    (Γ : C(Z × I, Y)) (h0 : ∀ z, Γ (z, 0) = f (x z)) (z : Z) :
    (mappingPathMk f x Γ h0 z).1.1 = x z := rfl

@[simp]
theorem mappingPathMk_snd (f : C(X, Y)) {Z : Type*} [TopologicalSpace Z] (x : C(Z, X))
    (Γ : C(Z × I, Y)) (h0 : ∀ z, Γ (z, 0) = f (x z)) (z : Z) (s : I) :
    (mappingPathMk f x Γ h0 z).1.2 s = Γ (z, s) := rfl

theorem mappingPath_ext {f : C(X, Y)} {q q' : mappingPath f} (h1 : q.1.1 = q'.1.1)
    (h2 : ∀ s, q.1.2 s = q'.1.2 s) : q = q' :=
  Subtype.ext (Prod.ext h1 (ContinuousMap.ext h2))

/-- Lift a homotopy of endpoints by appending its track to each path.
The variable reparametrization recovers the initial path exactly at time zero. -/
def endpointMapLift (f : C(X, Y)) {Z : Type*} [TopologicalSpace Z]
    (g : C(Z, mappingPath f)) (H : C(Z × I, Y)) (hH : ∀ z, H (z, 0) = endpointMap f (g z)) :
    {L : C(Z × I, mappingPath f) // (∀ z, L (z, 0) = g z) ∧ (endpointMap f).comp L = H} := by
  classical
  let P : (Z × I) × I → Y := fun q =>
    if (q.2 : ℝ) * (1 + q.1.2) ≤ 1 then (g q.1.1).1.2 (projI ((q.2 : ℝ) * (1 + q.1.2)))
    else H (q.1.1, projI ((q.2 : ℝ) * (1 + q.1.2) - 1))
  have hP : Continuous P := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun q hq => ?_
    · have : Continuous fun q : (Z × I) × I =>
          ((g q.1.1).1.2, projI ((q.2 : ℝ) * (1 + q.1.2))) := by
        refine Continuous.prodMk ?_ (continuous_projI.comp (by fun_prop))
        exact continuous_snd.comp (continuous_subtype_val.comp (g.continuous.comp (by fun_prop)))
      exact continuous_eval.comp this
    · exact H.continuous.comp (Continuous.prodMk (by fun_prop)
        (continuous_projI.comp (by fun_prop)))
    · rw [hq, sub_self, projI_one_eq, projI_zero_eq, hH]; rfl
  let Γ : C((Z × I) × I, Y) := ⟨P, hP⟩
  have hΓ0 : ∀ q : Z × I, Γ (q, 0) = f ((g q.1).1.1) := fun q => by
    show P (q, 0) = _
    simp only [P, Set.Icc.coe_zero, zero_mul, zero_le_one, ↓reduceIte, projI_zero_eq]
    exact (g q.1).2
  refine ⟨mappingPathMk f ((mappingPathPr f).comp (g.comp ⟨Prod.fst, continuous_fst⟩)) Γ hΓ0,
    ⟨fun x => mappingPath_ext rfl fun s => ?_, ?_⟩⟩
  · show P ((x, 0), s) = _
    simp only [P, Set.Icc.coe_zero, add_zero, mul_one, s.2.2, ↓reduceIte]
    rw [projI_eq rfl]
  · ext ⟨x, t⟩
    show P ((x, t), 1) = H (x, t)
    simp only [P, Set.Icc.coe_one, one_mul]
    split_ifs with h
    · have ht : t = 0 := Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [t.2.1])
      subst ht
      simp only [Set.Icc.coe_zero, add_zero, projI_one_eq]
      exact (hH x).symm
    · congr 2
      rw [add_sub_cancel_left, projI_eq rfl]

/-- The endpoint map lifts the homotopy of any continuously parametrized family. -/
theorem exists_endpointMap_lift (f : C(X, Y)) {Z : Type*} [TopologicalSpace Z]
    (g : C(Z, mappingPath f)) (H : C(Z × I, Y)) (hH : ∀ z, H (z, 0) = endpointMap f (g z)) :
    ∃ L : C(Z × I, mappingPath f), (∀ z, L (z, 0) = g z) ∧ (endpointMap f).comp L = H :=
  ⟨(endpointMapLift f g H hH).val, (endpointMapLift f g H hH).property⟩

/-- The endpoint map of the mapping-path space is a Serre fibration. -/
theorem isSerreFibration_endpointMap (f : C(X, Y)) : IsSerreFibration (endpointMap f) :=
  fun _ g H hH => exists_endpointMap_lift f g H hH

end Endpoint

/-! ### Based homotopies and the homotopy groups of the mapping-path space -/

section Groups

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- Maps that are homotopic through a homotopy fixing the basepoint induce the same map on every
cubical homotopy group. -/
theorem homotopyGroupMap_eq_of_basedHomotopy {F G : C(E, B)} {e : E} {b : B} (hF : F e = b)
    (hG : G e = b) (K : C(E × I, B)) (h0 : ∀ x, K (x, 0) = F x) (h1 : ∀ x, K (x, 1) = G x)
    (hK : ∀ t, K (e, t) = b) {n : ℕ} (α : HomotopyGroup (Fin n) E e) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map F hF α = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map G hG α := by
  induction α using Quotient.inductionOn with
  | h u =>
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
  exact Quotient.sound (genLoop_homotopic_of_cyl _ _ ⟨fun q => K (u q.1, q.2), by fun_prop⟩
    (fun y => h0 _) (fun y => h1 _) fun y hy t => by
      show K (u y, t) = b
      rw [GenLoop.boundary u y hy]; exact hK t)

end Groups

section EndpointGroups

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every point `(x, γ)` of `M_f` is joined to `(x, const_{f x})` by shrinking `γ`. -/
theorem joined_mappingPathConst (f : C(X, Y)) (q : mappingPath f) :
    Joined q (mappingPathConst f q.1.1) := by
  let Γ : C(I × I, Y) := ⟨fun z => q.1.2 (projI ((z.2 : ℝ) * (1 - z.1))), by fun_prop⟩
  let γ := mappingPathMk f (ContinuousMap.const I q.1.1) Γ fun z => by
    show q.1.2 (projI (((0 : I) : ℝ) * (1 - z))) = _
    rw [Set.Icc.coe_zero, zero_mul, projI_zero_eq]; exact q.2
  refine ⟨{ toContinuousMap := γ, source' := ?_, target' := ?_ }⟩
  · refine mappingPath_ext rfl fun s => ?_
    show q.1.2 (projI ((s : ℝ) * (1 - ((0 : I) : ℝ)))) = q.1.2 s
    rw [Set.Icc.coe_zero, sub_zero, mul_one, projI_eq rfl]
  · refine mappingPath_ext rfl fun s => ?_
    show q.1.2 (projI ((s : ℝ) * (1 - ((1 : I) : ℝ)))) = f q.1.1
    rw [Set.Icc.coe_one, sub_self, mul_zero, projI_zero_eq]; exact q.2

/-- Passing from a map to its mapping-path fibration preserves a bijection
on homotopy groups at a specified point and degree. -/
theorem endpointMap_bijective_const_of_degree {f : C(X, Y)} (n : ℕ) (x₀ : X)
    (hf : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x₀ = f x₀))) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (endpointMap f)
      (rfl : endpointMap f (mappingPathConst f x₀) = endpointMap f (mappingPathConst f x₀))) := by
  set e' := mappingPathConst f x₀
  let c := mappingPathConst f
  let r := mappingPathPr f
  -- the endpoint map is based-homotopic to `f ∘ pr`
  have h1 : ∀ α : HomotopyGroup (Fin n) (mappingPath f) e',
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (endpointMap f) (rfl : endpointMap f e' = endpointMap f e') α =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f (rfl : f x₀ = f x₀)
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r (rfl : r e' = x₀) α) := fun α => by
    induction α using Quotient.inductionOn with
    | h u =>
    have hK := homotopyGroupMap_eq_of_basedHomotopy (F := f.comp r) (G := endpointMap f)
      (e := e') (b := f x₀) rfl rfl ⟨fun q => q.1.1.2 q.2, by fun_prop⟩ (fun q => q.2)
      (fun q => rfl) (fun t => rfl) (n := n) ⟦u⟧
    exact hK.symm
  -- `pr ∘ const = id`
  have h2 : ∀ β : HomotopyGroup (Fin n) X x₀,
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r (rfl : r e' = x₀)
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c (rfl : c x₀ = e') β) = β := fun β => by
    induction β using Quotient.inductionOn with
    | h u => rfl
  -- `const ∘ pr` is based-homotopic to the identity
  have h3 : ∀ α : HomotopyGroup (Fin n) (mappingPath f) e',
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c (rfl : c x₀ = e')
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r (rfl : r e' = x₀) α) = α := fun α => by
    induction α using Quotient.inductionOn with
    | h u =>
    let Γ : C((mappingPath f × I) × I, Y) :=
      ⟨fun z => z.1.1.1.2 (projI ((z.2 : ℝ) * z.1.2)), by fun_prop⟩
    let K := mappingPathMk f (r.comp ⟨Prod.fst, continuous_fst⟩) Γ fun z => by
      show z.1.1.2 (projI (((0 : I) : ℝ) * z.2)) = _
      rw [Set.Icc.coe_zero, zero_mul, projI_zero_eq]; exact z.1.2
    have hK := homotopyGroupMap_eq_of_basedHomotopy (F := c.comp r) (G := ContinuousMap.id _) rfl
      rfl K (fun q => mappingPath_ext rfl fun s => ?_) (fun q => mappingPath_ext rfl fun s => ?_)
      (fun t => mappingPath_ext rfl fun s => rfl) ⟦u⟧
    · exact hK.trans (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_id_apply _)
    · show q.1.2 (projI ((s : ℝ) * ((0 : I) : ℝ))) = f q.1.1
      rw [Set.Icc.coe_zero, mul_zero, projI_zero_eq]; exact q.2
    · show q.1.2 (projI ((s : ℝ) * ((1 : I) : ℝ))) = q.1.2 s
      rw [Set.Icc.coe_one, mul_one, projI_eq rfl]
  have hr : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) r (rfl : r e' = x₀)) :=
    Function.bijective_iff_has_inverse.2 ⟨_, h3, h2⟩
  have heq : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (endpointMap f)
      (rfl : endpointMap f e' = endpointMap f e') =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f (rfl : f x₀ = f x₀) ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r (rfl : r e' = x₀) := funext h1
  rw [heq]
  exact hf.comp hr

/-- At the points `(x₀, const_{f x₀})`, the endpoint map is bijective on every cubical homotopy
group: it is based-homotopic to `f ∘ pr`, and `pr` is a based homotopy inverse of the constant
section. -/
theorem endpointMap_bijective_const {f : C(X, Y)} (hf : IsCubicalWeakEquivalence f) (n : ℕ)
    (x₀ : X) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (endpointMap f)
      (rfl : endpointMap f (mappingPathConst f x₀) = endpointMap f (mappingPathConst f x₀))) :=
  endpointMap_bijective_const_of_degree n x₀ (hf.2.2 n x₀)

end EndpointGroups

/-! ### The jar argument at chosen basepoints -/

section Jar

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- The lifting problem for `∂I^{m+1} ⊆ I^{m+1}` whose boundary data are constant at `e` on the
jar `I^m × {0} ∪ ∂I^m × I` is solvable for a Serre fibration that is injective on `π_m` and
surjective on `π_{m+1}` at the single basepoint `e`. (Adapted from
`StableAdams.ArithmeticFractureSquare.Serre.exists_lift_of_jar_const`, which assumes bijectivity at every basepoint.) -/
theorem exists_lift_of_jar_const_of_basepoint (hS : IsSerreFibration p) {m : ℕ} (e : E)
    (hinj : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin m) p (rfl : p e = p e)))
    (hsurj : Function.Surjective
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) p (rfl : p e = p e)))
    (a : C(cubeBoundary (m + 1), E))
    (ha : ∀ s : cubeBoundary (m + 1), (s : Cube (m + 1)) ∈ StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1) →
      a s = e)
    (b : C(Cube (m + 1), B)) (hab : ∀ s : cubeBoundary (m + 1), b s = p (a s)) :
    ∃ l : C(Cube (m + 1), E), (∀ s : cubeBoundary (m + 1), l s = a s) ∧ p.comp l = b := by
  let sp := StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (n := m)
  have hlid : ∀ x : Cube m, ins (x, 1) ∈ cubeBoundary (m + 1) := fun x =>
    (ins_mem_cubeBoundary_iff x 1).2 (Or.inr (Or.inl rfl))
  have hjar : ∀ x ∈ cubeBoundary m, ∀ t, ins (x, t) ∈ StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1) :=
    fun x hx t => (ins_mem_jar_iff x t).2 (Or.inr hx)
  have hjar0 : ∀ x, ins (x, 0) ∈ StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1) := fun x =>
    (ins_mem_jar_iff x 0).2 (Or.inl rfl)
  have hbe : ∀ y (hy : y ∈ StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1)), b y = p e := fun y hy => by
    rw [hab ⟨y, jar_subset_cubeBoundary m hy⟩, ha _ hy]
  -- the top-face loop
  let γ : Ω^ (Fin m) E e :=
    ⟨⟨fun x => a ⟨ins (x, 1), hlid x⟩, a.continuous.comp
      ((ins.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)⟩,
      fun x hx => ha _ (hjar x hx 1)⟩
  let pγ := StableAdams.CubicalRelativeHomotopy.GenLoop.map p (rfl : p e = p e) γ
  -- the base as a path in `Ω^m B`
  let β : Path (GenLoop.const : Ω^ (Fin m) B (p e)) pγ :=
    { toContinuousMap := toGenLoopFamily (x₀ := p e)
        ⟨fun q : I × Cube m => b (ins (q.2, q.1)), by fun_prop⟩
        fun t x hx => hbe _ (hjar x hx t)
      source' := GenLoop.ext _ _ fun x => hbe _ (hjar0 x)
      target' := GenLoop.ext _ _ fun x => hab ⟨_, hlid x⟩ }
  have hc := continuous_genLoopMap (N := Fin m) p e
  -- injectivity on `π_m`
  have hγ : GenLoop.Homotopic (GenLoop.const : Ω^ (Fin m) E e) γ := by
    have h1 : GenLoop.Homotopic (StableAdams.CubicalRelativeHomotopy.GenLoop.map p (rfl : p e = p e) GenLoop.const) pγ :=
      (genLoop_homotopic_iff_joined _ _).2 ⟨β⟩
    have h2 := hinj (a₁ := ⟦GenLoop.const⟧) (a₂ := ⟦γ⟧) (by
      rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
      exact Quotient.sound h1)
    exact Quotient.exact h2
  obtain ⟨K⟩ := (genLoop_homotopic_iff_joined _ _).1 hγ
  let pK : Path (GenLoop.const : Ω^ (Fin m) B (p e)) pγ := K.map hc
  -- surjectivity on `π_{m+1}` corrects the difference loop
  obtain ⟨τ, hτ⟩ := exists_loop_lift hsurj (β.trans pK.symm)
  let K' : Path (GenLoop.const : Ω^ (Fin m) E e) γ := τ.trans K
  have hK' : (K'.map hc : Path (GenLoop.const : Ω^ (Fin m) B (p e)) pγ).Homotopic β := by
    have e1 : (K'.map hc : Path (GenLoop.const : Ω^ (Fin m) B (p e)) pγ) =
        (τ.map hc : Path (GenLoop.const : Ω^ (Fin m) B (p e)) GenLoop.const).trans pK :=
      Path.map_trans _ _ _
    rw [e1]
    exact (hτ.hcomp (Path.Homotopic.refl pK)).trans <|
      (Path.Homotopic.trans_assoc β pK.symm pK).trans <|
        ((Path.Homotopic.refl β).hcomp (Path.Homotopic.symm_trans pK)).trans
          (Path.Homotopic.trans_refl β)
  obtain ⟨G⟩ := hK'
  -- lift the homotopy rel boundary
  let Φ : Cube (m + 1) → E := fun y => K' (sp y).2 (sp y).1
  have hΦc : Continuous Φ := continuous_eval.comp
    ((K'.continuous.comp (continuous_snd.comp sp.continuous)).prodMk
      (continuous_fst.comp sp.continuous))
  let H' : C(Cube (m + 1) × I, B) :=
    ⟨fun q => G (q.2, (sp q.1).2) (sp q.1).1, continuous_eval.comp
      ((G.continuous.comp (continuous_snd.prodMk
        (continuous_snd.comp (sp.continuous.comp continuous_fst)))).prodMk
        (continuous_fst.comp (sp.continuous.comp continuous_fst)))⟩
  obtain ⟨L, -, hLS, hpL⟩ := (hS.hasRLPSet_diskCylinder (m + 1)).lift_diskCylinder
    ⟨Φ, hΦc⟩ (fun q => Φ q.1) (hΦc.comp continuous_fst).continuousOn (fun _ _ => rfl) H'
    (fun y => by
      show G (0, (sp y).2) (sp y).1 = p (K' (sp y).2 (sp y).1)
      rw [G.apply_zero]; rfl)
    (fun y hy s => by
      show G (s, (sp y).2) (sp y).1 = p (K' (sp y).2 (sp y).1)
      rcases (mem_cubeBoundary_iff_split y).1 hy with h | h | h
      · rw [h, G.source, K'.source]; rfl
      · rw [h, G.target, K'.target]; rfl
      · rw [GenLoop.boundary _ _ h, GenLoop.boundary _ _ h])
  refine ⟨⟨fun y => L (y, 1), by fun_prop⟩, fun s => ?_, ?_⟩
  · show L (s, 1) = a s
    rw [hLS _ s.2]
    show K' (sp s).2 (sp s).1 = a s
    rcases (mem_cubeBoundary_iff_split s.1).1 s.2 with h | h | h
    · rw [h, K'.source, ha s ((mem_jar_iff_split s.1).2 (Or.inl h))]; rfl
    · rw [h, K'.target]
      show a ⟨ins ((sp s).1, 1), _⟩ = a s
      congr 1
      apply Subtype.ext
      show ins ((sp s).1, 1) = s.1
      rw [← h]
      exact StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm_apply_apply s.1
    · rw [GenLoop.boundary _ _ h, ha s ((mem_jar_iff_split s.1).2 (Or.inr h))]
  · ext y
    show p (L (y, 1)) = b y
    rw [hpL]
    show G (1, (sp y).2) (sp y).1 = b y
    rw [G.apply_one]
    show b (ins ((sp y).1, (sp y).2)) = b y
    rw [Prod.mk.eta]
    exact congrArg b (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm_apply_apply y)

/-- A Serre fibration lifts against `∂I^{m+1} ⊆ I^{m+1}` as soon as every point is joined to a
basepoint at which it is injective on `π_m` and surjective on `π_{m+1}`: deform the boundary data
to be constant on the jar, move that constant to such a basepoint, then lift. (Adapted from
`StableAdams.ArithmeticFractureSquare.Serre.hasRLPSet_cubeBoundary_succ_of`.) -/
theorem hasRLPSet_cubeBoundary_succ_of_basepoints (hS : IsSerreFibration p) (m : ℕ)
    (hgood : ∀ e₀ : E, ∃ e, Joined e₀ e ∧
      Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin m) p (rfl : p e = p e)) ∧
      Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) p (rfl : p e = p e))) :
    HasRLPSet (cubeBoundary (m + 1)) p := by
  classical
  intro a b hab
  let sp := StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (n := m)
  let J := StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1)
  let ρ := (StableAdams.CubicalRelativeHomotopy.directJarRetraction m).retract
  have hρ : ∀ y ∈ J, (ρ y : Cube (m + 1)) = y := (StableAdams.CubicalRelativeHomotopy.directJarRetraction m).fixes
  have hJsub : J ⊆ cubeBoundary (m + 1) := jar_subset_cubeBoundary m
  have hlid : ∀ x : Cube m, ins (x, 1) ∈ cubeBoundary (m + 1) := fun x =>
    (ins_mem_cubeBoundary_iff x 1).2 (Or.inr (Or.inl rfl))
  have hJc : IsClosed J := by
    have : J = sp ⁻¹' diskCylinder m := by
      ext y
      show y ∈ StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1) ↔ _
      rw [mem_jar_iff_split]
      simp only [diskCylinder, bottom, mem_preimage, mem_union, mem_ofPred_eq, mem_prod,
        mem_univ, and_true]
      rfl
    rw [this]
    exact ((isClosed_bottom _).union ((isClosed_cubeBoundary m).prod isClosed_univ)).preimage
      sp.continuous
  have hsp : ∀ y, ins (sp y) = y := fun y => StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm_apply_apply y
  -- contraction of the jar to a point
  let sc : Cube (m + 1) × I → Cube (m + 1) := fun q i => projI ((1 - (q.2 : ℝ)) * q.1 i)
  have hsc : Continuous sc := continuous_pi fun i => continuous_projI.comp (by fun_prop)
  have hsc0 : ∀ y, sc (y, 0) = y := fun y => funext fun i => projI_eq (by simp)
  have hsc1 : ∀ y, sc (y, 1) = sc (fun _ => 0, 1) := fun y => funext fun i => by simp [sc]
  let cB : Cube (m + 1) × I → cubeBoundary (m + 1) := fun q => ⟨ρ (sc q), hJsub (ρ (sc q)).2⟩
  have hcB : Continuous cB := ((continuous_subtype_val.comp ρ.continuous).comp hsc).subtype_mk _
  let aJ₀ : Cube (m + 1) × I → E := fun q => a (cB q)
  have haJc₀ : Continuous aJ₀ := a.continuous.comp hcB
  have haJ0₀ : ∀ y (hy : y ∈ J), aJ₀ (y, 0) = a ⟨y, hJsub hy⟩ := fun y hy => by
    show a ⟨ρ (sc (y, 0)), _⟩ = _
    congr 1; apply Subtype.ext; show (ρ (sc (y, 0)) : Cube (m + 1)) = y
    rw [hsc0, hρ y hy]
  let e₀ := aJ₀ (fun _ => 0, 1)
  have haJ1₀ : ∀ y, aJ₀ (y, 1) = e₀ := fun y => by
    show a ⟨ρ (sc (y, 1)), _⟩ = a ⟨ρ (sc (fun _ => 0, 1)), _⟩
    simp only [hsc1 y]
  -- move the constant value along a path to a basepoint where `π_m`, `π_{m+1}` behave
  obtain ⟨e, ⟨ω⟩, hinj, hsurj⟩ := hgood e₀
  let aJ : Cube (m + 1) × I → E := fun q =>
    if (q.2 : ℝ) ≤ 1 / 2 then aJ₀ (q.1, projI (2 * q.2)) else ω (projI (2 * q.2 - 1))
  have haJc : Continuous aJ := by
    refine Continuous.if_le
      (haJc₀.comp (continuous_fst.prodMk (continuous_projI.comp (by fun_prop))))
      (ω.continuous.comp (continuous_projI.comp (by fun_prop))) (by fun_prop) continuous_const
      fun q hq => ?_
    rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, projI_one_eq, projI_zero_eq,
      haJ1₀, ω.source]
  have haJ0 : ∀ y (hy : y ∈ J), aJ (y, 0) = a ⟨y, hJsub hy⟩ := fun y hy => by
    show (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_left (by norm_num)]
    rw [Set.Icc.coe_zero, mul_zero, projI_zero_eq]
    exact haJ0₀ y hy
  have haJ1 : ∀ y, aJ (y, 1) = e := fun y => by
    show (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_right (by norm_num), Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, projI_one_eq,
      ω.target]
  -- homotopy extension over the lid
  have hlidc : Continuous fun x : Cube m => a ⟨ins (x, 1), hlid x⟩ :=
    a.continuous.comp ((ins.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  obtain ⟨Q, hQ0, hQS, -⟩ := ((isSerreFibration_toUnit E).hasRLPSet_diskCylinder m).lift_diskCylinder
    ⟨_, hlidc⟩ (fun q => aJ (ins (q.1, 1), q.2))
    (haJc.comp ((ins.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
      continuous_snd)).continuousOn
    (fun x hx => haJ0 _ ((ins_mem_jar_iff x 1).2 (Or.inr hx))) (ContinuousMap.const _ ())
    (fun _ => rfl) (fun _ _ _ => rfl)
  -- the deformation of the boundary data
  let A : Cube (m + 1) × I → E := fun q => if q.1 ∈ J then aJ q else Q ((sp q.1).1, q.2)
  have hA : ContinuousOn A (cubeBoundary (m + 1) ×ˢ univ) := by
    have h1 : ContinuousOn A (J ×ˢ univ) :=
      haJc.continuousOn.congr fun q hq => by simp only [A, hq.1, ↓reduceIte]
    have h2 : ContinuousOn A ({y | (sp y).2 = 1} ×ˢ univ) :=
      (Q.continuous.comp ((continuous_fst.comp (sp.continuous.comp continuous_fst)).prodMk
        continuous_snd)).continuousOn.congr fun q hq => by
        simp only [A]
        split_ifs with hJ
        · have hx : (sp q.1).1 ∈ cubeBoundary m := by
            rcases (mem_jar_iff_split q.1).1 hJ with h | h
            · exact absurd (h.symm.trans hq.1) zero_ne_one
            · exact h
          simp only [Function.comp_apply]
          rw [hQS _ hx]
          show aJ q = aJ (ins ((sp q.1).1, 1), q.2)
          rw [← show (sp q.1).2 = 1 from hq.1, Prod.mk.eta, hsp]
        · rfl
    refine (h1.union_of_isClosed h2 (hJc.prod isClosed_univ)
      ((isClosed_eq (continuous_snd.comp sp.continuous) continuous_const).prod isClosed_univ)).mono
      ?_
    rintro ⟨y, t⟩ ⟨hy, -⟩
    rcases (mem_cubeBoundary_iff_split y).1 hy with h | h | h
    · exact Or.inl ⟨(mem_jar_iff_split y).2 (Or.inl h), trivial⟩
    · exact Or.inr ⟨h, trivial⟩
    · exact Or.inl ⟨(mem_jar_iff_split y).2 (Or.inr h), trivial⟩
  have hA0 : ∀ s : cubeBoundary (m + 1), A (s, 0) = a s := fun s => by
    simp only [A]
    split_ifs with hJ
    · exact haJ0 _ hJ
    · have ht : (sp s.1).2 = 1 := by
        rcases (mem_cubeBoundary_iff_split s.1).1 s.2 with h | h | h
        · exact absurd ((mem_jar_iff_split s.1).2 (Or.inl h)) hJ
        · exact h
        · exact absurd ((mem_jar_iff_split s.1).2 (Or.inr h)) hJ
      rw [hQ0]
      show a ⟨ins ((sp s.1).1, 1), _⟩ = a s
      congr 1; apply Subtype.ext
      show ins ((sp s.1).1, 1) = s.1
      rw [← ht, Prod.mk.eta, hsp]
  have hA1 : ∀ y ∈ J, A (y, 1) = e := fun y hy => by
    simp only [A, hy, ↓reduceIte]; exact haJ1 y
  have hAc1 : Continuous fun s : cubeBoundary (m + 1) => A (s.1, 1) :=
    hA.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun s => ⟨s.2, trivial⟩
  let a₁ : C(cubeBoundary (m + 1), E) := ⟨_, hAc1⟩
  -- the corresponding deformation of the base
  obtain ⟨Bh, hBh0, hBhS, -⟩ :=
    ((isSerreFibration_toUnit B).hasRLPSet_diskCylinder (m + 1)).lift_diskCylinder b
      (fun q => p (A q)) (p.continuous.comp_continuousOn hA)
      (fun y hy => by rw [hA0 ⟨y, hy⟩]; exact (hab ⟨y, hy⟩).symm) (ContinuousMap.const _ ())
      (fun _ => rfl) (fun _ _ _ => rfl)
  let b₁ : C(Cube (m + 1), B) := ⟨fun y => Bh (y, 1), by fun_prop⟩
  obtain ⟨l₁, hl₁, hpl₁⟩ := exists_lift_of_jar_const_of_basepoint hS e hinj hsurj a₁ (fun s hs => hA1 s.1 hs) b₁
    fun s => hBhS s.1 s.2 1
  -- deform back
  have hAσ : ContinuousOn (fun q : Cube (m + 1) × I => A (q.1, σ q.2))
      (cubeBoundary (m + 1) ×ˢ univ) :=
    hA.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)).continuousOn
      fun q hq => ⟨hq.1, trivial⟩
  obtain ⟨L, -, hLS, hpL⟩ := (hS.hasRLPSet_diskCylinder (m + 1)).lift_diskCylinder l₁
    (fun q => A (q.1, σ q.2)) hAσ
    (fun y hy => by
      show A (y, σ 0) = l₁ y
      rw [unitInterval.symm_zero, hl₁ ⟨y, hy⟩]; rfl)
    ⟨fun q => Bh (q.1, σ q.2), by fun_prop⟩
    (fun y => by
      show Bh (y, σ 0) = p (l₁ y)
      rw [unitInterval.symm_zero]
      exact (congrArg (fun f : C(Cube (m + 1), B) => f y) hpl₁).symm)
    (fun y hy s => hBhS y hy (σ s))
  refine ⟨⟨fun y => L (y, 1), by fun_prop⟩, fun s => ?_, ?_⟩
  · show L (s, 1) = a s
    rw [hLS _ s.2]
    show A (s, σ 1) = a s
    rw [unitInterval.symm_one]; exact hA0 s
  · ext y
    show p (L (y, 1)) = b y
    rw [hpL]
    show Bh (y, σ 1) = b y
    rw [unitInterval.symm_one]; exact hBh0 y

end Jar

/-! ### Disk-boundary lifting against the endpoint map -/

section Key

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Key lemma.** For a cubical weak homotopy equivalence `f`, the endpoint map `M_f → Y` has the
right lifting property against every `∂I^k ⊆ I^k`. Equivalently: given `a : ∂I^k → X`,
`b : I^k → Y` and a homotopy `f a ≃ b|_{∂I^k}`, there are `x : I^k → X` extending `a` and a
homotopy `f x ≃ b` extending the given one. -/
theorem hasRLPSet_cubeBoundary_endpoint {f : C(X, Y)} (hf : IsCubicalWeakEquivalence f) (k : ℕ) :
    HasRLPSet (cubeBoundary k) (endpointMap f) := by
  cases k with
  | zero =>
    intro g b _
    obtain ⟨x, ⟨β⟩⟩ := hf.1 (b cube0)
    refine ⟨ContinuousMap.const _ ⟨(x, β.toContinuousMap), β.source⟩, fun s => isEmptyElim s, ?_⟩
    ext y
    rw [eq_cube0 y]
    exact β.target
  | succ m =>
    exact hasRLPSet_cubeBoundary_succ_of_basepoints (isSerreFibration_endpointMap f) m
      fun q => ⟨mappingPathConst f q.1.1, joined_mappingPathConst f q,
        (endpointMap_bijective_const hf m q.1.1).1,
        (endpointMap_bijective_const hf (m + 1) q.1.1).2⟩

end Key

/-! ### Lifting over arbitrary relative CW complexes -/

section CW

open Topology

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] {C D : Set Z} [RelCWComplex C D]

/-- Right lifting against all disk boundaries gives right lifting against the base inclusion
`D ⊆ C` of an arbitrary relative CW complex (any cells, any dimensions). -/
theorem hasRLPSet_relCW_general_of_hasRLPSet_cubeBoundary {E : Type v} {B : Type w}
    [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
    (hp : ∀ k, HasRLPSet (cubeBoundary k) p) : HasRLPSet {c : C | (c : Z) ∈ D} p := by
  have hcell : ∀ n, HasRLPSet (cubeBoundary n ×ˢ univ ∪ univ ×ˢ ∅ : Set (Cube n × Unit)) p :=
    fun n => (hp n).of_homeomorph (Homeomorph.prodPUnit (Cube n)) fun x => by simp
  have := CWHEP.hasRLPSet_relCW_param_general (C := C) (D := D) (T₀ := (∅ : Set Unit))
    isClosed_empty hcell
  exact this.of_homeomorph (Homeomorph.prodPUnit C).symm fun c => by simp; exact Iff.rfl

/-- **Relative CW homotopy lifting against a weak homotopy equivalence.**
Let `(C, D)` be a relative CW complex in a
Hausdorff space (arbitrary cells; `D` or `C` may be empty), `f : X → Y` a cubical weak homotopy
equivalence of arbitrary spaces, `g : C → Y`, `a : D → X`, and `H_D : f a ≃ g|_D`. Then there are
`h : C → X` with `h|_D = a` and `H : f h ≃ g` with `H(t, d) = H_D(t, d)` for all `d ∈ D`, `t ∈ I`:
the specified track itself is preserved. -/
theorem relative_cw_weak_equivalence_homotopy_lifting {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (hf : IsCubicalWeakEquivalence f)
    (g : C(C, Y)) (a : C({c : C | (c : Z) ∈ D}, X))
    (H_D : ContinuousMap.Homotopy (f.comp a) (g.comp (NDR.incl {c : C | (c : Z) ∈ D}))) :
    ∃ (h : C(C, X)) (H : ContinuousMap.Homotopy (f.comp h) g),
      (∀ d : {c : C | (c : Z) ∈ D}, h (NDR.incl _ d) = a d) ∧
        ∀ (d : {c : C | (c : Z) ∈ D}) (t : I), H (t, NDR.incl _ d) = H_D (t, d) := by
  let G := mappingPathMk f a ⟨fun q => H_D (q.2, q.1), by fun_prop⟩ fun d => H_D.apply_zero d
  obtain ⟨l, hl, hpl⟩ := hasRLPSet_relCW_general_of_hasRLPSet_cubeBoundary (C := C) (D := D)
    (hasRLPSet_cubeBoundary_endpoint hf) G g fun d => (H_D.apply_one d).symm
  refine ⟨(mappingPathPr f).comp l,
    { toFun := fun q => (l q.2).1.2 q.1
      continuous_toFun := by fun_prop
      map_zero_left := fun c => (l c).2
      map_one_left := fun c => DFunLike.congr_fun hpl c }, fun d => ?_, fun d t => ?_⟩
  · show (l d).1.1 = a d
    rw [hl d]; rfl
  · show (l d).1.2 t = H_D (t, d)
    rw [hl d]; rfl

end CW

end StableAdams.ArithmeticFractureSquare.Serre
