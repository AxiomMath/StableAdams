module

public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
public import StableAdams.Topology.Homotopy.HomotopyGroup.Map
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Cube.OpenBox.Retraction

@[expose] public section

/-!
# Disk-boundary lifting detects trivial Serre fibrations

For a continuous map `p : E → B` of
arbitrary spaces, right lifting against every `∂I^r ⊆ I^r` is equivalent to `p` being a Serre
fibration (cube tests) and a cubical weak homotopy equivalence (`hasRLPSet_cubeBoundary_iff`).

The converse direction deforms boundary data to be constant on the jar `I^m × {0} ∪ ∂I^m × I`,
reads the remaining data as a path in `Ω^m` from the constant loop, corrects it by a loop
lifted through `π_{m+1}`, and lifts the resulting homotopy rel `∂I^{m+1}`.

The `k`-space form: `k`-ification changes neither the Serre fibration property nor the cubical
weak equivalence property (`isSerreFibration_kifyMap_iff`, `isCubicalWeakEquivalence_kifyMap_iff`),
since cubes and their boundaries are compact Hausdorff; the homotopy groups of `kY` are those of
`Y` (`homotopyGroupKifyEquiv`).
-/

open scoped unitInterval Topology Topology.Homotopy
open Set StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Serre

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- Ordinary cubical weak homotopy equivalence: surjective and injective on path components and
bijective on every cubical homotopy group `π_n`, `n ≥ 0`, at every basepoint. -/
def IsCubicalWeakEquivalence (p : C(E, B)) : Prop :=
  (∀ b, ∃ e, Joined (p e) b) ∧ (∀ e e', Joined (p e) (p e') → Joined e e') ∧
    ∀ (n : ℕ) (e : E),
      Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) p (rfl : p e = p e))

instance isEmpty_cubeBoundary_zero : IsEmpty (cubeBoundary 0) := by
  rw [cubeBoundary_zero]; exact Set.isEmpty_coe_sort.2 rfl

/-! ### Coordinates `I^{m+1} ≅ I^m × I` -/

/-- `ins (x, t) = (x, t) ∈ I^{m+1}`, last coordinate `t`. -/
abbrev ins {m : ℕ} : Cube m × I ≃ₜ Cube (m + 1) := StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm

theorem ins_mem_cubeBoundary_iff {m : ℕ} (x : Cube m) (t : I) :
    ins (x, t) ∈ cubeBoundary (m + 1) ↔ t = 0 ∨ t = 1 ∨ x ∈ cubeBoundary m := by
  rw [← splitAtLastComm_mem_cylBoundary_iff, Homeomorph.apply_symm_apply]
  simp only [bottom, lidSides, mem_union, mem_ofPred_eq, mem_prod, mem_univ, and_true]

theorem ins_mem_jar_iff {m : ℕ} (x : Cube m) (t : I) :
    ins (x, t) ∈ StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1) ↔ t = 0 ∨ x ∈ cubeBoundary m := by
  rw [← splitAtLastComm_mem_diskCylinder_iff, Homeomorph.apply_symm_apply]
  simp only [diskCylinder, bottom, mem_union, mem_ofPred_eq, mem_prod, mem_univ, and_true]

theorem mem_cubeBoundary_iff_split {m : ℕ} (y : Cube (m + 1)) :
    y ∈ cubeBoundary (m + 1) ↔ (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm y).2 = 0 ∨
      (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm y).2 = 1 ∨ (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm y).1 ∈ cubeBoundary m := by
  conv_lhs => rw [← StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm_apply_apply y]
  exact ins_mem_cubeBoundary_iff _ _

theorem mem_jar_iff_split {m : ℕ} (y : Cube (m + 1)) :
    y ∈ StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1) ↔ (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm y).2 = 0 ∨
      (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm y).1 ∈ cubeBoundary m := by
  conv_lhs => rw [← StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm_apply_apply y]
  exact ins_mem_jar_iff _ _

theorem jar_subset_cubeBoundary (m : ℕ) :
    StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar (m + 1) ⊆ cubeBoundary (m + 1) :=
  StableAdams.CubicalRelativeHomotopy.Cube.boundaryJar_subset_boundary (m + 1)

/-! ### Generalized loops as homotopy classes and as points of `Ω^N` -/

/-- A family of cube maps sending the boundary to `x₀`, curried into the generalized loop space. -/
def toGenLoopFamily {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {N : Type*} {x₀ : X}
    (G : C(Y × (N → I), X)) (hG : ∀ y, ∀ x ∈ _root_.Cube.boundary N, G (y, x) = x₀) :
    C(Y, Ω^ N X x₀) :=
  ⟨fun y => ⟨G.curry y, hG y⟩, G.curry.continuous.subtype_mk _⟩

@[simp]
theorem toGenLoopFamily_apply {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {N : Type*}
    {x₀ : X} (G : C(Y × (N → I), X)) (hG : ∀ y, ∀ x ∈ _root_.Cube.boundary N, G (y, x) = x₀)
    (y : Y) (x : N → I) :
    toGenLoopFamily G hG y x = G (y, x) := rfl

/-- Homotopy relative to the boundary of generalized loops is joinedness in `Ω^N`. -/
theorem genLoop_homotopic_iff_joined {N X : Type*} [TopologicalSpace X] {x₀ : X}
    (f g : Ω^ N X x₀) : GenLoop.Homotopic f g ↔ Joined f g := by
  constructor
  · rintro ⟨H⟩
    let F := toGenLoopFamily (x₀ := x₀) H.toContinuousMap fun t y hy => by
      show H (t, y) = x₀
      rw [H.eq_fst t hy]; exact f.2 y hy
    refine ⟨{ toContinuousMap := F, source' := ?_, target' := ?_ }⟩
    · exact GenLoop.ext _ _ fun y => H.apply_zero y
    · exact GenLoop.ext _ _ fun y => H.apply_one y
  · rintro ⟨γ⟩
    refine ⟨{ toFun := fun q => γ q.1 q.2
              continuous_toFun := continuous_eval.comp (γ.continuous.prodMap continuous_id)
              map_zero_left := fun y => by simp
              map_one_left := fun y => by simp
              prop' := fun t y hy => ?_ }⟩
    show γ t y = f y
    rw [GenLoop.boundary _ y hy, GenLoop.boundary _ y hy]

/-- A homotopy rel boundary between generalized loops, given as a cube-cylinder map. -/
theorem genLoop_homotopic_of_cyl {n : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    (u v : Ω^ (Fin n) X x₀) (L : C(Cube n × I, X)) (h0 : ∀ y, L (y, 0) = u y)
    (h1 : ∀ y, L (y, 1) = v y) (hs : ∀ y ∈ cubeBoundary n, ∀ t, L (y, t) = x₀) :
    GenLoop.Homotopic u v :=
  ⟨{ toFun := fun q => L (q.2, q.1), continuous_toFun := by fun_prop,
     map_zero_left := h0, map_one_left := h1,
     prop' := fun t y hy => by
       show L (y, t) = u y
       rw [hs y hy, GenLoop.boundary u y hy] }⟩

/-! ### Lifting helpers -/

/-- Cube-cylinder lifting with prescribed bottom and top and constant sides, from right lifting
against `∂I^{n+1}`. -/
theorem exists_cyl_lift {p : C(E, B)} {n : ℕ} (hp : HasRLPSet (cubeBoundary (n + 1)) p)
    (u v : C(Cube n, E)) (e₀ : E) (hu : ∀ y ∈ cubeBoundary n, u y = e₀)
    (hv : ∀ y ∈ cubeBoundary n, v y = e₀) (H : C(Cube n × I, B))
    (h0 : ∀ y, H (y, 0) = p (u y)) (h1 : ∀ y, H (y, 1) = p (v y))
    (hs : ∀ y ∈ cubeBoundary n, ∀ t, H (y, t) = p e₀) :
    ∃ L : C(Cube n × I, E), (∀ y, L (y, 0) = u y) ∧ (∀ y, L (y, 1) = v y) ∧
      (∀ y ∈ cubeBoundary n, ∀ t, L (y, t) = e₀) ∧ ∀ q, p (L q) = H q := by
  classical
  have hBd : HasRLPSet (bottom (Cube n) ∪ lidSides n) p :=
    hp.of_homeomorph StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm fun q => by
      rw [← splitAtLastComm_mem_cylBoundary_iff, Homeomorph.apply_symm_apply]
  let Φ : Cube n × I → E := fun q => if q.2 = 0 then u q.1 else if q.2 = 1 then v q.1 else e₀
  have h01 : (1 : I) ≠ 0 := one_ne_zero
  have hc0 : ContinuousOn Φ (bottom (Cube n)) :=
    (u.continuous.comp continuous_fst).continuousOn.congr fun q hq => by
      simp only [bottom, mem_ofPred_eq] at hq; simp [Φ, hq]
  have hc1 : ContinuousOn Φ {q : Cube n × I | q.2 = 1} :=
    (v.continuous.comp continuous_fst).continuousOn.congr fun q hq => by
      simp only [mem_ofPred_eq] at hq; simp [Φ, hq]
  have hc2 : ContinuousOn Φ (cubeBoundary n ×ˢ univ) :=
    continuousOn_const.congr fun q hq => by
      simp only [Φ]; split_ifs
      · exact hu _ hq.1
      · exact hv _ hq.1
      · rfl
  have hΦ : ContinuousOn Φ (bottom (Cube n) ∪ lidSides n) :=
    hc0.union_of_isClosed (hc1.union_of_isClosed hc2 (isClosed_eq continuous_snd continuous_const)
      ((isClosed_cubeBoundary n).prod isClosed_univ)) (isClosed_bottom _) (isClosed_lidSides n)
  obtain ⟨L, hL, hpL⟩ := hBd ⟨_, hΦ.domRestrict⟩ H fun ⟨q, hq⟩ => by
    show H q = p (Φ q)
    obtain ⟨y, t⟩ := q
    simp only [Φ]
    split_ifs with ht0 ht1
    · subst ht0; exact h0 y
    · subst ht1; exact h1 y
    · simp only [bottom, lidSides, mem_union, mem_ofPred_eq, mem_prod, mem_univ, and_true] at hq
      rcases hq with h | h | h
      · exact absurd h ht0
      · exact absurd h ht1
      · exact hs y h t
  have hLΦ : ∀ q ∈ bottom (Cube n) ∪ lidSides n, L q = Φ q := fun q hq => hL ⟨q, hq⟩
  refine ⟨L, fun y => ?_, fun y => ?_, fun y hy t => ?_, fun q => ?_⟩
  · rw [hLΦ _ (Or.inl rfl)]; simp [Φ]
  · rw [hLΦ _ (Or.inr (Or.inl rfl))]; simp [Φ, h01]
  · rw [hLΦ _ (Or.inr (Or.inr ⟨hy, trivial⟩))]
    simp only [Φ]; split_ifs
    exacts [hu y hy, hv y hy, rfl]
  · exact congrArg (fun f : C(Cube n × I, B) => f q) hpL

/-! ### Disk-boundary lifting gives a Serre fibration and a cubical weak equivalence -/

/-- The point of `I^0`. -/
def cube0 : Cube 0 := fun i => i.elim0

theorem eq_cube0 (x : Cube 0) : x = cube0 := funext fun i => i.elim0

/-- The empty map `∂I^0 → X`. -/
def emptyBoundaryMap (X : Type*) [TopologicalSpace X] : C(cubeBoundary 0, X) :=
  ⟨fun s => isEmptyElim s, continuous_of_const fun s => isEmptyElim s⟩

variable {p : C(E, B)}

theorem exists_preimage_of_hasRLPSet_zero (hp : HasRLPSet (cubeBoundary 0) p) (b : B) :
    ∃ e, p e = b := by
  obtain ⟨l, -, hpl⟩ := hp (emptyBoundaryMap E) (ContinuousMap.const _ b) fun s => isEmptyElim s
  exact ⟨l cube0, congrArg (fun f : C(Cube 0, B) => f cube0) hpl⟩

theorem joined_of_hasRLPSet_one (hp : HasRLPSet (cubeBoundary 1) p) {e e' : E}
    (h : Joined (p e) (p e')) : Joined e e' := by
  obtain ⟨β⟩ := h
  obtain ⟨L, hL0, hL1, -, -⟩ := exists_cyl_lift (n := 0) hp (ContinuousMap.const _ e)
    (ContinuousMap.const _ e') e (fun y hy => by rw [cubeBoundary_zero] at hy; exact hy.elim)
    (fun y hy => by rw [cubeBoundary_zero] at hy; exact hy.elim)
    ⟨fun q => β q.2, by fun_prop⟩ (fun y => by simp) (fun y => by simp)
    (fun y hy => by rw [cubeBoundary_zero] at hy; exact hy.elim)
  exact ⟨{ toFun := fun t => L (cube0, t), continuous_toFun := (by fun_prop),
           source' := hL0 cube0, target' := hL1 cube0 }⟩

theorem homotopyGroupMap_surjective_of_hasRLPSet {n : ℕ} (hp : HasRLPSet (cubeBoundary n) p)
    (e : E) : Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) p (rfl : p e = p e)) := by
  intro β
  induction β using Quotient.inductionOn with
  | h g =>
  obtain ⟨l, hl, hpl⟩ := hp (ContinuousMap.const _ e) g.1 fun s => g.2 s.1 s.2
  refine ⟨⟦⟨l, fun y hy => hl ⟨y, hy⟩⟩⟧, ?_⟩
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
  congr 1
  exact GenLoop.ext _ _ fun y => congrArg (fun f : C(Cube n, B) => f y) hpl

theorem homotopyGroupMap_injective_of_hasRLPSet {n : ℕ} (hp : HasRLPSet (cubeBoundary (n + 1)) p)
    (e : E) : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) p (rfl : p e = p e)) := by
  intro α α' h
  induction α using Quotient.inductionOn with
  | h u =>
  induction α' using Quotient.inductionOn with
  | h v =>
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk] at h
  obtain ⟨H⟩ := Quotient.exact h
  obtain ⟨L, hL0, hL1, hLs, -⟩ := exists_cyl_lift hp u.1 v.1 e (fun y hy => u.2 y hy)
    (fun y hy => v.2 y hy) ⟨fun q => H (q.2, q.1), by fun_prop⟩ (fun y => H.apply_zero y)
    (fun y => H.apply_one y) (fun y hy t => by
      show H (t, y) = p e
      rw [H.eq_fst t hy]; exact congrArg p (u.2 y hy))
  exact Quotient.sound (genLoop_homotopic_of_cyl u v L hL0 hL1 hLs)

/-- Right lifting against every `∂I^r ⊆ I^r` gives a Serre fibration and a cubical weak homotopy
equivalence. -/
theorem isSerreFibration_and_isCubicalWeakEquivalence_of_hasRLPSet_cubeBoundary
    (hp : ∀ r, HasRLPSet (cubeBoundary r) p) :
    IsSerreFibration p ∧ IsCubicalWeakEquivalence p :=
  ⟨isSerreFibration_of_hasRLPSet_cubeBoundary hp,
    fun b => (exists_preimage_of_hasRLPSet_zero (hp 0) b).imp fun e (he : p e = b) =>
      he ▸ Joined.refl _,
    fun _ _ h => joined_of_hasRLPSet_one (hp 1) h,
    fun n e => ⟨homotopyGroupMap_injective_of_hasRLPSet (hp (n + 1)) e,
      homotopyGroupMap_surjective_of_hasRLPSet (hp n) e⟩⟩

/-! ### Serre fibrations that are cubical weak equivalences lift against disk boundaries -/

/-- Every map to a point is a Serre fibration (the homotopy extension property of cubes). -/
theorem isSerreFibration_toUnit (X : Type*) [TopologicalSpace X] :
    IsSerreFibration (ContinuousMap.const X ()) :=
  fun _ g _ _ => ⟨g.comp ⟨Prod.fst, continuous_fst⟩, fun _ => rfl, by ext⟩

/-- Relative disk-cylinder lifting with bottom data `f₀` and side data a function `S` continuous on
`∂I^k × I`. -/
theorem HasRLPSet.lift_diskCylinder {k : ℕ} (hp : HasRLPSet (diskCylinder k) p)
    (f₀ : C(Cube k, E)) (S : Cube k × I → E) (hS : ContinuousOn S (cubeBoundary k ×ˢ univ))
    (h0 : ∀ y ∈ cubeBoundary k, S (y, 0) = f₀ y) (H : C(Cube k × I, B))
    (hH0 : ∀ y, H (y, 0) = p (f₀ y)) (hHS : ∀ y ∈ cubeBoundary k, ∀ s, H (y, s) = p (S (y, s))) :
    ∃ L : C(Cube k × I, E), (∀ y, L (y, 0) = f₀ y) ∧
      (∀ y ∈ cubeBoundary k, ∀ s, L (y, s) = S (y, s)) ∧ ∀ q, p (L q) = H q := by
  classical
  let Φ : Cube k × I → E := fun q => if q.2 = 0 then f₀ q.1 else S q
  have hc0 : ContinuousOn Φ (bottom (Cube k)) :=
    (f₀.continuous.comp continuous_fst).continuousOn.congr fun q hq => by
      simp only [bottom, mem_ofPred_eq] at hq; simp [Φ, hq]
  have hc1 : ContinuousOn Φ (cubeBoundary k ×ˢ univ) :=
    hS.congr fun q hq => by
      simp only [Φ]; split_ifs with h
      · obtain ⟨y, t⟩ := q; change t = 0 at h; subst h; exact (h0 y hq.1).symm
      · rfl
  have hΦ : ContinuousOn Φ (diskCylinder k) :=
    hc0.union_of_isClosed hc1 (isClosed_bottom _) ((isClosed_cubeBoundary k).prod isClosed_univ)
  obtain ⟨L, hL, hpL⟩ := hp ⟨_, hΦ.domRestrict⟩ H fun ⟨q, hq⟩ => by
    show H q = p (Φ q)
    obtain ⟨y, t⟩ := q
    simp only [Φ]
    split_ifs with ht
    · change t = 0 at ht; subst ht; exact hH0 y
    · rcases hq with h | h
      · exact absurd h ht
      · exact hHS y h.1 t
  have hLΦ : ∀ q ∈ diskCylinder k, L q = Φ q := fun q hq => hL ⟨q, hq⟩
  refine ⟨L, fun y => ?_, fun y hy t => ?_, fun q => ?_⟩
  · rw [hLΦ _ (Or.inl rfl)]; simp [Φ]
  · rw [hLΦ _ (Or.inr ⟨hy, trivial⟩)]
    simp only [Φ]; split_ifs with h
    · subst h; exact (h0 y hy).symm
    · rfl
  · exact congrArg (fun f : C(Cube k × I, B) => f q) hpL

theorem continuous_genLoopMap {N : Type*} (p : C(E, B)) (e : E) :
    Continuous fun g : Ω^ N E e => StableAdams.CubicalRelativeHomotopy.GenLoop.map p (rfl : p e = p e) g :=
  ((ContinuousMap.continuous_postcomp p).comp continuous_subtype_val).subtype_mk _

theorem genLoopMap_const {N : Type*} (p : C(E, B)) (e : E) :
    StableAdams.CubicalRelativeHomotopy.GenLoop.map p (rfl : p e = p e) (GenLoop.const : Ω^ N E e) = GenLoop.const := rfl

/-- Surjectivity on `π_{m+1}` lifts loops at the constant point of `Ω^m` up to homotopy. -/
theorem exists_loop_lift {m : ℕ} {e : E}
    (hsurj : Function.Surjective
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) p (rfl : p e = p e)))
    (δ : Path (GenLoop.const : Ω^ (Fin m) B (p e)) GenLoop.const) :
    ∃ τ : Path (GenLoop.const : Ω^ (Fin m) E e) GenLoop.const,
      (τ.map (continuous_genLoopMap p e) :
        Path (GenLoop.const : Ω^ (Fin m) B (p e)) GenLoop.const).Homotopic δ := by
  let sp := StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (n := m)
  let δh : Ω^ (Fin (m + 1)) B (p e) :=
    ⟨⟨fun y => δ (sp y).2 (sp y).1, continuous_eval.comp
      ((δ.continuous.comp (continuous_snd.comp sp.continuous)).prodMk
        (continuous_fst.comp sp.continuous))⟩, fun y hy => by
      replace hy := (mem_cubeBoundary_iff_split y).1 hy
      show δ (sp y).2 (sp y).1 = p e
      rcases hy with h | h | h
      · rw [h, δ.source]; rfl
      · rw [h, δ.target]; rfl
      · exact GenLoop.boundary _ _ h⟩
  obtain ⟨α, hα⟩ := hsurj ⟦δh⟧
  induction α using Quotient.inductionOn with
  | h τh =>
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk] at hα
  obtain ⟨H⟩ := Quotient.exact hα
  have hτb : ∀ x ∈ cubeBoundary m, ∀ t, τh (ins (x, t)) = e := fun x hx t =>
    GenLoop.boundary _ _ ((ins_mem_cubeBoundary_iff x t).2 (Or.inr (Or.inr hx)))
  let τ : Path (GenLoop.const : Ω^ (Fin m) E e) GenLoop.const :=
    { toContinuousMap := toGenLoopFamily (x₀ := e)
        ⟨fun q : I × Cube m => τh (ins (q.2, q.1)), by fun_prop⟩ fun t x hx => hτb x hx t
      source' := GenLoop.ext _ _ fun x =>
        GenLoop.boundary τh _ ((ins_mem_cubeBoundary_iff x 0).2 (Or.inl rfl))
      target' := GenLoop.ext _ _ fun x =>
        GenLoop.boundary τh _ ((ins_mem_cubeBoundary_iff x 1).2 (Or.inr (Or.inl rfl))) }
  refine ⟨τ, ⟨?_⟩⟩
  have hF : ∀ (q : I × I), ∀ x ∈ _root_.Cube.boundary (Fin m), H (q.1, ins (x, q.2)) = p e :=
    fun q x hx => by
      rw [H.eq_fst q.1 ((ins_mem_cubeBoundary_iff x q.2).2 (Or.inr (Or.inr hx)))]
      exact congrArg p (hτb x hx q.2)
  let F := toGenLoopFamily (x₀ := p e)
    ⟨fun q : (I × I) × Cube m => H (q.1.1, ins (q.2, q.1.2)), by fun_prop⟩ fun q x hx => hF q x hx
  exact
    { toContinuousMap := F
      map_zero_left := fun t => GenLoop.ext _ _ fun x => H.apply_zero (ins (x, t))
      map_one_left := fun t => GenLoop.ext _ _ fun x => by
        show H (1, ins (x, t)) = δ t x
        rw [H.apply_one]
        show δ (sp (ins (x, t))).2 (sp (ins (x, t))).1 = δ t x
        simp only [sp, ins, Homeomorph.apply_symm_apply]
      prop' := fun s t ht => GenLoop.ext _ _ fun x => by
        show H (s, ins (x, t)) = p (τh (ins (x, t)))
        rw [H.eq_fst s]
        · rfl
        · refine (ins_mem_cubeBoundary_iff x t).2 ?_
          rcases ht with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h) }

/-- The lifting problem for `∂I^{m+1} ⊆ I^{m+1}` whose boundary data are constant on the jar
`I^m × {0} ∪ ∂I^m × I` is solvable for a Serre fibration that is a cubical weak equivalence. -/
theorem exists_lift_of_jar_const (hS : IsSerreFibration p) (hW : IsCubicalWeakEquivalence p)
    {m : ℕ} (e : E) (a : C(cubeBoundary (m + 1), E))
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
    have h2 := (hW.2.2 m e).1 (a₁ := ⟦GenLoop.const⟧) (a₂ := ⟦γ⟧) (by
      rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
      exact Quotient.sound h1)
    exact Quotient.exact h2
  obtain ⟨K⟩ := (genLoop_homotopic_iff_joined _ _).1 hγ
  let pK : Path (GenLoop.const : Ω^ (Fin m) B (p e)) pγ := K.map hc
  -- surjectivity on `π_{m+1}` corrects the difference loop
  obtain ⟨τ, hτ⟩ := exists_loop_lift (hW.2.2 (m + 1) e).2 (β.trans pK.symm)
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

/-- A Serre fibration that is a cubical weak equivalence lifts against `∂I^{m+1} ⊆ I^{m+1}`:
first deform the boundary data to be constant on the jar, then lift. -/
theorem hasRLPSet_cubeBoundary_succ_of (hS : IsSerreFibration p) (hW : IsCubicalWeakEquivalence p)
    (m : ℕ) : HasRLPSet (cubeBoundary (m + 1)) p := by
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
  let aJ : Cube (m + 1) × I → E := fun q => a (cB q)
  have haJc : Continuous aJ := a.continuous.comp hcB
  have haJ0 : ∀ y (hy : y ∈ J), aJ (y, 0) = a ⟨y, hJsub hy⟩ := fun y hy => by
    show a ⟨ρ (sc (y, 0)), _⟩ = _
    congr 1; apply Subtype.ext; show (ρ (sc (y, 0)) : Cube (m + 1)) = y
    rw [hsc0, hρ y hy]
  let e := aJ (fun _ => 0, 1)
  have haJ1 : ∀ y, aJ (y, 1) = e := fun y => by
    show a ⟨ρ (sc (y, 1)), _⟩ = a ⟨ρ (sc (fun _ => 0, 1)), _⟩
    simp only [hsc1 y]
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
  obtain ⟨l₁, hl₁, hpl₁⟩ := exists_lift_of_jar_const hS hW e a₁ (fun s hs => hA1 s.1 hs) b₁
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

/-- A Serre fibration that is a cubical weak equivalence has the right lifting property against
`∂I^0 = ∅ ⊆ I^0`. -/
theorem hasRLPSet_cubeBoundary_zero_of (hS : IsSerreFibration p)
    (hW : IsCubicalWeakEquivalence p) : HasRLPSet (cubeBoundary 0) p := by
  intro g h _
  obtain ⟨e, ⟨β⟩⟩ := hW.1 (h cube0)
  obtain ⟨L, -, hpL⟩ := hS 0 (ContinuousMap.const _ e) ⟨fun q => β q.2, by fun_prop⟩
    fun x => by simp
  refine ⟨ContinuousMap.const _ (L (cube0, 1)), fun s => isEmptyElim s, ?_⟩
  ext x
  rw [eq_cube0 x]
  have := congrArg (fun f : C(Cube 0 × I, B) => f (cube0, 1)) hpL
  simpa using this

/-- **Disk-boundary lifting detects trivial Serre fibrations.** For a continuous map of arbitrary
spaces, right lifting against every `∂I^r ⊆ I^r`, `r ≥ 0`, is equivalent to being a Serre
fibration and a cubical weak homotopy equivalence. -/
theorem hasRLPSet_cubeBoundary_iff (p : C(E, B)) :
    (∀ r, HasRLPSet (cubeBoundary r) p) ↔ IsSerreFibration p ∧ IsCubicalWeakEquivalence p :=
  ⟨isSerreFibration_and_isCubicalWeakEquivalence_of_hasRLPSet_cubeBoundary, fun ⟨hS, hW⟩ r =>
    match r with
    | 0 => hasRLPSet_cubeBoundary_zero_of hS hW
    | m + 1 => hasRLPSet_cubeBoundary_succ_of hS hW m⟩

/-! ### The `k`-space form: cube tests are unchanged by `k`-ification -/

section KSpace

open Topology StableAdams.ArithmeticFractureSquare.CompactTest

universe u

/-- A compact Hausdorff space (in `Type`) is generated by the compact Hausdorff test spaces of any
universe. -/
theorem isGeneratedBy_tests_of_compact (K : Type) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] : IsGeneratedBy tests.{u} K := by
  have : IsGeneratedBy tests.{u} (ULift.{u} K) :=
    inferInstanceAs (IsGeneratedBy tests.{u} (tests (CompHaus.of (ULift.{u} K))))
  exact (Homeomorph.ulift : ULift.{u} K ≃ₜ K).isQuotientMap.isGeneratedBy

/-- Maps from a compact Hausdorff space into `kY` are the continuous maps into `Y`. -/
theorem continuous_kify_iff {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {Y : Type*} [TopologicalSpace Y] (f : K → kify.{u} Y) :
    Continuous f ↔ Continuous (WithGeneratedByTopology.equiv ∘ f) := by
  have := isGeneratedBy_tests_of_compact.{u} K
  refine ⟨fun h => WithGeneratedByTopology.continuous_equiv.comp h, fun h => ?_⟩
  exact ((toKify.{u} (T := K) (Z := Y)).symm ⟨_, h.continuousGeneratedBy⟩).continuous

/-- A continuous map from a compact Hausdorff space into `Y`, viewed into `kY`. -/
def toKifyMap {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {Y : Type*}
    [TopologicalSpace Y] (f : C(K, Y)) : C(K, kify.{u} Y) :=
  ⟨WithGeneratedByTopology.equiv.symm ∘ f, (continuous_kify_iff _).2 f.continuous⟩

/-- A continuous map into `kY`, viewed into `Y`. -/
def ofKifyMap {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y] (f : C(K, kify.{u} Y)) :
    C(K, Y) :=
  ⟨WithGeneratedByTopology.equiv ∘ f, WithGeneratedByTopology.continuous_equiv.comp f.continuous⟩

variable {p : C(E, B)}

/-- The Serre (cube-cylinder) condition is unchanged by `k`-ification of source and target. -/
theorem isSerreFibration_kifyMap_iff :
    IsSerreFibration (kifyMap.{u} p) ↔ IsSerreFibration p := by
  constructor
  · intro h m g H hH
    obtain ⟨L, hL, hpL⟩ := h m (toKifyMap.{u} g) (toKifyMap.{u} H) hH
    exact ⟨ofKifyMap L, hL, by ext q; exact congrArg (fun f : C(Cube m × I, kify.{u} B) => f q) hpL⟩
  · intro h m g H hH
    obtain ⟨L, hL, hpL⟩ := h m (ofKifyMap g) (ofKifyMap H) hH
    exact ⟨toKifyMap.{u} L, hL, by ext q; exact congrArg (fun f : C(Cube m × I, B) => f q) hpL⟩

theorem joined_kify_iff {Y : Type*} [TopologicalSpace Y] (x y : kify.{u} Y) :
    Joined x y ↔ Joined (WithGeneratedByTopology.equiv x) (WithGeneratedByTopology.equiv y) := by
  constructor
  · rintro ⟨γ⟩
    exact ⟨{ toContinuousMap := ofKifyMap γ.toContinuousMap, source' := γ.source,
             target' := γ.target }⟩
  · rintro ⟨γ⟩
    exact ⟨{ toContinuousMap := toKifyMap.{u} γ.toContinuousMap, source' := γ.source,
             target' := γ.target }⟩

/-- Generalized loops in `kY` are generalized loops in `Y`. -/
def genLoopKifyEquiv (n : ℕ) {Y : Type*} [TopologicalSpace Y] (y : kify.{u} Y) :
    Ω^ (Fin n) (kify.{u} Y) y ≃ Ω^ (Fin n) Y (WithGeneratedByTopology.equiv y) where
  toFun f := ⟨ofKifyMap f.1, f.2⟩
  invFun g := ⟨toKifyMap.{u} g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem genLoopKifyEquiv_homotopic_iff (n : ℕ) {Y : Type*} [TopologicalSpace Y]
    (y : kify.{u} Y) (f g : Ω^ (Fin n) (kify.{u} Y) y) :
    GenLoop.Homotopic (genLoopKifyEquiv n y f) (genLoopKifyEquiv n y g) ↔
      GenLoop.Homotopic f g := by
  constructor
  · rintro ⟨H⟩
    exact ⟨{ toContinuousMap := toKifyMap.{u} H.toContinuousMap, map_zero_left := H.apply_zero,
             map_one_left := H.apply_one, prop' := fun t x hx => H.eq_fst t hx }⟩
  · rintro ⟨H⟩
    exact ⟨{ toContinuousMap := ofKifyMap H.toContinuousMap, map_zero_left := H.apply_zero,
             map_one_left := H.apply_one, prop' := fun t x hx => H.eq_fst t hx }⟩

/-- The cubical homotopy groups of `kY` are those of `Y`. -/
def homotopyGroupKifyEquiv (n : ℕ) {Y : Type*} [TopologicalSpace Y] (y : kify.{u} Y) :
    HomotopyGroup (Fin n) (kify.{u} Y) y ≃ HomotopyGroup (Fin n) Y (WithGeneratedByTopology.equiv y) :=
  Quotient.congr (genLoopKifyEquiv n y) fun f g => (genLoopKifyEquiv_homotopic_iff n y f g).symm

theorem homotopyGroupKifyEquiv_map (n : ℕ) (e : kify.{u} E)
    (α : HomotopyGroup (Fin n) (kify.{u} E) e) :
    homotopyGroupKifyEquiv n (kifyMap.{u} p e)
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (kifyMap.{u} p) rfl α) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p rfl (homotopyGroupKifyEquiv n e α) := by
  induction α using Quotient.inductionOn with
  | h f => rfl

/-- Cubical weak homotopy equivalence is unchanged by `k`-ification of source and target. -/
theorem isCubicalWeakEquivalence_kifyMap_iff :
    IsCubicalWeakEquivalence (kifyMap.{u} p) ↔ IsCubicalWeakEquivalence p := by
  have hπ : ∀ (n : ℕ) (e : kify.{u} E),
      Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (kifyMap.{u} p)
        (rfl : kifyMap.{u} p e = kifyMap.{u} p e)) ↔
        Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) p
          (rfl : p (WithGeneratedByTopology.equiv e) = p (WithGeneratedByTopology.equiv e))) := by
    intro n e
    have hcomm : (homotopyGroupKifyEquiv n (kifyMap.{u} p e)) ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (kifyMap.{u} p)
          (rfl : kifyMap.{u} p e = kifyMap.{u} p e) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p rfl ∘ (homotopyGroupKifyEquiv n e) :=
      funext (homotopyGroupKifyEquiv_map n e)
    rw [← (homotopyGroupKifyEquiv n (kifyMap.{u} p e)).bijective.of_comp_iff', hcomm]
    exact Function.Bijective.of_comp_iff _ (homotopyGroupKifyEquiv n e).bijective
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun b => ?_, fun e e' h => ?_, fun n e => ?_⟩
    · obtain ⟨e, he⟩ := h1 (WithGeneratedByTopology.equiv.symm b)
      exact ⟨WithGeneratedByTopology.equiv e, (joined_kify_iff _ _).1 he⟩
    · exact (joined_kify_iff (WithGeneratedByTopology.equiv.symm e)
        (WithGeneratedByTopology.equiv.symm e')).1
        (h2 _ _ ((joined_kify_iff _ _).2 h))
    · exact (hπ n (WithGeneratedByTopology.equiv.symm e)).1 (h3 n _)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun b => ?_, fun e e' h => ?_, fun n e => ?_⟩
    · obtain ⟨e, he⟩ := h1 (WithGeneratedByTopology.equiv b)
      exact ⟨WithGeneratedByTopology.equiv.symm e, (joined_kify_iff _ _).2 he⟩
    · exact (joined_kify_iff _ _).2 (h2 _ _ ((joined_kify_iff _ _).1 h))
    · exact (hπ n e).2 (h3 n _)

end KSpace

end StableAdams.ArithmeticFractureSquare.Serre
