module

public import StableAdams.Topology.CWComplex.Classical.ReducedSuspension
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.MapHom
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.CubeCoordinates
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Naturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Absolute and relative suspension of cubes

Suspension on the actual cube groups. `Σ X = ReducedSuspensionCWStructure.Susp x₀` is the ordinary quotient of the
k-product `k(I × X)` (interval coordinate first) by `(∂I × X) ∪ (I × {x₀})`; `[u, x]` is
`Susp.mk x₀ (u, x)`. For a subspace `A ∋ a`, `ΣA ⊆ ΣX` is the set `suspSub A` of classes
`[u, x]`, `x ∈ A` (the image of `Σ(A ↪ X)`).

* `sAbs p (x, u) = [u, p x]` (`sAbs_apply`), with the new coordinate `u` LAST;
* `sRel b (x, u, t) = [u, b (x, t)]` (`sRel_apply_snoc`), keeping the distinguished `t` last;
* both descend to homotopy classes and are homomorphisms (`sAbsHom`, `sRelHom`) because they
  commute literally with reversed concatenation in an old free coordinate
  (`sAbs_transAt`, `sRel_transAt`);
* naturality in based maps / pair maps (`sAbs_natural`, `sRel_natural`);
* `∂ ∘ S_rel = Σ(A ↪ X)_* ∘ S_abs ∘ ∂` with no sign (`bdGen_sRel`, `bdHom_comp_sRelHom`);
* for a spectrum `E`, the realized structure map `σₙ : Σ|Eₙ| → |Eₙ₊₁|`, `[u, e] ↦ σ(e, u)`,
  satisfies `σₙ ∘ S_abs = suspLoop`, the transition of the sequential stable-group definition
  (`realSigma_sAbs`);
* pointed spaces `PtSp` and their iterated suspensions `PtSp.iter` (`Σ^k P`, each new suspension
  outermost).
-/

open scoped unitInterval Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp

/-! ### Tuple lemmas -/

theorem init_update_castSucc' {α : Type*} {m : ℕ} (y : Fin (m + 1) → α) (i : Fin m) (v : α) :
    Fin.init (Function.update y i.castSucc v) = Function.update (Fin.init y) i v := by
  rw [Fin.init_update_castSucc]

theorem update_castSucc_last {α : Type*} {m : ℕ} (y : Fin (m + 1) → α) (i : Fin m) (v : α) :
    Function.update y i.castSucc v (Fin.last m) = y (Fin.last m) :=
  Function.update_of_ne (Fin.castSucc_ne_last i).symm _ _

/-! ### The pair map into the suspension -/

section Basic

variable {X : Type u} [TopologicalSpace X] (x₀ : X)

/-- `[u, x] ∈ Σ X`. -/
def sm (u : I) (x : X) : Susp x₀ := Susp.mk x₀ (show KSpace (I × X) from (u, x))

theorem continuous_sm_comp {Z : Type} [TopologicalSpace Z] [SequentialSpace Z] {f : Z → I}
    {g : Z → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => sm x₀ (f z) (g z) :=
  (Susp.continuous_mk x₀).comp
    (continuous_toKSpace_of (Y := I × X) (fun z => (f z, g z)) (hf.prodMk hg))

theorem sm_eq_pt_of_end {u : I} (hu : u = 0 ∨ u = 1) (x : X) : sm x₀ u x = Susp.pt x₀ :=
  Susp.mk_eq_pt (Or.inl hu)

theorem sm_base (u : I) : sm x₀ u x₀ = Susp.pt x₀ := Susp.mk_eq_pt (Or.inr rfl)

theorem susp_map_sm {Y : Type u} [TopologicalSpace Y] {y₀ : Y} (g : C(X, Y)) (hg : g x₀ = y₀)
    (u : I) (x : X) : Susp.map g hg (sm x₀ u x) = sm y₀ u (g x) := rfl

end Basic

/-! ### Absolute suspension -/

section Absolute

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- **`S_abs`**: `(x, u) ↦ [u, p x]`, the new coordinate `u` last. -/
def sAbs {d : ℕ} (p : Ω^ (Fin d) X x₀) : Ω^ (Fin (d + 1)) (Susp x₀) (Susp.pt x₀) :=
  ⟨⟨fun y => sm x₀ (y (Fin.last d)) (p (Fin.init y)),
    continuous_sm_comp x₀ (continuous_apply _)
      (p.1.continuous.comp (continuous_pi fun j => continuous_apply (Fin.castSucc j)))⟩,
    fun y hy => by
      obtain ⟨i, hi⟩ := hy
      change sm x₀ (y (Fin.last d)) (p (Fin.init y)) = _
      refine Fin.lastCases (fun hi => sm_eq_pt_of_end x₀ hi _) (fun j hj => ?_) i hi
      rw [show p (Fin.init y) = x₀ from p.2 (Fin.init y) ⟨j, hj⟩]
      exact sm_base x₀ _⟩

theorem sAbs_apply {d : ℕ} (p : Ω^ (Fin d) X x₀) (y : I^ Fin (d + 1)) :
    sAbs p y = sm x₀ (y (Fin.last d)) (p (Fin.init y)) := rfl

theorem sAbs_apply_snoc {d : ℕ} (p : Ω^ (Fin d) X x₀) (x : I^ Fin d) (u : I) :
    sAbs p (Fin.snoc x u) = sm x₀ u (p x) := by
  rw [sAbs_apply, Fin.snoc_last, Fin.init_snoc]

theorem sAbs_homotopic {d : ℕ} {p q : Ω^ (Fin d) X x₀} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (sAbs p) (sAbs q) := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun sy => sm x₀ (sy.2 (Fin.last d)) (H (sy.1, Fin.init sy.2))
            continuous_toFun := continuous_sm_comp x₀
              ((continuous_apply _).comp continuous_snd)
              (H.continuous.comp (continuous_fst.prodMk
                ((continuous_pi fun j => continuous_apply (Fin.castSucc j)).comp continuous_snd)))
            map_zero_left := fun y => by simp [sAbs_apply]
            map_one_left := fun y => by simp [sAbs_apply]
            prop' := fun s y hy => ?_ }⟩
  obtain ⟨i, hi⟩ := hy
  change sm x₀ (y (Fin.last d)) (H (s, Fin.init y)) = sAbs p y
  rw [sAbs_apply]
  refine Fin.lastCases (fun hi => ?_) (fun j hj => ?_) i hi
  · rw [sm_eq_pt_of_end x₀ hi, sm_eq_pt_of_end x₀ hi]
  · rw [H.eq_fst s ⟨j, hj⟩]
    rfl

/-- `S_abs` commutes literally with reversed concatenation in an old free coordinate. -/
theorem sAbs_transAt {d : ℕ} (i : Fin d) (p q : Ω^ (Fin d) X x₀) :
    sAbs (GenLoop.transAt i p q) = GenLoop.transAt i.castSucc (sAbs p) (sAbs q) := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y => ?_
  change sm x₀ _ (GenLoop.transAt i p q (Fin.init y)) = GenLoop.transAt i.castSucc _ _ y
  rw [GenLoop.transAt_apply, GenLoop.transAt_apply]
  have hi : Fin.init y i = y i.castSucc := rfl
  rw [hi]
  split_ifs
  · rw [sAbs_apply, init_update_castSucc', update_castSucc_last]
  · rw [sAbs_apply, init_update_castSucc', update_castSucc_last]

/-- `S_abs` on homotopy classes. -/
def sAbsMap (d : ℕ) : HomotopyGroup (Fin d) X x₀ → HomotopyGroup (Fin (d + 1)) (Susp x₀) (Susp.pt x₀) :=
  Quotient.map sAbs fun _ _ h => sAbs_homotopic h

theorem sAbs_const {d : ℕ} : sAbs (GenLoop.const : Ω^ (Fin d) X x₀) = GenLoop.const := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y => ?_
  exact sm_base x₀ _

/-- **`S_abs` is a homomorphism** `π_(n+1) X → π_(n+2) Σ X`. -/
def sAbsHom (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) X x₀ →* HomotopyGroup (Fin (n + 2)) (Susp x₀) (Susp.pt x₀) where
  toFun := sAbsMap (n + 1)
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    exact congrArg (Quotient.mk _) sAbs_const
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h q => ?_
    have h1 := HomotopyGroup.mul_mk (0 : Fin (n + 1)) p q
    have h2 := HomotopyGroup.mul_mk (0 : Fin (n + 1)).castSucc (sAbs p) (sAbs q)
    exact (congrArg (sAbsMap (n + 1)) h1).trans
      ((congrArg (Quotient.mk _) (sAbs_transAt 0 q p)).trans h2.symm)

theorem sAbsHom_mk (n : ℕ) (p : Ω^ (Fin (n + 1)) X x₀) :
    sAbsHom n (⟦p⟧ : HomotopyGroup (Fin (n + 1)) X x₀) = ⟦sAbs p⟧ := rfl

/-- Naturality of `S_abs` in based maps. -/
theorem sAbs_natural {Y : Type u} [TopologicalSpace Y] {y₀ : Y} {d : ℕ} (g : C(X, Y))
    (hg : g x₀ = y₀) (p : Ω^ (Fin d) X x₀) :
    GenLoop.map (Susp.map g hg) (Susp.map_pt g hg) (sAbs p) = sAbs (GenLoop.map g hg p) :=
  rfl

end Absolute

section Incl

/-- `Σ A ⊆ Σ X`: the classes `[u, x]` with `x ∈ A`. -/
def suspSub {X : Type u} [TopologicalSpace X] (A : Set X) (x₀ : X) : Set (Susp x₀) :=
  {z | ∃ u : I, ∃ x ∈ A, z = sm x₀ u x}

/-- The basepoint of the pair `(Σ X, Σ A)`. -/
def suspPt {X : Type u} [TopologicalSpace X] {A : Set X} (a : A) : suspSub A (a : X) :=
  ⟨Susp.pt (a : X), ⟨0, a, a.2, rfl⟩⟩

/-- The inclusion `Σ A → Σ X` corestricted to `suspSub A`, `[u, x] ↦ [u, x]`. -/
def suspIncl {X : Type u} [TopologicalSpace X] (A' : Set X) (a' : A') :
    C(Susp a', suspSub A' (a' : X)) :=
  ⟨fun z => ⟨Susp.map ⟨Subtype.val, continuous_subtype_val⟩ rfl z, by
      obtain ⟨p, rfl⟩ := Susp.mk_surjective a' z
      exact ⟨(show I × A' from p).1, ((show I × A' from p).2 : X), (show I × A' from p).2.2, rfl⟩⟩,
    (Susp.map ⟨Subtype.val, continuous_subtype_val⟩ rfl).continuous.subtype_mk _⟩

theorem suspIncl_pt {X : Type u} [TopologicalSpace X] (A' : Set X) (a' : A') : suspIncl A' a' (Susp.pt a') = suspPt a' :=
  Subtype.ext (Susp.map_pt _ _)

end Incl

/-! ### The suspended pair and relative suspension -/

section Relative

variable {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}

theorem sm_mem_suspSub {x₀ : X} (u : I) {x : X} (hx : x ∈ A) : sm x₀ u x ∈ suspSub A x₀ :=
  ⟨u, x, hx, rfl⟩

/-- The relative cube coordinates `(x, t)` of `(x, u, t)`. -/
def relArg {e : ℕ} (y : I^ Fin (e + 2)) : I^ Fin (e + 1) :=
  Fin.snoc (Fin.init (Fin.init y)) (y (Fin.last (e + 1)))

theorem relArg_snoc {e : ℕ} (x : I^ Fin e) (u t : I) :
    relArg (Fin.snoc (Fin.snoc x u) t : I^ Fin (e + 2)) = Fin.snoc x t := by
  simp only [relArg, Fin.init_snoc, Fin.snoc_last]

theorem continuous_relArg {e : ℕ} : Continuous (relArg (e := e)) := by
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp only [relArg, Fin.snoc_last]; exact continuous_apply _
  · simp only [relArg, Fin.snoc_castSucc]; exact continuous_apply _

/-- **`S_rel`**: `(x, u, t) ↦ [u, b (x, t)]`; the relative coordinate `t` stays last. -/
def sRel {e : ℕ} (b : RelGenLoop (e + 1) X A a) :
    RelGenLoop (e + 2) (Susp (a : X)) (suspSub A (a : X)) (suspPt a) :=
  ⟨⟨fun y => sm (a : X) (Fin.init y (Fin.last e)) (b.1 (relArg y)),
    continuous_sm_comp (a : X) (continuous_apply _) (b.1.continuous.comp continuous_relArg)⟩, by
    rw [relCube_mem_iff_prod]
    have hb := (relCube_mem_iff_prod b.1).1 b.2
    simp only [ProdRelCube, Set.mem_ofPred_eq, toProd_apply] at hb ⊢
    obtain ⟨h1, h2, h3⟩ := hb
    simp only [ContinuousMap.coe_mk]
    refine ⟨fun w => ?_, fun w hw t => ?_, fun w => ?_⟩
    · rw [← Fin.snoc_init_self w, relArg_snoc, Fin.init_snoc, Fin.snoc_last]
      exact sm_mem_suspSub _ (h1 _)
    · rw [← Fin.snoc_init_self w] at hw ⊢
      rw [relArg_snoc, Fin.init_snoc, Fin.snoc_last]
      rcases (snoc_mem_boundary_iff _ _).1 hw with hx | hu
      · rw [h2 _ hx t]; exact sm_base _ _
      · exact sm_eq_pt_of_end _ hu _
    · rw [← Fin.snoc_init_self w, relArg_snoc, h3]; exact sm_base _ _⟩

theorem sRel_apply_snoc {e : ℕ} (b : RelGenLoop (e + 1) X A a) (x : I^ Fin e) (u t : I) :
    (sRel b).1 (Fin.snoc (Fin.snoc x u) t) = sm (a : X) u (b.1 (Fin.snoc x t)) := by
  change sm _ (Fin.init (Fin.snoc (Fin.snoc x u) t : I^ Fin (e + 2)) (Fin.last e)) (b.1 (relArg _)) = _
  rw [relArg_snoc, Fin.init_snoc, Fin.snoc_last]

theorem snoc_snoc_init {α : Type*} {e : ℕ} (y : Fin (e + 2) → α) :
    Fin.snoc (Fin.snoc (Fin.init (Fin.init y)) (Fin.init y (Fin.last e))) (y (Fin.last (e + 1))) =
      y := by
  rw [Fin.snoc_init_self, Fin.snoc_init_self]

theorem sRel_homotopic {e : ℕ} {p q : RelGenLoop (e + 1) X A a} (h : RelGenLoop.Homotopic p q) :
    RelGenLoop.Homotopic (sRel p) (sRel q) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨{ toFun := fun sy => sm (a : X) (Fin.init sy.2 (Fin.last e)) (H (sy.1, relArg sy.2))
             continuous_toFun := continuous_sm_comp (a : X)
               ((continuous_apply _).comp continuous_snd)
               (H.continuous.comp (continuous_fst.prodMk (continuous_relArg.comp continuous_snd)))
             map_zero_left := fun y => by simp; rfl
             map_one_left := fun y => by simp; rfl }, fun s => ?_⟩⟩
  exact (sRel ⟨H.curry s, H.prop s⟩).2

/-- `S_rel` commutes literally with reversed concatenation in an old free coordinate. -/
theorem sRel_transAt {e : ℕ} (k : Fin e) (p q : RelGenLoop (e + 1) X A a) :
    sRel (RelGenLoop.transAt k p q) = RelGenLoop.transAt k.castSucc (sRel p) (sRel q) := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y => ?_
  rw [← snoc_snoc_init y]
  generalize Fin.init (Fin.init y) = x
  generalize Fin.init y (Fin.last e) = u
  generalize y (Fin.last (e + 1)) = t
  rw [sRel_apply_snoc, RelGenLoop.transAt_apply, RelGenLoop.transAt_apply]
  have h1 : (Fin.snoc (Fin.snoc x u) t : I^ Fin (e + 2)) k.castSucc.castSucc = x k := by
    simp only [Fin.snoc_castSucc]
  have h2 : (Fin.snoc x t : I^ Fin (e + 1)) k.castSucc = x k := by
    simp only [Fin.snoc_castSucc]
  rw [h1, h2]
  split_ifs
  · rw [← Fin.snoc_update, ← Fin.snoc_update, ← Fin.snoc_update, sRel_apply_snoc]
  · rw [← Fin.snoc_update, ← Fin.snoc_update, ← Fin.snoc_update, sRel_apply_snoc]

theorem sRel_const {e : ℕ} :
    sRel (RelGenLoop.const : RelGenLoop (e + 1) X A a) = RelGenLoop.const := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y => ?_
  exact sm_base _ _

/-- `S_rel` on relative homotopy classes. -/
def sRelMap (e : ℕ) :
    π_rel (e + 1) X A a → π_rel (e + 2) (Susp (a : X)) (suspSub A (a : X)) (suspPt a) :=
  Quotient.map sRel fun _ _ h => sRel_homotopic h

/-- **`S_rel` is a homomorphism** `π_rel (n+2) → π_rel (n+3)`. -/
def sRelHom (n : ℕ) :
    π_rel (n + 2) X A a →* π_rel (n + 3) (Susp (a : X)) (suspSub A (a : X)) (suspPt a) where
  toFun := sRelMap (n + 1)
  map_one' := by
    rw [RelHomotopyGroup.one_def, RelHomotopyGroup.one_def]
    exact congrArg (Quotient.mk _) sRel_const
  map_mul' x y := by
    induction x using Quotient.inductionOn with | h p => ?_
    induction y using Quotient.inductionOn with | h q => ?_
    have h1 := RelHomotopyGroup.mul_mk (0 : Fin (n + 1)) p q
    have h2 := RelHomotopyGroup.mul_mk (0 : Fin (n + 1)).castSucc (sRel p) (sRel q)
    exact (congrArg (sRelMap (n + 1)) h1).trans
      ((congrArg (Quotient.mk _) (sRel_transAt 0 q p)).trans h2.symm)

theorem sRelHom_mk (n : ℕ) (p : RelGenLoop (n + 2) X A a) :
    sRelHom n (⟦p⟧ : π_rel (n + 2) X A a) = ⟦sRel p⟧ := rfl

/-- The suspension of a based pair map, as a based map of suspended pairs. -/
def suspPairMap {Y : Type u} [TopologicalSpace Y] {B : Set Y} {b : B}
    (f : BasedPairMap A B a b) :
    BasedPairMap (suspSub A (a : X)) (suspSub B (b : Y)) (suspPt a) (suspPt b) where
  toContinuousMap := Susp.map f.toContinuousMap f.map_basepoint'
  mapsTo' := by
    rintro _ ⟨u, x, hx, rfl⟩
    exact ⟨u, f.toContinuousMap x, f.mapsTo' hx, rfl⟩
  map_basepoint' := Susp.map_pt _ _

/-- Naturality of `S_rel` in based maps of pairs. -/
theorem sRel_natural {Y : Type u} [TopologicalSpace Y] {B : Set Y} {b : B} {e : ℕ}
    (f : BasedPairMap A B a b) (p : RelGenLoop (e + 1) X A a) :
    RelGenLoop.map (suspPairMap f) (sRel p) = sRel (RelGenLoop.map f p) := rfl

theorem sRelHom_natural {Y : Type u} [TopologicalSpace Y] {B : Set Y} {b : B} (n : ℕ)
    (f : BasedPairMap A B a b) :
    (RelHomotopyGroup.mapHom (n + 1) (suspPairMap f)).comp (sRelHom (a := a) n) =
      (sRelHom n).comp (RelHomotopyGroup.mapHom n f) := by
  ext x
  induction x using Quotient.inductionOn with | h p => rfl

/-- **`∂ S_rel = S_abs ∂`** on representatives, with no sign: the top face of `S_rel b` is
`S_abs` of the top face of `b`, read in `Σ A ⊆ Σ X`. -/
theorem bdGen_sRel {e : ℕ} (b : RelGenLoop (e + 1) X A a) :
    RelHomotopyGroup.bdGen (sRel b) =
      GenLoop.map (suspIncl A a) (suspIncl_pt A a) (sAbs (RelHomotopyGroup.bdGen b)) := by
  refine GenLoop.ext _ _ fun z => Subtype.ext ?_
  rw [RelHomotopyGroup.bdGen_apply, inclToTop_eq_snoc, ← Fin.snoc_init_self z, sRel_apply_snoc]
  change _ = ((Susp.map ⟨Subtype.val, continuous_subtype_val⟩ rfl
    (sAbs (RelHomotopyGroup.bdGen b) (Fin.snoc (Fin.init z) (z (Fin.last e))))) : Susp (a : X))
  rw [sAbs_apply_snoc]
  change _ = sm (a : X) _ ((RelHomotopyGroup.bdGen b (Fin.init z) : A) : X)
  rw [RelHomotopyGroup.bdGen_apply, inclToTop_eq_snoc]
  rfl

theorem bdHom_comp_sRelHom (n : ℕ) :
    (RelHomotopyGroup.bdHom (n + 1) (Susp (a : X)) (suspSub A (a : X)) (suspPt a)).comp
        (sRelHom (a := a) n) =
      (HomotopyGroup.mapHom (suspIncl A a) (suspIncl_pt A a)).comp
        ((sAbsHom n).comp (RelHomotopyGroup.bdHom n X A a)) := by
  ext x
  induction x using Quotient.inductionOn with | h p =>
    exact congrArg (Quotient.mk _) (bdGen_sRel p)

end Relative

/-! ### The realized structure map and the stable transition -/

section Stable

open StableAdams.GammaSpaceHomotopyTheory.Spectrum CategoryTheory Simplicial

variable (E : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u})

theorem realStruct_inColl (n : ℕ) (p : I × |PtSSet.toSSet.obj (E.E n)|)
    (hp : InColl (E.rb n) p) : E.realStruct n (p.2, p.1) = E.rb (n + 1) := by
  rcases hp with (h | h) | h
  · rw [h]; exact E.realStruct_zero n _
  · rw [h]; exact E.realStruct_one n _
  · rw [h]; exact E.realStruct_base n _

/-- **The realized structure map** `σₙ : Σ|Eₙ| → |Eₙ₊₁|`, `[u, e] ↦ σ(e, u)`. -/
def realSigma (n : ℕ) : C(Susp (E.rb n), |PtSSet.toSSet.obj (E.E (n + 1))|) where
  toFun := Quot.lift (fun p : KSpace (I × |PtSSet.toSSet.obj (E.E n)|) =>
      E.realStruct n ((show I × _ from p).2, (show I × _ from p).1)) (by
    rintro p q ⟨hp, hq⟩
    rw [realStruct_inColl E n _ hp, realStruct_inColl E n _ hq])
  continuous_toFun := continuous_quot_lift _
    ((E.realStruct n).continuous.comp
      (continuous_swap.comp (continuous_ofKSpace (I × |PtSSet.toSSet.obj (E.E n)|))))

theorem realSigma_sm (n : ℕ) (u : I) (e : |PtSSet.toSSet.obj (E.E n)|) :
    realSigma E n (sm (E.rb n) u e) = E.realStruct n (e, u) := rfl

theorem realSigma_pt (n : ℕ) : realSigma E n (Susp.pt (E.rb n)) = E.rb (n + 1) :=
  E.realStruct_base n 0

/-- **`S_abs` is the stable transition before the structure map**: `σₙ ∘ S_abs` is exactly the
loop shift `suspLoop` defining the transitions of `π_q^{seq}`. -/
theorem realSigma_sAbs (n r : ℕ) (p : Ω^ (Fin r) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    StableAdams.GammaSpaceHomotopyTheory.basedLoopMap (realSigma E n) (realSigma_pt E n) (sAbs p) = E.suspLoop n r p := rfl

end Stable

/-! ### Iteration -/

section Iteration

/-- A pointed space (in universe `u`). -/
structure PtSp where
  /-- carrier -/
  X : Type u
  [top : TopologicalSpace X]
  /-- basepoint -/
  base : X

attribute [instance] PtSp.top

/-- One suspension. -/
def PtSp.susp (P : PtSp.{u}) : PtSp.{u} := ⟨Susp P.base, Susp.pt P.base⟩

/-- `Σ^k P`, each new suspension outermost. -/
def PtSp.iter (P : PtSp.{u}) : ℕ → PtSp.{u}
  | 0 => P
  | k + 1 => (P.iter k).susp

end Iteration

end StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
