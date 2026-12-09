module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.UnderlyingKanComplex
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
public import StableAdams.Algebra.Homology.ModuleCat.HomologyClass
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Homotopy sets of a simplicial module as Moore homology

For a simplicial `R`-module `G` with underlying Kan complex `U G`:

* `piZeroEquiv G : π₀ (U G) ≃ H₀(N G)`, sending the component of a vertex `a` to the class of `a`;
* `homotopyEquiv G n : π (n + 1) (U G) 0 ≃ H_{n+1}(N G)`, sending a pointed simplex at zero (a
  simplex all of whose faces vanish) to its homology class;
* both are natural in maps of simplicial modules.

Here `N G` is Mathlib's normalized Moore complex `AlgebraicTopology.normalizedMooreComplex`, and
`π` is the `RelStruct₀` homotopy quotient `StableAdams.GammaSpaceHomotopyTheory.KanCx.π`.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

universe u v

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

open SSet SSet.PtSimplex StableAdams.GammaSpaceHomotopyTheory KanCx ModuleHomology

variable {R : Type u} [Ring R]

/-! ### Cycles of the normalized Moore complex as simplices -/

section Cycles

variable (G : SimplicialObject (ModuleCat.{v} R))

lemma moore_d_zero (x : (moore G).X 0) :
    ((moore G).d 0 ((ComplexShape.down ℕ).next 0)).hom x = 0 := by
  rw [d_next_eq_zero_iff (moore G) 0 ChainComplex.next_nat_zero,
    (moore G).shape 0 0 (by simp)]
  rfl

/-- The normalized chain with a prescribed image in `G_{n+1}`. -/
noncomputable def mc {n : ℕ} (y : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 1), (G.δ i.succ).hom y = 0) :
    (moore G).X (n + 1) :=
  (exists_incl G n y hy).choose

@[simp] lemma mooreIncl_mc {n : ℕ} (y : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 1), (G.δ i.succ).hom y = 0) :
    mooreIncl G (n + 1) (mc G y hy) = y :=
  (exists_incl G n y hy).choose_spec

lemma mc_eq_iff {n : ℕ} (y : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 1), (G.δ i.succ).hom y = 0)
    (z : (moore G).X (n + 1)) : mc G y hy = z ↔ y = mooreIncl G (n + 1) z := by
  constructor
  · rintro rfl; simp
  · intro h; exact mooreIncl_injective G _ (by simp [h])

/-- The normalized chain with a prescribed image in `G_0`. -/
noncomputable def mc₀ (a : G _⦋0⦌) : (moore G).X 0 := (mooreIncl_zero_surjective G a).choose

@[simp] lemma mooreIncl_mc₀ (a : G _⦋0⦌) : mooreIncl G 0 (mc₀ G a) = a :=
  (mooreIncl_zero_surjective G a).choose_spec

lemma mc₀_eq_iff (a : G _⦋0⦌) (z : (moore G).X 0) : mc₀ G a = z ↔ a = mooreIncl G 0 z := by
  constructor
  · rintro rfl; simp
  · intro h; exact mooreIncl_injective G _ (by simp [h])

lemma mc_d_eq_zero {n : ℕ} (y : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0) :
    ((moore G).d (n + 1) ((ComplexShape.down ℕ).next (n + 1))).hom
      (mc G y fun i => hy i.succ) = 0 := by
  rw [d_next_eq_zero_iff (moore G) (n + 1) (ChainComplex.next_nat_succ n)]
  apply mooreIncl_injective G n
  rw [mooreIncl_d, mooreIncl_mc, hy 0, map_zero]

/-- The homology class of a simplex all of whose faces vanish. -/
noncomputable def clsOf {n : ℕ} (y : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0) :
    (moore G).homology (n + 1) :=
  cls (moore G) (n + 1) (mc G y fun i => hy i.succ) (mc_d_eq_zero G y hy)

/-- The homology class of a vertex. -/
noncomputable def clsOf₀ (a : G _⦋0⦌) : (moore G).homology 0 :=
  cls (moore G) 0 (mc₀ G a) (moore_d_zero G _)

variable {G}

lemma clsOf_congr {n : ℕ} {y y' : G _⦋n + 1⦌} (h : y = y')
    (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0) (hy' : ∀ i : Fin (n + 2), (G.δ i).hom y' = 0) :
    clsOf G y hy = clsOf G y' hy' := by
  subst h; rfl

lemma clsOf_eq_iff {n : ℕ} (y y' : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0)
    (hy' : ∀ i : Fin (n + 2), (G.δ i).hom y' = 0) :
    clsOf G y hy = clsOf G y' hy' ↔
      ∃ v : G _⦋n + 2⦌, (∀ i : Fin (n + 2), (G.δ i.succ).hom v = 0) ∧
        (G.δ 0).hom v = y - y' := by
  unfold clsOf
  rw [cls_eq_cls_iff (moore G) (n + 1) (ChainComplex.prev ℕ (n + 1))]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨mooreIncl G (n + 2) b, fun i => mooreIncl_face G (n + 1) b i, ?_⟩
    rw [← mooreIncl_d, hb, map_sub, mooreIncl_mc, mooreIncl_mc]
  · rintro ⟨v, hv, h0⟩
    refine ⟨mc G v hv, mooreIncl_injective G (n + 1) ?_⟩
    rw [mooreIncl_d, mooreIncl_mc, map_sub, mooreIncl_mc, mooreIncl_mc, h0]

lemma clsOf_surjective {n : ℕ} (h : (moore G).homology (n + 1)) :
    ∃ (y : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0), clsOf G y hy = h := by
  obtain ⟨x, hx, rfl⟩ := cls_surjective (moore G) (n + 1) h
  have hx' := (d_next_eq_zero_iff (moore G) (n + 1) (ChainComplex.next_nat_succ n) x).1 hx
  have hy : ∀ i : Fin (n + 2), (G.δ i).hom (mooreIncl G (n + 1) x) = 0 := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rw [← mooreIncl_d, hx', map_zero]
    · exact mooreIncl_face G n x i
  refine ⟨mooreIncl G (n + 1) x, hy, ?_⟩
  unfold clsOf
  exact cls_congr (moore G) (n + 1) ((mc_eq_iff G _ _ x).2 rfl) _ _

lemma clsOf₀_eq_iff (a b : G _⦋0⦌) :
    clsOf₀ G a = clsOf₀ G b ↔
      ∃ v : G _⦋1⦌, (G.δ 1).hom v = 0 ∧ (G.δ 0).hom v = a - b := by
  unfold clsOf₀
  rw [cls_eq_cls_iff (moore G) 0 (ChainComplex.prev ℕ 0)]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨mooreIncl G 1 c, mooreIncl_face G 0 c 0, ?_⟩
    rw [← mooreIncl_d, hc, map_sub, mooreIncl_mc₀, mooreIncl_mc₀]
  · rintro ⟨v, hv, h0⟩
    have hv' : ∀ i : Fin 1, (G.δ i.succ).hom v = 0 := fun i => by
      rw [Fin.fin_one_eq_zero i]; exact hv
    refine ⟨mc G v hv', mooreIncl_injective G 0 ?_⟩
    rw [mooreIncl_d, mooreIncl_mc, map_sub, mooreIncl_mc₀, mooreIncl_mc₀, h0]

lemma clsOf₀_surjective (h : (moore G).homology 0) : ∃ a : G _⦋0⦌, clsOf₀ G a = h := by
  obtain ⟨x, hx, rfl⟩ := cls_surjective (moore G) 0 h
  exact ⟨mooreIncl G 0 x, cls_congr (moore G) 0 ((mc₀_eq_iff G _ x).2 rfl) _ _⟩

/-- Naturality of the class of a cycle. -/
lemma homologyMap_clsOf {H : SimplicialObject (ModuleCat.{v} R)} (f : G ⟶ H) {n : ℕ}
    (y : G _⦋n + 1⦌) (hy : ∀ i : Fin (n + 2), (G.δ i).hom y = 0)
    (hfy : ∀ i : Fin (n + 2), (H.δ i).hom ((f.app _).hom y) = 0) :
    (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{v} R)).map f)
      (n + 1)).hom (clsOf G y hy) = clsOf H ((f.app _).hom y) hfy := by
  unfold clsOf
  rw [cls_naturality]
  refine cls_congr (moore H) (n + 1) ?_ _ _
  symm
  rw [mc_eq_iff, mooreIncl_naturality, mooreIncl_mc]

lemma homologyMap_clsOf₀ {H : SimplicialObject (ModuleCat.{v} R)} (f : G ⟶ H) (a : G _⦋0⦌) :
    (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{v} R)).map f) 0).hom
      (clsOf₀ G a) = clsOf₀ H ((f.app _).hom a) := by
  unfold clsOf₀
  rw [cls_naturality]
  refine cls_congr (moore H) 0 ?_ _ _
  symm
  rw [mc₀_eq_iff, mooreIncl_naturality, mooreIncl_mc₀]

end Cycles

/-! ### Components -/

section Components

variable (G : SimplicialObject (ModuleCat.{v} R))

lemma clsOf₀_edge {a b : (U G) _⦋0⦌} (e : (U G).Edge a b) : clsOf₀ G a = clsOf₀ G b := by
  rw [clsOf₀_eq_iff]
  let w : G _⦋1⦌ := e.edge
  have hs : (G.δ 1).hom w = a := e.src_eq
  have ht : (G.δ 0).hom w = b := e.tgt_eq
  refine ⟨(G.σ 0).hom a - w, ?_, ?_⟩
  · rw [map_sub, hs]
    exact sub_eq_zero.2 (δ_σ_succ (G := G) (0 : Fin 1) a)
  · rw [map_sub, ht]
    exact congrArg (· - b) (δ_σ_self (G := G) (0 : Fin 1) a)

/-- The map `π₀ (U G) → H₀(N G)`. -/
noncomputable def piZeroToHomology : π₀ (U G) → (moore G).homology 0 :=
  π₀.lift (clsOf₀ G) fun _ _ e => clsOf₀_edge G e

lemma piZeroToHomology_bijective : Function.Bijective (piZeroToHomology G) := by
  constructor
  · intro s t hst
    induction s using π₀.rec with | mk a => ?_
    induction t using π₀.rec with | mk b => ?_
    obtain ⟨v, hv, h0⟩ := (clsOf₀_eq_iff a b).1 hst
    symm
    refine π₀.sound (Edge.mk (v + (G.σ 0).hom b) ?_ ?_)
    · change (G.δ 1).hom (v + (G.σ 0).hom b) = b
      rw [map_add, hv, zero_add]
      exact δ_σ_succ (G := G) (0 : Fin 1) b
    · change (G.δ 0).hom (v + (G.σ 0).hom b) = a
      rw [map_add, h0]
      have := δ_σ_self (G := G) (0 : Fin 1) b
      simp only [Fin.castSucc_zero] at this
      rw [this, sub_add_cancel]
  · intro h
    obtain ⟨a, rfl⟩ := clsOf₀_surjective h
    exact ⟨π₀.mk a, rfl⟩

/-- **Components are `H₀` of the normalized Moore complex.** -/
noncomputable def piZeroEquiv : π₀ (U G) ≃ (moore G).homology 0 :=
  Equiv.ofBijective _ (piZeroToHomology_bijective G)

@[simp] lemma piZeroEquiv_mk (a : (U G) _⦋0⦌) : piZeroEquiv G (π₀.mk a) = clsOf₀ G a := rfl

/-- Naturality of `piZeroEquiv`. -/
lemma piZeroEquiv_naturality {H : SimplicialObject (ModuleCat.{v} R)} (f : G ⟶ H)
    (s : π₀ (U G)) :
    piZeroEquiv H (mapπ₀ (Functor.whiskerRight f (forget (ModuleCat.{v} R))) s) =
      (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{v} R)).map f) 0).hom
        (piZeroEquiv G s) := by
  induction s using π₀.rec with | mk a => ?_
  rw [mapπ₀_mk, piZeroEquiv_mk, piZeroEquiv_mk, homologyMap_clsOf₀]
  rfl

end Components

/-! ### Positive homotopy sets at zero -/

section Homotopy

variable (G : SimplicialObject (ModuleCat.{v} R)) (n : ℕ)

/-- The class of a pointed simplex at zero. -/
noncomputable def ptToHomology (p : (U G).PtSimplex (n + 1) (zeroV G)) :
    (moore G).homology (n + 1) :=
  clsOf G (cyc p) (cyc_face p)

lemma ptToHomology_eq_iff (p q : (U G).PtSimplex (n + 1) (zeroV G)) :
    ptToHomology G n p = ptToHomology G n q ↔ Nonempty (KanCx.RelStruct₀ p q) := by
  rw [ptToHomology, ptToHomology, clsOf_eq_iff, nonempty_relStruct₀_iff_boundary]

/-- The map `π_{n+1}(U G, 0) → H_{n+1}(N G)`. -/
noncomputable def homotopyToHomology : π (U G) (n + 1) (zeroV G) → (moore G).homology (n + 1) :=
  Quotient.lift (s := relSetoid (U G) (n + 1) (zeroV G)) (ptToHomology G n)
    fun p q h => (ptToHomology_eq_iff G n p q).2 h

lemma homotopyToHomology_bijective : Function.Bijective (homotopyToHomology G n) := by
  constructor
  · intro s t hst
    obtain ⟨p, rfl⟩ := π.mk_surjective s
    obtain ⟨q, rfl⟩ := π.mk_surjective t
    exact π.mk_eq_mk_iff.2 ((ptToHomology_eq_iff G n p q).1 hst)
  · intro h
    obtain ⟨y, hy, rfl⟩ := clsOf_surjective h
    refine ⟨π.mk (ofCyc y hy), ?_⟩
    exact clsOf_congr (cyc_ofCyc y hy) (cyc_face _) hy

/-- **Positive homotopy sets at zero are the homology of the normalized Moore complex.** -/
noncomputable def homotopyEquiv : π (U G) (n + 1) (zeroV G) ≃ (moore G).homology (n + 1) :=
  Equiv.ofBijective _ (homotopyToHomology_bijective G n)

lemma homotopyEquiv_mk (p : (U G).PtSimplex (n + 1) (zeroV G)) :
    homotopyEquiv G n (π.mk p) = clsOf G (cyc p) (cyc_face p) := rfl

variable {G}

lemma zeroV_map {H : SimplicialObject (ModuleCat.{v} R)} (f : G ⟶ H) :
    (Functor.whiskerRight f (forget (ModuleCat.{v} R))).app _ (zeroV G) = zeroV H :=
  map_zero (f.app _).hom

/-- Naturality of `homotopyEquiv`. -/
lemma homotopyEquiv_naturality {H : SimplicialObject (ModuleCat.{v} R)} (f : G ⟶ H)
    (s : π (U G) (n + 1) (zeroV G)) :
    homotopyEquiv H n (mapπ (Functor.whiskerRight f (forget (ModuleCat.{v} R))) (zeroV_map f) s) =
      (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{v} R)).map f)
        (n + 1)).hom (homotopyEquiv G n s) := by
  obtain ⟨p, rfl⟩ := π.mk_surjective s
  rw [mapπ_mk, homotopyEquiv_mk, homotopyEquiv_mk, homologyMap_clsOf]
  rfl

end Homotopy

end StableAdams.ArithmeticFractureSquare.SimplicialModel
