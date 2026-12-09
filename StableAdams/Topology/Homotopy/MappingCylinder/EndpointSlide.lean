module

public import StableAdams.Topology.Homotopy.MappingCylinder.Gluing
public import StableAdams.Topology.Homotopy.Path.BoundarySquare
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Sliding an endpoint homotopy off a double mapping cylinder
-/

open unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PathModels

variable {A X B : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace B]
  {a : C(A, X)} {i : C(A, B)}

theorem cyl_zero (z : A) : cyl a i (z, 0) = jX a i (a z) := Quot.sound (CylRel.bot z)

theorem cyl_one (z : A) : cyl a i (z, 1) = jB a i (i z) := Quot.sound (CylRel.top z)

/-- A homotopy from a map `C(Y × I, Z)` in the `(point, time)` order. -/
def homotopyOfProd {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f₀ f₁ : C(Y, Z)}
    (G : C(Y × I, Z)) (h0 : ∀ y, G (y, 0) = f₀ y) (h1 : ∀ y, G (y, 1) = f₁ y) :
    ContinuousMap.Homotopy f₀ f₁ where
  toFun p := G (p.2, p.1)
  continuous_toFun := G.continuous.comp continuous_swap
  map_zero_left := h0
  map_one_left := h1

theorem homotopy_trans_comp_eq {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f₀ f₁ f₂ : C(Y, Z)} (F : ContinuousMap.Homotopy f₀ f₁) (G : ContinuousMap.Homotopy f₁ f₂)
    (g : Z → W) {y : Y} {c : W} (hF : ∀ u, g (F (u, y)) = c) (hG : ∀ v, g (G (v, y)) = c)
    (t : I) : g ((F.trans G) (t, y)) = c := by
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _
  · exact hG _

variable {f : C(X, X)} (K : ContinuousMap.Homotopy f (ContinuousMap.id X))

/-- The first leg `jX K(a z, -)` of the slid cylinder path. -/
def slideLeg : PathFamily A (Cyl a i) (fun z => jX a i (f (a z))) fun z => jX a i (a z) where
  ev := ⟨fun p => jX a i (K (p.2, a p.1)), by fun_prop⟩
  source z := congrArg (jX a i) (K.apply_zero (a z))
  target z := congrArg (jX a i) (K.apply_one (a z))

/-- The canonical cylinder paths `c_z` as a path family. -/
def cylFamily : PathFamily A (Cyl a i) (fun z => jX a i (a z)) fun z => jB a i (i z) where
  ev := cyl a i
  source := cyl_zero
  target := cyl_one

/-- `S_K`: `f` on `X`, the identity on `B`, and cylinder path `j_X K(a z, -) * c_z`. -/
def slideMap : C(Cyl a i, Cyl a i) :=
  Cyl.desc ((jX a i).comp f) (jB a i) ((slideLeg (i := i) K).trans cylFamily).ev
    (fun z => ((slideLeg (i := i) K).trans cylFamily).source z)
    (fun z => ((slideLeg (i := i) K).trans cylFamily).target z)

/-- The cylinder data of the first homotopy, at parameter `u`. -/
def slideW : C((A × I) × I, Cyl a i) where
  toFun q := if (q.1.2 : ℝ) ≤ 1 / 2 then
      jX a i (K (projI (q.2 + 2 * (1 - q.2) * q.1.2), a q.1.1))
    else cyl a i (q.1.1, projI (2 * q.1.2 - 1))
  continuous_toFun := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
    intro q hq
    rw [hq, projI_eq (t := 1) (by simp only [Set.Icc.coe_one]; ring), projI_eq (t := 0) (by norm_num), K.apply_one,
      cyl_zero]
    rfl

/-- The first homotopy, from `S_K` to the map with cylinder path `c_z(max(0, 2s - 1))`. -/
def slideH₁ : C(Cyl a i × I, Cyl a i) :=
  Cyl.descHomotopy (T := I) ⟨fun p => jX a i (K (p.2, p.1)), by fun_prop⟩
    ((jB a i).comp ContinuousMap.fst) (slideW (i := i) K)
    (fun z t => by
      simp only [slideW, ContinuousMap.coe_mk, Set.Icc.coe_zero]
      rw [ite_eq_left (by norm_num), projI_eq (t := t) (by ring)])
    (fun z t => by
      simp only [slideW, ContinuousMap.coe_mk, Set.Icc.coe_one]
      rw [ite_eq_right (by norm_num), projI_eq (t := 1) (by norm_num), cyl_one]
      rfl)

/-- The second homotopy data `c_z((1 - v) max(0, 2s - 1) + v s)`. -/
def slideW₂ : C((A × I) × I, Cyl a i) where
  toFun q := cyl a i (q.1.1, projI ((1 - q.2) * max 0 (2 * (q.1.2 : ℝ) - 1) + q.2 * q.1.2))
  continuous_toFun := (cyl a i).continuous.comp (by fun_prop)

def slideH₂ : C(Cyl a i × I, Cyl a i) :=
  Cyl.descHomotopy (T := I) ((jX a i).comp ContinuousMap.fst)
    ((jB a i).comp ContinuousMap.fst) (slideW₂ (a := a) (i := i))
    (fun z t => by
      simp only [slideW₂, ContinuousMap.coe_mk, Set.Icc.coe_zero]
      rw [projI_eq (t := 0) (by norm_num), cyl_zero]
      rfl)
    (fun z t => by
      simp only [slideW₂, ContinuousMap.coe_mk, Set.Icc.coe_one]
      rw [projI_eq (t := 1) (by norm_num), cyl_one]
      rfl)

/-- The intermediate map: identity on `X` and `B`, cylinder path `c_z(max(0, 2s - 1))`. -/
def slideMid : C(Cyl a i, Cyl a i) :=
  ⟨fun m => slideH₂ (a := a) (i := i) (m, 0), by fun_prop⟩

theorem slideH₁_zero (m : Cyl a i) : slideH₁ K (m, 0) = slideMap K m := by
  induction m using Quot.ind with
  | mk e =>
    rcases e with x | ⟨z, s⟩ | b
    · exact congrArg (jX a i) (K.apply_zero x)
    · change slideW K ((z, s), 0) = ((slideLeg K).trans cylFamily).ev (z, s)
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · rw [PathFamily.trans_ev_of_le _ _ _ hs]
        simp only [slideW, ContinuousMap.coe_mk, ite_eq_left hs, Set.Icc.coe_zero, sub_zero, zero_add,
          mul_one]
        rfl
      · rw [PathFamily.trans_ev_of_ge _ _ _ (le_of_lt (not_le.1 hs))]
        simp only [slideW, ContinuousMap.coe_mk, ite_eq_right hs]
        rfl
    · rfl

theorem slideH₁_one (m : Cyl a i) : slideH₁ K (m, 1) = slideMid (a := a) (i := i) m := by
  induction m using Quot.ind with
  | mk e =>
    rcases e with x | ⟨z, s⟩ | b
    · exact congrArg (jX a i) (K.apply_one x)
    · change slideW K ((z, s), 1) = slideW₂ ((z, s), 0)
      simp only [slideW, slideW₂, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, sub_self,
        zero_mul, add_zero, sub_zero, one_mul, mul_zero]
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · rw [ite_eq_left hs, projI_eq (t := 1) (by norm_num), K.apply_one,
          max_eq_left (by linarith), projI_eq (t := 0) (by norm_num), cyl_zero]
        rfl
      · rw [ite_eq_right hs, max_eq_right (by linarith)]
    · rfl

theorem slideH₂_one (m : Cyl a i) : slideH₂ (a := a) (i := i) (m, 1) = m := by
  induction m using Quot.ind with
  | mk e =>
    rcases e with x | ⟨z, s⟩ | b
    · rfl
    · change cyl a i (z, projI ((1 - ((1 : I) : ℝ)) * max 0 (2 * (s : ℝ) - 1) + ((1 : I) : ℝ) * s)) =
        cyl a i (z, s)
      rw [projI_eq (t := s) (by simp)]
    · rfl

/-- `double-cylinder-homotopy-slide`: the homotopy `S_K ≃ 1`. -/
def slideHomotopy : ContinuousMap.Homotopy (slideMap (i := i) K) (ContinuousMap.id (Cyl a i)) :=
  (homotopyOfProd (slideH₁ K) (slideH₁_zero K) (slideH₁_one K)).trans
    (homotopyOfProd slideH₂ (fun _ => rfl) slideH₂_one)

theorem slideHomotopy_jB (b : B) (t : I) : slideHomotopy (i := i) K (t, jB a i b) = jB a i b :=
  homotopy_trans_comp_eq _ _ id (fun _ => rfl) (fun _ => rfl) t

theorem slideHomotopy_jX_of_const {x : X} (hx : ∀ t, K (t, x) = x) (t : I) :
    slideHomotopy (i := i) K (t, jX a i x) = jX a i x := by
  exact homotopy_trans_comp_eq (homotopyOfProd (slideH₁ K) (slideH₁_zero K) (slideH₁_one K))
    (homotopyOfProd slideH₂ (fun _ => rfl) slideH₂_one) id (y := jX a i x) (c := jX a i x)
    (fun u => congrArg (jX a i) (hx u)) (fun _ => rfl) t

theorem slideHomotopy_cyl_red (z₀ : A) (hz₀ : ∀ t, K (t, a z₀) = a z₀) (s t : I) :
    Cyl.toRed a i z₀ (slideHomotopy K (t, cyl a i (z₀, s))) = RedCyl.base a i z₀ := by
  refine homotopy_trans_comp_eq _ _ (Cyl.toRed a i z₀) (fun u => ?_) (fun v => ?_) t
  · change Cyl.toRed a i z₀ (slideW K ((z₀, s), u)) = _
    simp only [slideW, ContinuousMap.coe_mk]
    split_ifs
    · rw [hz₀]; rfl
    · exact RedCyl.track_eq a i z₀ _
  · exact RedCyl.track_eq a i z₀ _

section Reduced

variable {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]

/-- Descend a homotopy of the unreduced cylinder that sends the collapsed locus to the
basepoint after reduction. -/
def RedCyl.descend (z₀ : A) (F : C(Cyl a i × T, Cyl a i))
    (hX : ∀ t, Cyl.toRed a i z₀ (F (jX a i (a z₀), t)) = RedCyl.base a i z₀)
    (hA : ∀ s t, Cyl.toRed a i z₀ (F (cyl a i (z₀, s), t)) = RedCyl.base a i z₀)
    (hB : ∀ t, Cyl.toRed a i z₀ (F (jB a i (i z₀), t)) = RedCyl.base a i z₀) :
    C(RedCyl a i z₀ × T, RedCyl a i z₀) :=
  RedCyl.descHomotopy z₀
    ((Cyl.toRed a i z₀).comp (F.comp ((jX a i).prodMap (ContinuousMap.id T))))
    ((Cyl.toRed a i z₀).comp (F.comp ((jB a i).prodMap (ContinuousMap.id T))))
    ((Cyl.toRed a i z₀).comp (F.comp ((cyl a i).prodMap (ContinuousMap.id T))))
    (fun z t => by
      change Cyl.toRed a i z₀ (F (cyl a i (z, 0), t)) = Cyl.toRed a i z₀ (F (jX a i (a z), t))
      rw [cyl_zero])
    (fun z t => by
      change Cyl.toRed a i z₀ (F (cyl a i (z, 1), t)) = Cyl.toRed a i z₀ (F (jB a i (i z), t))
      rw [cyl_one])
    (fun t => (hB t).trans (hX t).symm) (fun s t => (hA s t).trans (hX t).symm)

theorem RedCyl.descend_toRed (z₀ : A) (F : C(Cyl a i × T, Cyl a i)) (hX hA hB) (m : Cyl a i)
    (t : T) : RedCyl.descend z₀ F hX hA hB (Cyl.toRed a i z₀ m, t) =
      Cyl.toRed a i z₀ (F (m, t)) := by
  induction m using Quot.ind with
  | mk e => rcases e with x | p | b <;> rfl

end Reduced

section ReducedSlide

variable (z₀ : A) (hz₀ : ∀ t, K (t, a z₀) = a z₀)

/-- The slide homotopy in `(point, time)` order. -/
def slideProd : C(Cyl a i × I, Cyl a i) :=
  ⟨fun p => slideHomotopy (i := i) K (p.2, p.1),
    (slideHomotopy (i := i) K).continuous.comp continuous_swap⟩

/-- The reduced slide homotopy, as a map `RedCyl × I → RedCyl`. -/
def redSlideProd : C(RedCyl a i z₀ × I, RedCyl a i z₀) :=
  RedCyl.descend z₀ (slideProd (i := i) K)
    (fun t => by
      change Cyl.toRed a i z₀ (slideHomotopy K (t, jX a i (a z₀))) = _
      rw [slideHomotopy_jX_of_const K hz₀]; rfl)
    (fun s t => by exact slideHomotopy_cyl_red K z₀ hz₀ s t)
    (fun t => by
      change Cyl.toRed a i z₀ (slideHomotopy K (t, jB a i (i z₀))) = _
      rw [slideHomotopy_jB]; exact RedCyl.far_eq a i z₀)

/-- The reduced slide map `S_K` on `RedCyl`. -/
def redSlideMap : C(RedCyl a i z₀, RedCyl a i z₀) :=
  ⟨fun y => redSlideProd K z₀ hz₀ (y, 0), by fun_prop⟩

theorem redSlideMap_toRed (m : Cyl a i) :
    redSlideMap K z₀ hz₀ (Cyl.toRed a i z₀ m) = Cyl.toRed a i z₀ (slideMap K m) := by
  change redSlideProd K z₀ hz₀ (Cyl.toRed a i z₀ m, 0) = _
  refine (RedCyl.descend_toRed _ _ _ _ _ _ _).trans ?_
  exact congrArg _ ((slideHomotopy K).apply_zero m)

/-- The reduced slide homotopy `S_K ≃ 1`, based at the reduced basepoint. -/
def redSlideHomotopy :
    ContinuousMap.HomotopyRel (redSlideMap K z₀ hz₀) (ContinuousMap.id (RedCyl a i z₀))
      {RedCyl.base a i z₀} where
  toFun p := redSlideProd K z₀ hz₀ (p.2, p.1)
  continuous_toFun := (redSlideProd K z₀ hz₀).continuous.comp continuous_swap
  map_zero_left _ := rfl
  map_one_left y := by
    induction y using Quot.ind with
    | mk e =>
      change redSlideProd K z₀ hz₀ (Cyl.toRed a i z₀ (Quot.mk _ e), 1) = _
      refine (RedCyl.descend_toRed _ _ _ _ _ _ _).trans ?_
      exact congrArg _ ((slideHomotopy K).apply_one _)
  prop' t y hy := by
    rw [Set.mem_singleton_iff.mp hy]
    change redSlideProd K z₀ hz₀ (Cyl.toRed a i z₀ (jX a i (a z₀)), t) =
      redSlideProd K z₀ hz₀ (Cyl.toRed a i z₀ (jX a i (a z₀)), 0)
    refine (RedCyl.descend_toRed _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (RedCyl.descend_toRed _ _ _ _ _ _ _).symm)
    change Cyl.toRed a i z₀ (slideHomotopy K (t, jX a i (a z₀))) =
      Cyl.toRed a i z₀ (slideHomotopy K (0, jX a i (a z₀)))
    rw [slideHomotopy_jX_of_const K hz₀, slideHomotopy_jX_of_const K hz₀]

end ReducedSlide

end StableAdams.ArithmeticFractureSquare.PathModels
