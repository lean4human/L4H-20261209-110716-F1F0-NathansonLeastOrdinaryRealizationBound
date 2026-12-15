import Target
import Mathlib

open Matrix Finset
open scoped Pointwise

-- A change of row is legal when the new row detects the free direction.
theorem NS.replace {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (hu : IsUnit A) (i : ι) (v u : ι → ℚ)
    (hv : ∀ j, j ≠ i → A j ⬝ᵥ v = 0) (hi : A i ⬝ᵥ v ≠ 0)
    (he : u ⬝ᵥ v ≠ 0) : IsUnit (A.updateRow i u) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  let z := x - y
  have hz : (A.updateRow i u) *ᵥ z = 0 := by rw [show z = x-y from rfl, mulVec_sub, h, sub_self]
  let c := (A i ⬝ᵥ z) / (A i ⬝ᵥ v)
  have hcv : z = c • v := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    funext j
    change A j ⬝ᵥ z = A j ⬝ᵥ (c • v)
    rw [dotProduct_smul, smul_eq_mul]
    by_cases hj : j = i
    · subst j
      exact (div_mul_cancel₀ _ hi).symm
    · rw [hv j hj, mul_zero]
      have e := congrFun hz j
      change A.updateRow i u j ⬝ᵥ z = 0 at e
      rw [show A.updateRow i u j = A j by ext k; simp [Matrix.updateRow_apply, hj]] at e
      exact e
  have e := congrFun hz i
  change A.updateRow i u i ⬝ᵥ z = 0 at e
  have ex : u ⬝ᵥ z = 0 := by
    rw [show A.updateRow i u i = u by ext k; simp [Matrix.updateRow_apply]] at e
    exact e
  rw [hcv, dotProduct_smul, smul_eq_mul] at ex
  have hc := (mul_eq_zero.mp ex).resolve_right he
  rw [hc, zero_smul] at hcv
  exact sub_eq_zero.mp hcv

-- Follow a ray until one of the finitely many inequalities becomes tight.
theorem NS.hit {ι ρ : Type} [Fintype ι] [Fintype ρ]
    (R : ρ → ι → ℚ) (b : ρ → ℚ) (x v : ι → ℚ)
    (hx : ∀ r, b r ≤ R r ⬝ᵥ x) (hv : ∃ r, R r ⬝ᵥ v < 0) :
    ∃ (r : ρ) (y : ι → ℚ), R r ⬝ᵥ v ≠ 0 ∧ (∀ j, b j ≤ R j ⬝ᵥ y) ∧
      R r ⬝ᵥ y = b r ∧ (∀ j, R j ⬝ᵥ v = 0 → R j ⬝ᵥ y = R j ⬝ᵥ x) := by
  classical
  let S := univ.filter fun r => R r ⬝ᵥ v < 0
  let f := fun r => (R r ⬝ᵥ x - b r) / (-(R r ⬝ᵥ v))
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := hv
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨r,hr,hm⟩ := S.exists_min_image f hs
  have hd := (mem_filter.mp hr).2
  have hf : 0 ≤ f r := div_nonneg (sub_nonneg.mpr (hx r)) (by linarith)
  refine ⟨r,x + f r • v,hd.ne,?_,?_,?_⟩
  · intro j
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases e : R j ⬝ᵥ v < 0
    · have ht := (le_div_iff₀ (neg_pos.mpr e)).mp (hm j (mem_filter.mpr ⟨mem_univ _, e⟩))
      linarith
    · exact (hx j).trans (le_add_of_nonneg_right (mul_nonneg hf (le_of_not_gt e)))
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have ht : f r * (-(R r ⬝ᵥ v)) = R r ⬝ᵥ x - b r :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr hd.ne)
    linarith
  · intro j hj
    rw [dotProduct_add, dotProduct_smul, hj, smul_zero, add_zero]

noncomputable def NS.rows {ι ρ : Type} (R : ρ → ι → ℚ) (m : ι → ρ) :
    Matrix ι ι ℚ := Matrix.of fun i => R (m i)

theorem NS.vertex {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (R : ρ → ι → ℚ) (b : ρ → ℚ)
    (start : ∃ x, ∀ r, b r ≤ R r ⬝ᵥ x)
    (base : ∃ m, IsUnit (NS.rows R m)) (S : Finset ι) :
    ∃ (x : ι → ℚ) (m : ι → ρ), (∀ r, b r ≤ R r ⬝ᵥ x) ∧
      IsUnit (NS.rows R m) ∧ ∀ i ∈ S, R (m i) ⬝ᵥ x = b (m i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := start
    obtain ⟨m,hm⟩ := base
    exact ⟨x,m,hx,hm,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x,m,hx,hm,hs⟩ := ih
    obtain ⟨v,hv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hm) (Pi.single i 1)
    have e (j : ι) : R (m j) ⬝ᵥ v = if j = i then 1 else 0 := by
      change (NS.rows R m *ᵥ v) j = _
      rw [hv, Pi.single_apply]
    have hdir : ∃ w : ι → ℚ, (∀ j, j ≠ i → R (m j) ⬝ᵥ w = 0) ∧
        R (m i) ⬝ᵥ w ≠ 0 ∧ ∃ r, R r ⬝ᵥ w < 0 := by
      by_cases hw : ∃ r, R r ⬝ᵥ v < 0
      · exact ⟨v, fun j hj => by simp [e,hj], by simp [e], hw⟩
      · exact ⟨-v, fun j hj => by simp [dotProduct_neg, e, hj],
          by simp [dotProduct_neg, e], m i, by simp [dotProduct_neg, e]⟩
    obtain ⟨w,hz,hn,hw⟩ := hdir
    obtain ⟨r,y,hr,hy,ht,hk⟩ := NS.hit R b x w hx hw
    refine ⟨y,Function.update m i r,hy,?_,?_⟩
    · have hh : NS.rows R (Function.update m i r) = (NS.rows R m).updateRow i (R r) := by
        ext j k
        by_cases h : j = i <;> simp [NS.rows, Matrix.updateRow_apply, h]
      rw [hh]
      exact NS.replace _ hm i w (R r) hz hn hr
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j; simpa using ht
      · have hji : j ≠ i := by rintro rfl; exact hi h
        rw [Function.update_of_ne hji, hk _ (hz j hji), hs j h]

-- Bound the permutation expansion by the sum over all row selections.
theorem NS.bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (h : ℕ)
    (ha : ∀ i, ∑ j, |A i j| ≤ 4 * (h : ℤ)) :
    |A.det| ≤ (4 * (h : ℤ)) ^ Fintype.card ι := by
  classical
  let f : (ι → ι) → ℤ := fun x => ∏ i, |A i (x i)|
  let inc : Equiv.Perm ι ↪ (ι → ι) := ⟨fun σ => σ, fun _ _ e => Equiv.ext (congrFun e)⟩
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ = ∑ x ∈ univ.map inc, f x := by
      rw [sum_map]
      apply sum_congr rfl
      intro σ _
      have us : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
      simp only [Int.cast_id, abs_mul, us, one_mul, Finset.abs_prod, transpose_apply]
      rfl
    _ ≤ ∑ x, f x := sum_le_univ_sum_of_nonneg fun x =>
      prod_nonneg fun _ _ => abs_nonneg _
    _ = ∏ i, ∑ j, |A i j| := (Fintype.prod_sum (fun i j => |A i j|)).symm
    _ ≤ ∏ _i : ι, 4 * (h : ℤ) := prod_le_prod₀
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun i _ => ha i)
    _ = _ := by simp

noncomputable def NS.cast {ι : Type} (u : ι → ℤ) : ι → ℚ := fun i => u i

theorem NS.cast_dot {ι : Type} [Fintype ι] (u v : ι → ℤ) :
    NS.cast u ⬝ᵥ NS.cast v = ((u ⬝ᵥ v : ℤ) : ℚ) := by
  simp [dotProduct, NS.cast]

theorem NS.scale {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (x : ι → ℚ) (h : ℕ)
    (ha : ∀ i, ∑ j, |A i j| ≤ 2 * (h : ℤ)) (hb : ∀ i, |b i| ≤ (h : ℤ))
    (hu : IsUnit (A.map (Int.castRingHom ℚ)))
    (hx : A.map (Int.castRingHom ℚ) *ᵥ x = NS.cast b) :
    ∃ (z : ι → ℤ) (c : ℚ), 0 < c ∧ NS.cast z = c • x ∧
      ∀ i, |z i| ≤ (4 * (h : ℤ)) ^ Fintype.card ι := by
  let B := A.map (Int.castRingHom ℚ)
  have hn : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have u (i : ι) : ((A.cramer b i : ℤ) : ℚ) = B.det * x i := by
    have e : NS.cast (A.cramer b) = B.cramer (NS.cast b) := by
      funext j
      rw [NS.cast, Matrix.cramer_apply, Matrix.cramer_apply]
      change (Int.castRingHom ℚ) (A.updateCol j b).det = _
      rw [RingHom.map_det]
      congr 1
      ext k l
      by_cases e : l = j <;> simp [B, NS.cast, e]
    have hv := congrFun e i
    change ((A.cramer b i : ℤ) : ℚ) = _ at hv
    rw [← hx, Matrix.cramer_eq_adjugate_mulVec B, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply] at hv
    exact hv
  have bd (i : ι) : |A.cramer b i| ≤
      (4 * (h : ℤ)) ^ Fintype.card ι := by
    rw [Matrix.cramer_apply]
    apply NS.bound
    intro j
    calc
      _ ≤ ∑ k, (|A j k| + if k = i then |b j| else 0) := by
        apply sum_le_sum
        intro k _
        by_cases he : k = i
        · subst k
          simp
        · simp [he]
      _ ≤ 4 * (h : ℤ) := by
        rw [sum_add_distrib]
        simp only [sum_ite_eq',mem_univ,ite_true]
        linarith [ha j,hb j]
  rcases lt_or_gt_of_ne hn with hn|hn
  · refine ⟨-(A.cramer b),-B.det,neg_pos.mpr hn,?_,by simpa using bd⟩
    funext i
    simp [NS.cast, u]
  · exact ⟨A.cramer b,B.det,hn,funext u,bd⟩

-- Every short integral comparison is preserved by a small positive vector.
theorem NS.compress {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℕ) (hh : 0 < h)
    (a : ι → ℤ) (ha : ∀ i, 0 < a i) :
    ∃ z : ι → ℤ, (∀ i, 0 < z i ∧ z i ≤ (4 * (h : ℤ))^Fintype.card ι) ∧
      ∀ u : ι → ℤ, (∑ i, |u i| ≤ 2 * (h : ℤ)) → (u ⬝ᵥ a = 0 ↔ u ⬝ᵥ z = 0) := by
  classical
  let U := (Fintype.piFinset (fun _ : ι => Finset.Icc (-(2 * (h : ℤ))) (2 * (h : ℤ)))).filter
    fun u => (∑ i, |u i|) ≤ 2 * (h : ℤ) ∧ 0 ≤ u ⬝ᵥ a
  have mem (u : ι → ℤ) : u ∈ U ↔ (∑ i, |u i| ≤ 2 * (h : ℤ)) ∧ 0 ≤ u ⬝ᵥ a := by
    unfold U
    rw [mem_filter]
    refine ⟨And.right, fun e => ⟨Fintype.mem_piFinset.mpr ?_, e⟩⟩
    intro i
    have l := (single_le_sum (f := fun j => |u j|)
      (fun j _ => abs_nonneg _) (mem_univ i)).trans e.1
    exact mem_Icc.mpr (abs_le.mp l)
  let R := fun r : ↥U => NS.cast r.val
  let b := fun r : ↥U => if 0 < r.val ⬝ᵥ a then (1 : ℤ) else 0
  have feasibleStart : ∀ r : ↥U, (b r : ℚ) ≤ R r ⬝ᵥ NS.cast a := by
    intro r
    unfold R
    rw [NS.cast_dot]
    have hr := ((mem _).mp r.property).2
    have e : b r ≤ r.val ⬝ᵥ a := by unfold b; split <;> omega
    exact_mod_cast e
  have unit (i : ι) : (Pi.single i (1 : ℤ)) ∈ U := by
    apply (mem _).mpr
    constructor
    · simp [Pi.single_apply,apply_ite]; omega
    · simpa using (ha i).le
  let e := fun i => (⟨Pi.single i (1 : ℤ), unit i⟩ : ↥U)
  have base : NS.rows R e = 1 := by
    ext i j
    by_cases he : i = j <;> simp [NS.rows, R, NS.cast, e,
      Matrix.one_apply, he, Ne.symm]
  obtain ⟨x,m,hx,hm,ht⟩ := NS.vertex R (NS.cast b) ⟨NS.cast a, feasibleStart⟩
    ⟨e,by rw [base]; exact isUnit_one⟩ univ
  let A := Matrix.of fun i => (m i).val
  have hA : ∀ i, ∑ j, |A i j| ≤ 2 * (h : ℤ) := fun i => ((mem _).mp (m i).property).1
  have hb : ∀ i, |b (m i)| ≤ (h : ℤ) := by
    intro i
    unfold b
    split <;> simp; omega
  have hc : A.map (Int.castRingHom ℚ) = NS.rows R m := rfl
  obtain ⟨z,c,hc',hz,bd⟩ := NS.scale A (fun i => b (m i)) x h hA hb
    (hc.symm ▸ hm) (by rw [hc]; exact funext fun i => ht i (mem_univ _))
  have pos (u : ι → ℤ) (hu : ∑ i, |u i| ≤ 2 * (h : ℤ)) (hp : 0 ≤ u ⬝ᵥ a) :
      0 ≤ u ⬝ᵥ z ∧ (0 < u ⬝ᵥ a → 0 < u ⬝ᵥ z) := by
    let r : ↥U := ⟨u,(mem _).mpr ⟨hu,hp⟩⟩
    have g := hx r
    change (b r : ℚ) ≤ NS.cast u ⬝ᵥ x at g
    simp only [b, r, apply_ite, Int.cast_one, Int.cast_zero] at g
    have f : ((u ⬝ᵥ z : ℤ) : ℚ) = c * (NS.cast u ⬝ᵥ x) := by
      rw [← NS.cast_dot, hz, dotProduct_smul, smul_eq_mul]
    by_cases hp' : 0 < u ⬝ᵥ a
    · simp [hp'] at g
      have v : 0 < ((u ⬝ᵥ z : ℤ) : ℚ) := by rw [f]; exact mul_pos hc' (by linarith)
      have w : 0 < u ⬝ᵥ z := by exact_mod_cast v
      exact ⟨w.le,fun _ => w⟩
    · simp [hp'] at g
      have v : 0 ≤ ((u ⬝ᵥ z : ℤ) : ℚ) := by rw [f]; exact mul_nonneg hc'.le g
      exact ⟨by exact_mod_cast v, fun h => (hp' h).elim⟩
  refine ⟨z,?_,?_⟩
  · intro i
    have l := (mem _).mp (unit i)
    have w := (pos _ l.1 l.2).2 (by simpa using ha i)
    exact ⟨by simpa using w,(le_abs_self _).trans (bd i)⟩
  · intro u hu
    have hn : ∑ i, |(-u) i| ≤ 2 * (h : ℤ) := by simpa using hu
    constructor
    · intro e0
      have v := (pos _ hu e0.ge).1
      have w := (pos _ hn (by rw [neg_dotProduct,e0,neg_zero])).1
      rw [neg_dotProduct] at w
      omega
    · intro e0
      rcases lt_trichotomy (u ⬝ᵥ a) 0 with lt|eq|gt
      · have l : 0 < (-u) ⬝ᵥ a := by rw [neg_dotProduct]; exact neg_pos.mpr lt
        have v := (pos _ hn l.le).2 l
        rw [neg_dotProduct,e0] at v
        omega
      · exact eq
      · exact ((pos _ hu gt.le).2 gt).ne' e0 |>.elim

theorem NS.image_card {α : Type} (T : Finset α) (f g : α → ℤ)
    (h : ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ g x = g y) :
    (T.image f).card = (T.image g).card := by
  classical
  let D := T.image (fun x => (f x,g x))
  have l : Set.InjOn Prod.fst (D : Set (ℤ × ℤ)) := by
    intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact Prod.ext he ((h a ha b hb).mp he)
  have r : Set.InjOn Prod.snd (D : Set (ℤ × ℤ)) := by
    intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact Prod.ext ((h a ha b hb).mpr he) he
  simpa [D, Finset.image_image, Function.comp_def] using
    (Finset.card_image_of_injOn l).trans (Finset.card_image_of_injOn r).symm

-- A fixed set of labels parametrizes both families of sums.
noncomputable def NS.sums {α : Type} (T : Finset α) (f : α → ℤ) (h : ℕ) :=
  (Fintype.piFinset (fun _ : Fin h => T)).image (fun t => ∑ i, f (t i))

theorem NS.ordinary {α : Type} (T : Finset α) (f : α → ℤ) (h : ℕ) :
    h • (T.image f) = NS.sums T f h := by
  classical
  induction h with
  | zero =>
    ext z
    simp [NS.sums]
  | succ h ih =>
    rw [succ_nsmul, ih]
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨Fin.cons a t, Fintype.mem_piFinset.mpr ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using Fintype.mem_piFinset.mp ht j
      · simp [Fin.sum_univ_succ, add_comm]
    · intro hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      have hm := Fintype.mem_piFinset.mp ht
      refine Finset.mem_add.mpr ⟨_,mem_image.mpr ⟨fun i : Fin h => t i.succ,
        Fintype.mem_piFinset.mpr (fun i => hm i.succ),rfl⟩,_,mem_image_of_mem f (hm 0),?_⟩
      rw [Fin.sum_univ_succ, add_comm]

theorem NS.agree {ι α β : Type} [Fintype ι] (h : ℕ) (a z : ι → ℤ)
    (keep : ∀ u : ι → ℤ, (∑ i, |u i| ≤ 2 * (h : ℤ)) → (u ⬝ᵥ a = 0 ↔ u ⬝ᵥ z = 0))
    (b : ℤ) (S : Finset α) (T : Finset β) (hs : S.card = T.card) (ht : T.card ≤ h)
    (D : α → ι → ℤ) (E : β → ι → ℤ)
    (hd : ∀ i, ∑ j, |D i j| ≤ 1) (he : ∀ i, ∑ j, |E i j| ≤ 1) :
    (∑ i ∈ S, (b + D i ⬝ᵥ a)) = (∑ i ∈ T, (b + E i ⬝ᵥ a)) ↔
      (∑ i ∈ S, D i ⬝ᵥ z) = (∑ i ∈ T, E i ⬝ᵥ z) := by
  let u := (∑ i ∈ S, D i) - ∑ i ∈ T, E i
  have mass {γ : Type} (V : Finset γ) (M : γ → ι → ℤ)
      (hm : ∀ i, ∑ j, |M i j| ≤ 1) :
      ∑ j, |(∑ i ∈ V, M i) j| ≤ (V.card : ℤ) := by
    simp only [Finset.sum_apply]
    calc
      _ ≤ ∑ j, ∑ i ∈ V, |M i j| := sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ V, ∑ j, |M i j| := sum_comm
      _ ≤ ∑ _i ∈ V, (1 : ℤ) := sum_le_sum fun i _ => hm i
      _ = _ := by simp
  have bd : ∑ j, |u j| ≤ 2 * (h : ℤ) := by
    calc
      _ ≤ ∑ j, (|(∑ i ∈ S, D i) j| + |(∑ i ∈ T, E i) j|) :=
        sum_le_sum fun _ _ => abs_sub _ _
      _ ≤ _ := by rw [sum_add_distrib]; have := mass S D hd; have := mass T E he; omega
  simpa only [u, sub_dotProduct, sum_dotProduct, sub_eq_zero, sum_add_distrib,
    sum_const, hs, add_right_inj] using keep u bd

theorem NS.preserve {ι α : Type} [Fintype ι] [Fintype α] (h : ℕ)
    (a z : ι → ℤ) (b : ℤ) (D : α → ι → ℤ)
    (hd : ∀ i, ∑ j, |D i j| ≤ 1)
    (keep : ∀ u : ι → ℤ, (∑ i, |u i| ≤ 2 * (h : ℤ)) → (u ⬝ᵥ a = 0 ↔ u ⬝ᵥ z = 0))
    (f g : α ↪ ℤ) (hf : ∀ i, f i = b + D i ⬝ᵥ a) (hg : ∀ i, g i = D i ⬝ᵥ z) :
    (h • univ.image f).card = (h • univ.image g).card := by
  classical
  · rw [NS.ordinary, NS.ordinary]
    apply NS.image_card
    intro x _ y _
    simp only [hf, hg]
    exact NS.agree h a z keep b (univ : Finset (Fin h)) univ rfl (by simp)
      (fun i => D (x i)) (fun i => D (y i)) (fun i => hd _) (fun i => hd _)
theorem NS.model (A : Finset ℤ) (h : ℕ) (hh : 0 < h) (ne : A.Nonempty) :
    ∃ B : Finset ℤ, B.card = A.card ∧ B ⊆ Icc (0 : ℤ) (((4*h)^(A.card-1) : ℕ) : ℤ) ∧
      (h • A).card = (h • B).card := by
  classical
  let b := A.min' ne
  have hb : b ∈ A := min'_mem A ne
  let I := A.erase b
  let a : ↥I → ℤ := fun i => i.val - b
  have ha (i : ↥I) : 0 < a i := by
    obtain ⟨hne,hi⟩ := mem_erase.mp i.property
    exact sub_pos.mpr (lt_of_le_of_ne (min'_le A i.val hi) hne.symm)
  obtain ⟨z,hz,keep⟩ := NS.compress h hh a ha
  let D : ↥A → ↥I → ℤ := fun i j => if i.val = j.val then 1 else 0
  have hd (i : ↥A) : ∑ j, |D i j| ≤ 1 := by
    by_cases hi : i.val = b
    · have z0 (j : ↥I) : D i j = 0 := by
        simp [D,hi,Ne.symm (mem_erase.mp j.property).1]
      simp [z0]
    · let k : ↥I := ⟨i.val,mem_erase.mpr ⟨hi,i.property⟩⟩
      have e : D i = Pi.single k 1 := by
        funext j
        simp [D,Pi.single_apply,k,Subtype.ext_iff,eq_comm]
      simp [e,Pi.single_apply,apply_ite]
  have dot (i : ↥A) (u : ↥I → ℤ) (hi : i.val ≠ b) :
      D i ⬝ᵥ u = u ⟨i.val,mem_erase.mpr ⟨hi,i.property⟩⟩ := by
    let k : ↥I := ⟨i.val,mem_erase.mpr ⟨hi,i.property⟩⟩
    have e : D i = Pi.single k 1 := by
      funext j
      simp [D,Pi.single_apply,k,Subtype.ext_iff,eq_comm]
    rw [e, single_dotProduct, one_mul]
  have zero (i : ↥A) (u : ↥I → ℤ) (hi : i.val = b) : D i ⬝ᵥ u = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [D,hi,Ne.symm (mem_erase.mp j.property).1]
  let f : ↥A ↪ ℤ := ⟨Subtype.val,Subtype.val_injective⟩
  have hf (i : ↥A) : f i = b + D i ⬝ᵥ a := by
    change i.val = _
    by_cases hi : i.val = b
    · rw [zero i a hi,add_zero,hi]
    · rw [dot i a hi]
      simp [a]
  have inj : Function.Injective (fun i => D i ⬝ᵥ z) := by
    intro i j e
    apply f.injective
    rw [hf, hf, add_right_inj]
    have r := NS.agree h a z keep b ({i} : Finset ↥A) ({j} : Finset ↥A)
      (by simp) (by rw [Finset.card_singleton]; omega) D D hd hd
    simpa using r.mpr (by simpa using e)
  let g : ↥A ↪ ℤ := ⟨fun i => D i ⬝ᵥ z,inj⟩
  have ef : univ.image f = A := by
    ext x
    simp [f]
  refine ⟨univ.image g,by rw [card_image_of_injective _ g.injective]; simp,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    change D i ⬝ᵥ z ∈ _
    rw [mem_Icc]
    by_cases hi : i.val = b
    · rw [zero i z hi]
      simp
    · rw [dot i z hi]
      have c : Fintype.card ↥I = A.card - 1 := by simp [I, card_erase_of_mem hb]
      have w := hz ⟨i.val,mem_erase.mpr ⟨hi,i.property⟩⟩
      rw [c] at w
      exact ⟨w.1.le,by simpa using w.2⟩
  · have eq := NS.preserve h a z b D hd keep f g hf (fun _ => rfl)
    rwa [ef] at eq


theorem NS.mono {h k j n : ℕ} (le : j ≤ n)
    (hj : nathansonOrdinaryRealizationBound h k j) :
    nathansonOrdinaryRealizationBound h k n := by
  intro A hA
  obtain ⟨B,c,s,e⟩ := hj A hA
  exact ⟨B,c,s.trans (Icc_subset_Icc_right (by exact_mod_cast le)),e⟩

theorem NS.mem {h k n y : ℕ} :
    y ∈ nathansonOrdinarySizeProfile h k n ↔
      ∃ A : Finset ℤ, A.card = k ∧ A ⊆ Icc 0 (n : ℤ) ∧ (h • A).card = y := by
  simp only [nathansonOrdinarySizeProfile,mem_image,mem_powersetCard]
  constructor
  · rintro ⟨A,⟨s,c⟩,e⟩
    exact ⟨A,c,s,e⟩
  · rintro ⟨A,c,s,e⟩
    exact ⟨A,⟨s,c⟩,e⟩

theorem NS.least (h k U : ℕ) (full : nathansonOrdinaryRealizationBound h k U) :
    let n := ((range U).filter fun j => nathansonOrdinarySizeProfile h k j ≠
      nathansonOrdinarySizeProfile h k U).card
    nathansonOrdinaryRealizationBound h k n ∧
      ∀ j, nathansonOrdinaryRealizationBound h k j → n ≤ j := by
  classical
  have ex : ∃ n, nathansonOrdinaryRealizationBound h k n := ⟨U,full⟩
  let r := Nat.find ex
  have hr : nathansonOrdinaryRealizationBound h k r := Nat.find_spec ex
  have least : ∀ j, nathansonOrdinaryRealizationBound h k j → r ≤ j :=
    fun _ hj => Nat.find_min' ex hj
  have subset (j n : ℕ) (hn : nathansonOrdinaryRealizationBound h k n) :
      nathansonOrdinarySizeProfile h k j ⊆ nathansonOrdinarySizeProfile h k n := by
    intro y hy
    obtain ⟨A,c,_,rfl⟩ := NS.mem.mp hy
    exact NS.mem.mpr (hn A c)
  have eq : ((range U).filter fun j => nathansonOrdinarySizeProfile h k j ≠
      nathansonOrdinarySizeProfile h k U) = range r := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    constructor
    · intro hj
      exact lt_of_not_ge fun le => hj.2 (Subset.antisymm
        (subset j U full) (subset U j (NS.mono le hr)))
    · intro lt
      refine ⟨lt_of_lt_of_le lt (least U full),fun e => lt.not_ge (least j ?_)⟩
      intro A c
      apply NS.mem.mp
      rw [e]
      exact NS.mem.mpr (full A c)
  dsimp only
  rw [eq,card_range]
  exact ⟨hr,least⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro h k hh hk
  unfold nathansonLeastOrdinaryBoundFormula
  split
  · next special =>
      let S := Icc (0 : ℤ) ((k - 1 : ℕ) : ℤ)
      have cs : S.card = k := by unfold S; rw [Int.card_Icc]; omega
      constructor
      · intro A ca
        refine ⟨S,cs,Subset.rfl,?_⟩
        rcases special with e|e
        · simp [e,cs,ca]
        · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (ca.trans e)
          obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (cs.trans e)
          simp [ha,hb,Finset.nsmul_singleton]
      · intro n hn
        obtain ⟨B,c,s,_⟩ := hn S cs
        have le := card_le_card s
        rw [Int.card_Icc] at le
        omega
  · apply NS.least
    intro A ca
    obtain ⟨B,c,s,e⟩ := NS.model A h hh (card_pos.mp (by omega))
    refine ⟨B,c.trans ca,s.trans (Icc_subset_Icc_right ?_),e.symm⟩
    rw [ca]
    have hp : 0 < (4 * h) ^ (k - 1) := by positivity
    exact_mod_cast (show (4*h)^(k-1) ≤ 4 * (4*h)^(k-1) - 1 by omega)
