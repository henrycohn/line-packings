module

public import LinePackings.Census.PackedDiskBridge.Encoding
public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.GapBoundaryWords
import Mathlib.Data.List.GetD

/-! # The pending disks in a packed face extension

A region stores its boundary twice, in five-bit labels and in 32-bit
one-hot fields. The packed gap operation copies an interval of the old
boundary, its last vertex and the reversed segment of new vertices.
-/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge

def fields (width : ℕ) (digit : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => digit x + 2^width * fields width digit xs

theorem fields_append (w : ℕ) (d : ℕ → ℕ) (xs ys : List ℕ) :
    fields w d (xs ++ ys) = fields w d xs + 2^(w * xs.length) * fields w d ys := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    simp only [List.cons_append, fields, ih, List.length_cons, Nat.mul_add, Nat.mul_one,
      Nat.pow_add, Nat.mul_add]
    rw [← Nat.add_assoc]
    congr 1
    ac_rfl

theorem fields_lt (w : ℕ) (d : ℕ → ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, d x < 2^w) :
    fields w d xs < 2^(w * xs.length) := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    have hs := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hx := h x List.mem_cons_self
    calc
      fields w d (x :: xs) < 2^w + 2^w * fields w d xs := Nat.add_lt_add_right hx _
      _ = 2^w * (fields w d xs + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2^w * 2^(w * xs.length) := Nat.mul_le_mul_left _ hs
      _ = 2^(w * (x :: xs).length) := by rw [List.length_cons, Nat.mul_succ, Nat.add_comm, Nat.pow_add]

private theorem fields_drop (w : ℕ) (d : ℕ → ℕ) {xs : List ℕ} (h : ∀ x ∈ xs, d x < 2^w)
    {k : ℕ} (hk : k ≤ xs.length) : fields w d xs >>> (w*k) = fields w d (xs.drop k) := by
  have hb := fields_lt w d (xs.take k) (fun x hx => h x (List.mem_of_mem_take hx))
  have he := fields_append w d (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take_of_le hk] at he
  rw [List.length_take_of_le hk] at hb
  rw [Nat.shiftRight_eq_div_pow, he, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem fields_take (w : ℕ) (d : ℕ → ℕ) {xs : List ℕ} (h : ∀ x ∈ xs, d x < 2^w)
    {k : ℕ} (hk : k ≤ xs.length) :
    fields w d xs &&& ((1 <<< (w*k)) - 1) = fields w d (xs.take k) := by
  have hb := fields_lt w d (xs.take k) (fun x hx => h x (List.mem_of_mem_take hx))
  have he := fields_append w d (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take_of_le hk] at he
  rw [List.length_take_of_le hk] at hb
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, he,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem fields_or_append (w : ℕ) (d : ℕ → ℕ) (xs ys : List ℕ)
    (h : ∀ x ∈ xs, d x < 2^w) :
    fields w d xs ||| (fields w d ys <<< (w*xs.length)) = fields w d (xs ++ ys) := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (fields_lt w d xs h), fields_append,
    Nat.shiftLeft_eq]
  ac_rfl

private theorem interval_extend (w : ℕ) (d : ℕ → ℕ) {xs : List ℕ} (h : ∀ x ∈ xs, d x < 2^w)
    {i j last : ℕ} (hij : i ≤ j) (hj : j ≤ xs.length) (hl : d last < 2^w) (fresh : List ℕ) :
    ((fields w d xs >>> (w*i)) &&& ((1 <<< (w*(j-i)))-1) ||| (d last <<< (w*(j-i)))) |||
      (fields w d fresh <<< (w*(j-i+1))) = fields w d (((xs.drop i).take (j-i) ++ [last]) ++ fresh) := by
  let part := (xs.drop i).take (j-i)
  have hn : j-i ≤ (xs.drop i).length := by rw [List.length_drop]; omega
  have hp : ∀ x ∈ part, d x < 2^w := fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hplen : part.length = j-i := List.length_take_of_le hn
  have he := fields_or_append w d part [last] hp
  simp only [fields, Nat.mul_zero, Nat.add_zero, hplen] at he
  rw [fields_drop w d h (Nat.le_trans hij hj), fields_take w d (fun x hx => h x (List.mem_of_mem_drop hx)) hn]
  change (fields w d part ||| _) ||| _ = _
  rw [he]
  have hlast : ∀ x ∈ part ++ [last], d x < 2^w := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hp x hx
    · exact List.mem_singleton.mp hx ▸ hl
  simpa only [List.length_append, List.length_singleton, hplen] using fields_or_append w d (part ++ [last]) fresh hlast

def hot (v : ℕ) := 1 <<< v
def markers := fields 32 hot

def region (vertices : List ℕ) : ℕ :=
  vertices.length + (32 * packWord vertices + (markers vertices <<< 125))

theorem label_fields (vs : List ℕ) : fields 5 id vs = packWord vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [fields, packWord, ih, id_eq]

/-- One cut produces exactly the region specified by its old boundary
interval, its last old vertex and its list of new vertices in reverse order.
Consecutive visits with no new vertex give the empty gap. -/
theorem gap_eq {boundary fresh : List ℕ} {lo j last : ℕ} (hlo : lo ≤ j) (hj : j ≤ boundary.length)
    (hb : ∀ v ∈ boundary, v < 32) (hl : last < 32) :
    PackedDisk.gap (packWord boundary) (markers boundary) lo j last
        (packWord fresh) (markers fresh) fresh.length =
      let vertices := (((boundary.drop lo).take (j-lo)) ++ [last]) ++ fresh
      if 3 ≤ vertices.length then region vertices else 0 := by
  let vs := (((boundary.drop lo).take (j-lo)) ++ [last]) ++ fresh
  have hlen : vs.length = j-lo+1+fresh.length := by
    have : j-lo ≤ (boundary.drop lo).length := by rw [List.length_drop]; omega
    simp only [vs, List.length_append, List.length_take_of_le this, List.length_singleton]
  have hbool (v : ℕ) (hv : v < 32) : hot v < 2^32 := by
    rw [hot, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) hv
  have labels := interval_extend 5 id hb hlo hj hl fresh
  simp only [label_fields, id_eq] at labels
  have marks := interval_extend 32 hot (fun v hv => hbool v (hb v hv)) hlo hj (hbool last hl) fresh
  change _ = if 3 ≤ vs.length then region vs else 0
  unfold PackedDisk.gap
  change Bool.rec (motive := fun _ => ℕ) 0 ((j-lo+1+fresh.length) + (32 * _ + (_ <<< 125)))
    (Nat.ble 3 (j-lo+1+fresh.length)) = _
  rw [← hlen]
  by_cases hs : 3 ≤ vs.length
  · rw [Nat.ble_eq_true_of_le hs, ite_eq_left hs]
    apply congrArg (vs.length + ·)
    exact congrArg₂ Nat.add (congrArg (32*·) labels) (congrArg (· <<< 125) marks)
  · rw [Bool.eq_false_iff.mpr (fun h => hs (Nat.le_of_ble_eq_true h)), ite_eq_right hs]

/-- The inclusive cyclic interval is the half-open interval in the disk
followed by its last vertex. At the closing position this vertex is the
first vertex of the boundary. -/
private theorem boundary_interval {α : Type*} (b : List α) (hn : 0 < b.length)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ b.length) :
    have hlast : j < (b ++ b.take 1).length := by
      rw [List.length_append, List.length_take_of_le hn]; omega
    ((b ++ b.take 1).drop i).take (j-i+1) =
      (b.drop i).take (j-i) ++ [(b ++ b.take 1)[j]] := by
  have he : (b ++ b.take 1).length = b.length+1 := by
    rw [List.length_append, List.length_take_of_le hn]
  have hfit : j-i < ((b ++ b.take 1).drop i).length := by rw [List.length_drop,he]; omega
  dsimp only
  rw [List.take_succ_eq_append_getElem hfit, List.getElem_drop]
  simp only [show i+(j-i)=j by omega]
  rw [List.drop_append_of_le_length (Nat.le_trans hij hj),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- The exact packed result of a gap between two boundary visits, including
the final gap that closes at the first vertex of the boundary. -/
theorem gap_eq_gapBoundaryWord (boundary path : List ℕ) (left right : ℕ × ℕ)
    (hn : 0 < boundary.length) (hlo : left.2 ≤ right.2) (hhi : right.2 ≤ boundary.length)
    (hb : ∀ v ∈ boundary, v < 32) :
    let last := (boundary ++ boundary.take 1).getD right.2 0
    let fresh := ((path.drop (left.1+1)).take (right.1-left.1-1)).reverse
    let gapWord := gapBoundaryWord boundary path left right
    PackedDisk.gap (packWord boundary) (markers boundary) left.2 right.2 last
      (packWord fresh) (markers fresh) fresh.length =
      if 3 ≤ gapWord.length then region gapWord else 0 := by
  let ext := boundary ++ boundary.take 1
  have hi : right.2 < ext.length := by
    rw [show ext.length = boundary.length+1 by
      simp only [ext, List.length_append, List.length_take_of_le hn]]
    omega
  have hm : ext[right.2] ∈ boundary := by
    have h : ext[right.2] ∈ ext := List.getElem_mem ..
    exact (List.mem_append.mp h).elim id List.mem_of_mem_take
  have hbound : ext.getD right.2 0 < 32 := by rw [List.getD_eq_getElem ext 0 hi]; exact hb _ hm
  have arc := boundary_interval boundary hn hlo hhi
  dsimp only
  rw [gap_eq hlo hhi hb hbound, gapBoundaryWord, arc, ← List.getD_eq_getElem ext 0 hi]

private theorem region_eq (f : List ℕ) :
    region f = f.length + 32*(packWord f + 2^120*markers f) := by
  have high (x : ℕ) : x <<< 125 = 32*(2^120*x) := calc
    x <<< 125 = x * 2^125 := Nat.shiftLeft_eq _ _
    _ = 2^125 * x := Nat.mul_comm _ _
    _ = (32*2^120)*x := congrArg (· * x) (show (2:ℕ)^125 = 32*2^120 by decide +kernel)
    _ = 32*(2^120*x) := Nat.mul_assoc ..
  exact (congrArg (fun x => f.length + (32*packWord f + x)) (high (markers f))).trans
    (congrArg (f.length + ·) (Nat.mul_add 32 (packWord f) (2^120*markers f)).symm)

/-- The low length, the label word and the marker word are exactly the
three fields that the packed search reads when it starts a region. -/
theorem region_fields (f : List ℕ) (hn : f.length ≤ 24) (hv : ∀ v ∈ f, v < 32) :
    region f &&& 31 = f.length ∧
    (region f >>> 5) &&& PackedDisk.M120 = packWord f ∧ region f >>> 125 = markers f := by
  have small : packWord f < 2^120 := by
    have h := fields_lt 5 id f hv
    rw [label_fields] at h
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hlen : f.length < 32 := by omega
  have hWord : region f >>> 5 = packWord f + 2^120 * markers f := by
    rw [Nat.shiftRight_eq_div_pow, region_eq]
    change (_ + 32 * _) / 32 = _
    rw [Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hlen, Nat.zero_add]
  refine ⟨?_,?_,?_⟩
  · rw [low_five, region_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlen]
  · rw [hWord, show PackedDisk.M120 = 2^120-1 by decide +kernel,
      Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  · rw [show 125 = 5+120 by decide, Nat.shiftRight_add, hWord, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt small, Nat.zero_add]

private theorem fields_range_succ (w : ℕ) (d : ℕ → ℕ) (n : ℕ) :
    fields w d (List.range (n+1)) = fields w d (List.range n) + 2^(w*n)*d n := by
  rw [List.range_succ, fields_append, List.length_range]
  simp only [fields,Nat.mul_zero,Nat.add_zero]

/-- The seed region contains the cyclic disk boundary in both encodings. -/
theorem rootWalk_region (n : ℕ) :
    n + 32 * PackedDisk.rootWalk n = region (List.range n) := by
  have h : PackedDisk.rootWalk n = fields 5 id (List.range n) + 2^120 * markers (List.range n) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      change PackedDisk.rootWalk k + ((k <<< (5*k)) + (1 <<< (120+33*k))) = _
      rw [ih, fields_range_succ, markers, fields_range_succ, Nat.mul_add,
        Nat.shiftLeft_eq, Nat.one_shiftLeft, hot, Nat.one_shiftLeft,
        show 120+33*k = 120+(32*k+k) by omega, Nat.pow_add, Nat.pow_add]
      change _ = (fields 5 id (List.range k) + 2^(5*k)*k) +
        (2^120*markers (List.range k) + 2^120*(2^(32*k)*2^k))
      ac_rfl
  rw [h, label_fields, region_eq, List.length_range]

end LinePackings.Census.PackedDiskBridge
