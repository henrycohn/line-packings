module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.Bounds

/-! # Gram checks for row 11156 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram0_right.bind (run row11156Orientation.signs 3 0x849643618631))).map Grid.toRows)
private def box11156_11_gram56_run0 : Option (Grid 12) := box11156_11_gram56_run0Rows.map Grid.ofRows
private theorem box11156_11_gram56_run0_eq : (box11156_11_gram0_right.bind (run row11156Orientation.signs 3 0x849643618631)) = box11156_11_gram56_run0 := by decide +kernel

private theorem box11156_11_gram56_run : box11156_11_gram0_right.bind (run row11156Orientation.signs 3 0x849643618631) = box11156_11_gram56_run0 :=
  box11156_11_gram56_run0_eq

private def box11156_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram56_run0 0 0 3 4 (59682077452123) false).map Grid.toRows)
private def box11156_11_gram56_left : Option (Grid 12) := box11156_11_gram56_leftRows.map Grid.ofRows
private theorem box11156_11_gram56_left_eq : splitChild? row11156Orientation.signs box11156_11_gram56_run0 0 0 3 4 (59682077452123) false = box11156_11_gram56_left := by decide +kernel

private def box11156_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram56_run0 0 0 3 4 (59682077452123) true).map Grid.toRows)
private def box11156_11_gram56_right : Option (Grid 12) := box11156_11_gram56_rightRows.map Grid.ofRows
private theorem box11156_11_gram56_right_eq : splitChild? row11156Orientation.signs box11156_11_gram56_run0 0 0 3 4 (59682077452123) true = box11156_11_gram56_right := by decide +kernel

private def box11156_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram56_left.bind (run row11156Orientation.signs 10 0x3210213032102130321021303210213063943264))).map Grid.toRows)
private def box11156_11_gram57_run0 : Option (Grid 12) := box11156_11_gram57_run0Rows.map Grid.ofRows
private theorem box11156_11_gram57_run0_eq : (box11156_11_gram56_left.bind (run row11156Orientation.signs 10 0x3210213032102130321021303210213063943264)) = box11156_11_gram57_run0 := by decide +kernel

private theorem box11156_11_gram57_run : box11156_11_gram56_left.bind (run row11156Orientation.signs 10 0x3210213032102130321021303210213063943264) = box11156_11_gram57_run0 :=
  box11156_11_gram57_run0_eq

private def box11156_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram57_run0 0 0 3 6 (137216957526996) false).map Grid.toRows)
private def box11156_11_gram57_left : Option (Grid 12) := box11156_11_gram57_leftRows.map Grid.ofRows
private theorem box11156_11_gram57_left_eq : splitChild? row11156Orientation.signs box11156_11_gram57_run0 0 0 3 6 (137216957526996) false = box11156_11_gram57_left := by decide +kernel

private def box11156_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram57_run0 0 0 3 6 (137216957526996) true).map Grid.toRows)
private def box11156_11_gram57_right : Option (Grid 12) := box11156_11_gram57_rightRows.map Grid.ofRows
private theorem box11156_11_gram57_right_eq : splitChild? row11156Orientation.signs box11156_11_gram57_run0 0 0 3 6 (137216957526996) true = box11156_11_gram57_right := by decide +kernel

private theorem box11156_11_gram58_run : box11156_11_gram57_left.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram57_left :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram57_left

private def box11156_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram57_left 0 0 3 4 (42589023928610) false).map Grid.toRows)
private def box11156_11_gram58_left : Option (Grid 12) := box11156_11_gram58_leftRows.map Grid.ofRows
private theorem box11156_11_gram58_left_eq : splitChild? row11156Orientation.signs box11156_11_gram57_left 0 0 3 4 (42589023928610) false = box11156_11_gram58_left := by decide +kernel

private def box11156_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram57_left 0 0 3 4 (42589023928610) true).map Grid.toRows)
private def box11156_11_gram58_right : Option (Grid 12) := box11156_11_gram58_rightRows.map Grid.ofRows
private theorem box11156_11_gram58_right_eq : splitChild? row11156Orientation.signs box11156_11_gram57_left 0 0 3 4 (42589023928610) true = box11156_11_gram58_right := by decide +kernel

private def box11156_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram58_left.bind (run row11156Orientation.signs 11 0x32107432213032107263213032102130936432648431))).map Grid.toRows)
private def box11156_11_gram59_run0 : Option (Grid 12) := box11156_11_gram59_run0Rows.map Grid.ofRows
private theorem box11156_11_gram59_run0_eq : (box11156_11_gram58_left.bind (run row11156Orientation.signs 11 0x32107432213032107263213032102130936432648431)) = box11156_11_gram59_run0 := by decide +kernel

private theorem box11156_11_gram59_run : box11156_11_gram58_left.bind (run row11156Orientation.signs 11 0x32107432213032107263213032102130936432648431) = box11156_11_gram59_run0 :=
  box11156_11_gram59_run0_eq

private def box11156_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram59_run0 0 0 3 6 (125115689939341) false).map Grid.toRows)
private def box11156_11_gram59_left : Option (Grid 12) := box11156_11_gram59_leftRows.map Grid.ofRows
private theorem box11156_11_gram59_left_eq : splitChild? row11156Orientation.signs box11156_11_gram59_run0 0 0 3 6 (125115689939341) false = box11156_11_gram59_left := by decide +kernel

private def box11156_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram59_run0 0 0 3 6 (125115689939341) true).map Grid.toRows)
private def box11156_11_gram59_right : Option (Grid 12) := box11156_11_gram59_rightRows.map Grid.ofRows
private theorem box11156_11_gram59_right_eq : splitChild? row11156Orientation.signs box11156_11_gram59_run0 0 0 3 6 (125115689939341) true = box11156_11_gram59_right := by decide +kernel

private theorem box11156_11_gram60_run : box11156_11_gram59_left.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram59_left :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram59_left

private def box11156_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram59_left 0 0 3 4 (34042497166854) false).map Grid.toRows)
private def box11156_11_gram60_left : Option (Grid 12) := box11156_11_gram60_leftRows.map Grid.ofRows
private theorem box11156_11_gram60_left_eq : splitChild? row11156Orientation.signs box11156_11_gram59_left 0 0 3 4 (34042497166854) false = box11156_11_gram60_left := by decide +kernel

private def box11156_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram59_left 0 0 3 4 (34042497166854) true).map Grid.toRows)
private def box11156_11_gram60_right : Option (Grid 12) := box11156_11_gram60_rightRows.map Grid.ofRows
private theorem box11156_11_gram60_right_eq : splitChild? row11156Orientation.signs box11156_11_gram59_left 0 0 3 4 (34042497166854) true = box11156_11_gram60_right := by decide +kernel

private def box11156_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram60_left.bind (run row11156Orientation.signs 3 0x326465434031))).map Grid.toRows)
private def box11156_11_gram61_run0 : Option (Grid 12) := box11156_11_gram61_run0Rows.map Grid.ofRows
private theorem box11156_11_gram61_run0_eq : (box11156_11_gram60_left.bind (run row11156Orientation.signs 3 0x326465434031)) = box11156_11_gram61_run0 := by decide +kernel

private theorem box11156_11_gram61_run : box11156_11_gram60_left.bind (run row11156Orientation.signs 3 0x326465434031) = box11156_11_gram61_run0 :=
  box11156_11_gram61_run0_eq

private def box11156_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram61_run0 0 0 3 6 (119065056145513) false).map Grid.toRows)
private def box11156_11_gram61_left : Option (Grid 12) := box11156_11_gram61_leftRows.map Grid.ofRows
private theorem box11156_11_gram61_left_eq : splitChild? row11156Orientation.signs box11156_11_gram61_run0 0 0 3 6 (119065056145513) false = box11156_11_gram61_left := by decide +kernel

private def box11156_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram61_run0 0 0 3 6 (119065056145513) true).map Grid.toRows)
private def box11156_11_gram61_right : Option (Grid 12) := box11156_11_gram61_rightRows.map Grid.ofRows
private theorem box11156_11_gram61_right_eq : splitChild? row11156Orientation.signs box11156_11_gram61_run0 0 0 3 6 (119065056145513) true = box11156_11_gram61_right := by decide +kernel

private def box11156_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram61_left.bind (run row11156Orientation.signs 25 0x74b2b47242b7b476b685b873876372638643b342879032108493904390622170b4a597649364746354637263706392436043))).map Grid.toRows)
private def box11156_11_gram62_run0 : Option (Grid 12) := box11156_11_gram62_run0Rows.map Grid.ofRows
private theorem box11156_11_gram62_run0_eq : (box11156_11_gram61_left.bind (run row11156Orientation.signs 25 0x74b2b47242b7b476b685b873876372638643b342879032108493904390622170b4a597649364746354637263706392436043)) = box11156_11_gram62_run0 := by decide +kernel

private theorem box11156_11_gram62_run : box11156_11_gram61_left.bind (run row11156Orientation.signs 25 0x74b2b47242b7b476b685b873876372638643b342879032108493904390622170b4a597649364746354637263706392436043) = box11156_11_gram62_run0 :=
  box11156_11_gram62_run0_eq

def box11156_11_gram62 : Tree 12 := .close 25 0x74b2b47242b7b476b685b873876372638643b342879032108493904390622170b4a597649364746354637263706392436043
private theorem box11156_11_gram62_checked : box11156_11_gram62.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram62_run (by decide +kernel)

private def box11156_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram61_right.bind (run row11156Orientation.signs 26 0x32b732b6b376b685b873b673876372638643b342879032108493904390622170b4a5976493647463546372637063654392436043))).map Grid.toRows)
private def box11156_11_gram63_run0 : Option (Grid 12) := box11156_11_gram63_run0Rows.map Grid.ofRows
private theorem box11156_11_gram63_run0_eq : (box11156_11_gram61_right.bind (run row11156Orientation.signs 26 0x32b732b6b376b685b873b673876372638643b342879032108493904390622170b4a5976493647463546372637063654392436043)) = box11156_11_gram63_run0 := by decide +kernel

private theorem box11156_11_gram63_run : box11156_11_gram61_right.bind (run row11156Orientation.signs 26 0x32b732b6b376b685b873b673876372638643b342879032108493904390622170b4a5976493647463546372637063654392436043) = box11156_11_gram63_run0 :=
  box11156_11_gram63_run0_eq

def box11156_11_gram63 : Tree 12 := .close 26 0x32b732b6b376b685b873b673876372638643b342879032108493904390622170b4a5976493647463546372637063654392436043
private theorem box11156_11_gram63_checked : box11156_11_gram63.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram63_run (by decide +kernel)

def box11156_11_gram61 : Tree 12 := .split 3 0x326465434031 3 6 (119065056145513) box11156_11_gram62 box11156_11_gram63
private theorem box11156_11_gram61_checked : box11156_11_gram61.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram61_run box11156_11_gram61_left_eq box11156_11_gram61_right_eq box11156_11_gram62_checked box11156_11_gram63_checked

private def box11156_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram60_right.bind (run row11156Orientation.signs 8 0xb2737263b3423240b4a5326454634031))).map Grid.toRows)
private def box11156_11_gram64_run0 : Option (Grid 12) := box11156_11_gram64_run0Rows.map Grid.ofRows
private theorem box11156_11_gram64_run0_eq : (box11156_11_gram60_right.bind (run row11156Orientation.signs 8 0xb2737263b3423240b4a5326454634031)) = box11156_11_gram64_run0 := by decide +kernel

private theorem box11156_11_gram64_run : box11156_11_gram60_right.bind (run row11156Orientation.signs 8 0xb2737263b3423240b4a5326454634031) = box11156_11_gram64_run0 :=
  box11156_11_gram64_run0_eq

def box11156_11_gram64 : Tree 12 := .close 8 0xb2737263b3423240b4a5326454634031
private theorem box11156_11_gram64_checked : box11156_11_gram64.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram64_run (by decide +kernel)

def box11156_11_gram60 : Tree 12 := .split 0 0x0 3 4 (34042497166854) box11156_11_gram61 box11156_11_gram64
private theorem box11156_11_gram60_checked : box11156_11_gram60.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram60_run box11156_11_gram60_left_eq box11156_11_gram60_right_eq box11156_11_gram61_checked box11156_11_gram64_checked

private def box11156_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram59_right.bind (run row11156Orientation.signs 32 0xa673a763a643a642a342a271a341a7212130321032b7a1b7a197a7b575a4a25472634263b172b342b142713275212130321032b75186a7b586947263b3425142713275212130321084965186869472634263b143b3422130321084968694619491439162514221308496b4a58694936432648463746354634263816365439243))).map Grid.toRows)
private def box11156_11_gram65_run0 : Option (Grid 12) := box11156_11_gram65_run0Rows.map Grid.ofRows
private theorem box11156_11_gram65_run0_eq : (box11156_11_gram59_right.bind (run row11156Orientation.signs 32 0xa673a763a643a642a342a271a341a7212130321032b7a1b7a197a7b575a4a25472634263b172b342b142713275212130321032b75186a7b586947263b3425142713275212130321084965186869472634263b143b3422130321084968694619491439162514221308496b4a58694936432648463746354634263816365439243)) = box11156_11_gram65_run0 := by decide +kernel

private def box11156_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram65_run0.bind (run row11156Orientation.signs 32 0xa673a763a643a642a342a271a341a7212130321032b7a1b7a197a7b575a4a25472634263b172b342b142713275212130321032b75186a7b586947263b3425142))).map Grid.toRows)
private def box11156_11_gram65_run32 : Option (Grid 12) := box11156_11_gram65_run32Rows.map Grid.ofRows
private theorem box11156_11_gram65_run32_eq : (box11156_11_gram65_run0.bind (run row11156Orientation.signs 32 0xa673a763a643a642a342a271a341a7212130321032b7a1b7a197a7b575a4a25472634263b172b342b142713275212130321032b75186a7b586947263b3425142)) = box11156_11_gram65_run32 := by decide +kernel

private theorem box11156_11_gram65_run : box11156_11_gram59_right.bind (run row11156Orientation.signs 64 0xa673a763a643a642a342a271a341a7212130321032b7a1b7a197a7b575a4a25472634263b172b342b142713275212130321032b75186a7b586947263b3425142713275212130321084965186869472634263b143b3422130321084968694619491439162514221308496b4a58694936432648463746354634263816365439243) = box11156_11_gram65_run32 :=
  run_from_eq row11156Orientation.signs 32 32 0xa673a763a643a642a342a271a341a7212130321032b7a1b7a197a7b575a4a25472634263b172b342b142713275212130321032b75186a7b586947263b3425142713275212130321084965186869472634263b143b3422130321084968694619491439162514221308496b4a58694936432648463746354634263816365439243 box11156_11_gram65_run0_eq (box11156_11_gram65_run32_eq)

def box11156_11_gram65 : Tree 12 := .close 64 0xa673a763a643a642a342a271a341a7212130321032b7a1b7a197a7b575a4a25472634263b172b342b142713275212130321032b75186a7b586947263b3425142713275212130321084965186869472634263b143b3422130321084968694619491439162514221308496b4a58694936432648463746354634263816365439243
private theorem box11156_11_gram65_checked : box11156_11_gram65.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram65_run (by decide +kernel)

def box11156_11_gram59 : Tree 12 := .split 11 0x32107432213032107263213032102130936432648431 3 6 (125115689939341) box11156_11_gram60 box11156_11_gram65
private theorem box11156_11_gram59_checked : box11156_11_gram59.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram59_run box11156_11_gram59_left_eq box11156_11_gram59_right_eq box11156_11_gram60_checked box11156_11_gram65_checked

private def box11156_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram58_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_11_gram66_run0 : Option (Grid 12) := box11156_11_gram66_run0Rows.map Grid.ofRows
private theorem box11156_11_gram66_run0_eq : (box11156_11_gram58_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_11_gram66_run0 := by decide +kernel

private theorem box11156_11_gram66_run : box11156_11_gram58_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_11_gram66_run0 :=
  box11156_11_gram66_run0_eq

def box11156_11_gram66 : Tree 12 := .close 3 0x432032644031
private theorem box11156_11_gram66_checked : box11156_11_gram66.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram66_run (by decide +kernel)

def box11156_11_gram58 : Tree 12 := .split 0 0x0 3 4 (42589023928610) box11156_11_gram59 box11156_11_gram66
private theorem box11156_11_gram58_checked : box11156_11_gram58.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram58_run box11156_11_gram58_left_eq box11156_11_gram58_right_eq box11156_11_gram59_checked box11156_11_gram66_checked

private def box11156_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram57_right.bind (run row11156Orientation.signs 23 0x63b7b6858694b35454636543b8a28231213084965386b4a54365869453643264a254825484635463426381636543))).map Grid.toRows)
private def box11156_11_gram67_run0 : Option (Grid 12) := box11156_11_gram67_run0Rows.map Grid.ofRows
private theorem box11156_11_gram67_run0_eq : (box11156_11_gram57_right.bind (run row11156Orientation.signs 23 0x63b7b6858694b35454636543b8a28231213084965386b4a54365869453643264a254825484635463426381636543)) = box11156_11_gram67_run0 := by decide +kernel

private theorem box11156_11_gram67_run : box11156_11_gram57_right.bind (run row11156Orientation.signs 23 0x63b7b6858694b35454636543b8a28231213084965386b4a54365869453643264a254825484635463426381636543) = box11156_11_gram67_run0 :=
  box11156_11_gram67_run0_eq

def box11156_11_gram67 : Tree 12 := .close 23 0x63b7b6858694b35454636543b8a28231213084965386b4a54365869453643264a254825484635463426381636543
private theorem box11156_11_gram67_checked : box11156_11_gram67.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram67_run (by decide +kernel)

def box11156_11_gram57 : Tree 12 := .split 10 0x3210213032102130321021303210213063943264 3 6 (137216957526996) box11156_11_gram58 box11156_11_gram67
private theorem box11156_11_gram57_checked : box11156_11_gram57.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram57_run box11156_11_gram57_left_eq box11156_11_gram57_right_eq box11156_11_gram58_checked box11156_11_gram67_checked

private def box11156_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram56_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_11_gram68_run0 : Option (Grid 12) := box11156_11_gram68_run0Rows.map Grid.ofRows
private theorem box11156_11_gram68_run0_eq : (box11156_11_gram56_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_11_gram68_run0 := by decide +kernel

private theorem box11156_11_gram68_run : box11156_11_gram56_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_11_gram68_run0 :=
  box11156_11_gram68_run0_eq

def box11156_11_gram68 : Tree 12 := .close 3 0x432032644031
private theorem box11156_11_gram68_checked : box11156_11_gram68.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram68_run (by decide +kernel)

def box11156_11_gram56 : Tree 12 := .split 3 0x849643618631 3 4 (59682077452123) box11156_11_gram57 box11156_11_gram68
theorem box11156_11_gram56_checked : box11156_11_gram56.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram56_run box11156_11_gram56_left_eq box11156_11_gram56_right_eq box11156_11_gram57_checked box11156_11_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
