module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.Bounds

/-! # Gram checks for row 11156 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram0_right.bind (run row11156Orientation.signs 3 0x849643618631))).map Grid.toRows)
private def box11156_10_gram50_run0 : Option (Grid 12) := box11156_10_gram50_run0Rows.map Grid.ofRows
private theorem box11156_10_gram50_run0_eq : (box11156_10_gram0_right.bind (run row11156Orientation.signs 3 0x849643618631)) = box11156_10_gram50_run0 := by decide +kernel

private theorem box11156_10_gram50_run : box11156_10_gram0_right.bind (run row11156Orientation.signs 3 0x849643618631) = box11156_10_gram50_run0 :=
  box11156_10_gram50_run0_eq

private def box11156_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram50_run0 0 0 3 4 (60652674722843) false).map Grid.toRows)
private def box11156_10_gram50_left : Option (Grid 12) := box11156_10_gram50_leftRows.map Grid.ofRows
private theorem box11156_10_gram50_left_eq : splitChild? row11156Orientation.signs box11156_10_gram50_run0 0 0 3 4 (60652674722843) false = box11156_10_gram50_left := by decide +kernel

private def box11156_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram50_run0 0 0 3 4 (60652674722843) true).map Grid.toRows)
private def box11156_10_gram50_right : Option (Grid 12) := box11156_10_gram50_rightRows.map Grid.ofRows
private theorem box11156_10_gram50_right_eq : splitChild? row11156Orientation.signs box11156_10_gram50_run0 0 0 3 4 (60652674722843) true = box11156_10_gram50_right := by decide +kernel

private def box11156_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram50_left.bind (run row11156Orientation.signs 7 0x3210213032107261213063943264))).map Grid.toRows)
private def box11156_10_gram51_run0 : Option (Grid 12) := box11156_10_gram51_run0Rows.map Grid.ofRows
private theorem box11156_10_gram51_run0_eq : (box11156_10_gram50_left.bind (run row11156Orientation.signs 7 0x3210213032107261213063943264)) = box11156_10_gram51_run0 := by decide +kernel

private theorem box11156_10_gram51_run : box11156_10_gram50_left.bind (run row11156Orientation.signs 7 0x3210213032107261213063943264) = box11156_10_gram51_run0 :=
  box11156_10_gram51_run0_eq

private def box11156_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram51_run0 0 0 3 6 (138370447568267) false).map Grid.toRows)
private def box11156_10_gram51_left : Option (Grid 12) := box11156_10_gram51_leftRows.map Grid.ofRows
private theorem box11156_10_gram51_left_eq : splitChild? row11156Orientation.signs box11156_10_gram51_run0 0 0 3 6 (138370447568267) false = box11156_10_gram51_left := by decide +kernel

private def box11156_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram51_run0 0 0 3 6 (138370447568267) true).map Grid.toRows)
private def box11156_10_gram51_right : Option (Grid 12) := box11156_10_gram51_rightRows.map Grid.ofRows
private theorem box11156_10_gram51_right_eq : splitChild? row11156Orientation.signs box11156_10_gram51_run0 0 0 3 6 (138370447568267) true = box11156_10_gram51_right := by decide +kernel

private theorem box11156_10_gram52_run : box11156_10_gram51_left.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram51_left :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram51_left

private def box11156_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram51_left 0 0 3 4 (42529196793546) false).map Grid.toRows)
private def box11156_10_gram52_left : Option (Grid 12) := box11156_10_gram52_leftRows.map Grid.ofRows
private theorem box11156_10_gram52_left_eq : splitChild? row11156Orientation.signs box11156_10_gram51_left 0 0 3 4 (42529196793546) false = box11156_10_gram52_left := by decide +kernel

private def box11156_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram51_left 0 0 3 4 (42529196793546) true).map Grid.toRows)
private def box11156_10_gram52_right : Option (Grid 12) := box11156_10_gram52_rightRows.map Grid.ofRows
private theorem box11156_10_gram52_right_eq : splitChild? row11156Orientation.signs box11156_10_gram51_left 0 0 3 4 (42529196793546) true = box11156_10_gram52_right := by decide +kernel

private def box11156_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram52_left.bind (run row11156Orientation.signs 8 0x32107432213032107263213093643264))).map Grid.toRows)
private def box11156_10_gram53_run0 : Option (Grid 12) := box11156_10_gram53_run0Rows.map Grid.ofRows
private theorem box11156_10_gram53_run0_eq : (box11156_10_gram52_left.bind (run row11156Orientation.signs 8 0x32107432213032107263213093643264)) = box11156_10_gram53_run0 := by decide +kernel

private theorem box11156_10_gram53_run : box11156_10_gram52_left.bind (run row11156Orientation.signs 8 0x32107432213032107263213093643264) = box11156_10_gram53_run0 :=
  box11156_10_gram53_run0_eq

private def box11156_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram53_run0 0 0 3 6 (125831964464896) false).map Grid.toRows)
private def box11156_10_gram53_left : Option (Grid 12) := box11156_10_gram53_leftRows.map Grid.ofRows
private theorem box11156_10_gram53_left_eq : splitChild? row11156Orientation.signs box11156_10_gram53_run0 0 0 3 6 (125831964464896) false = box11156_10_gram53_left := by decide +kernel

private def box11156_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram53_run0 0 0 3 6 (125831964464896) true).map Grid.toRows)
private def box11156_10_gram53_right : Option (Grid 12) := box11156_10_gram53_rightRows.map Grid.ofRows
private theorem box11156_10_gram53_right_eq : splitChild? row11156Orientation.signs box11156_10_gram53_run0 0 0 3 6 (125831964464896) true = box11156_10_gram53_right := by decide +kernel

private theorem box11156_10_gram54_run : box11156_10_gram53_left.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram53_left :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram53_left

private def box11156_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram53_left 0 0 3 4 (33467457828898) false).map Grid.toRows)
private def box11156_10_gram54_left : Option (Grid 12) := box11156_10_gram54_leftRows.map Grid.ofRows
private theorem box11156_10_gram54_left_eq : splitChild? row11156Orientation.signs box11156_10_gram53_left 0 0 3 4 (33467457828898) false = box11156_10_gram54_left := by decide +kernel

private def box11156_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram53_left 0 0 3 4 (33467457828898) true).map Grid.toRows)
private def box11156_10_gram54_right : Option (Grid 12) := box11156_10_gram54_rightRows.map Grid.ofRows
private theorem box11156_10_gram54_right_eq : splitChild? row11156Orientation.signs box11156_10_gram53_left 0 0 3 4 (33467457828898) true = box11156_10_gram54_right := by decide +kernel

private def box11156_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram54_left.bind (run row11156Orientation.signs 2 0x65434031))).map Grid.toRows)
private def box11156_10_gram55_run0 : Option (Grid 12) := box11156_10_gram55_run0Rows.map Grid.ofRows
private theorem box11156_10_gram55_run0_eq : (box11156_10_gram54_left.bind (run row11156Orientation.signs 2 0x65434031)) = box11156_10_gram55_run0 := by decide +kernel

private theorem box11156_10_gram55_run : box11156_10_gram54_left.bind (run row11156Orientation.signs 2 0x65434031) = box11156_10_gram55_run0 :=
  box11156_10_gram55_run0_eq

private def box11156_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram55_run0 0 0 3 6 (119562722913210) false).map Grid.toRows)
private def box11156_10_gram55_left : Option (Grid 12) := box11156_10_gram55_leftRows.map Grid.ofRows
private theorem box11156_10_gram55_left_eq : splitChild? row11156Orientation.signs box11156_10_gram55_run0 0 0 3 6 (119562722913210) false = box11156_10_gram55_left := by decide +kernel

private def box11156_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram55_run0 0 0 3 6 (119562722913210) true).map Grid.toRows)
private def box11156_10_gram55_right : Option (Grid 12) := box11156_10_gram55_rightRows.map Grid.ofRows
private theorem box11156_10_gram55_right_eq : splitChild? row11156Orientation.signs box11156_10_gram55_run0 0 0 3 6 (119562722913210) true = box11156_10_gram55_right := by decide +kernel

private def box11156_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram55_left.bind (run row11156Orientation.signs 27 0x74b2b47242b7b476b685b873876372638643b3427261879032108493904390622170b4a5976493647463546372637063924361436043))).map Grid.toRows)
private def box11156_10_gram56_run0 : Option (Grid 12) := box11156_10_gram56_run0Rows.map Grid.ofRows
private theorem box11156_10_gram56_run0_eq : (box11156_10_gram55_left.bind (run row11156Orientation.signs 27 0x74b2b47242b7b476b685b873876372638643b3427261879032108493904390622170b4a5976493647463546372637063924361436043)) = box11156_10_gram56_run0 := by decide +kernel

private theorem box11156_10_gram56_run : box11156_10_gram55_left.bind (run row11156Orientation.signs 27 0x74b2b47242b7b476b685b873876372638643b3427261879032108493904390622170b4a5976493647463546372637063924361436043) = box11156_10_gram56_run0 :=
  box11156_10_gram56_run0_eq

def box11156_10_gram56 : Tree 12 := .close 27 0x74b2b47242b7b476b685b873876372638643b3427261879032108493904390622170b4a5976493647463546372637063924361436043
private theorem box11156_10_gram56_checked : box11156_10_gram56.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram56_run (by decide +kernel)

private def box11156_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram55_right.bind (run row11156Orientation.signs 29 0x32b7b376b685b873b673876372638643b3428790321084939043804390622130b4a5976493649264326484637463546342637063654392436043))).map Grid.toRows)
private def box11156_10_gram57_run0 : Option (Grid 12) := box11156_10_gram57_run0Rows.map Grid.ofRows
private theorem box11156_10_gram57_run0_eq : (box11156_10_gram55_right.bind (run row11156Orientation.signs 29 0x32b7b376b685b873b673876372638643b3428790321084939043804390622130b4a5976493649264326484637463546342637063654392436043)) = box11156_10_gram57_run0 := by decide +kernel

private theorem box11156_10_gram57_run : box11156_10_gram55_right.bind (run row11156Orientation.signs 29 0x32b7b376b685b873b673876372638643b3428790321084939043804390622130b4a5976493649264326484637463546342637063654392436043) = box11156_10_gram57_run0 :=
  box11156_10_gram57_run0_eq

def box11156_10_gram57 : Tree 12 := .close 29 0x32b7b376b685b873b673876372638643b3428790321084939043804390622130b4a5976493649264326484637463546342637063654392436043
private theorem box11156_10_gram57_checked : box11156_10_gram57.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram57_run (by decide +kernel)

def box11156_10_gram55 : Tree 12 := .split 2 0x65434031 3 6 (119562722913210) box11156_10_gram56 box11156_10_gram57
private theorem box11156_10_gram55_checked : box11156_10_gram55.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram55_run box11156_10_gram55_left_eq box11156_10_gram55_right_eq box11156_10_gram56_checked box11156_10_gram57_checked

private def box11156_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram54_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031))).map Grid.toRows)
private def box11156_10_gram58_run0 : Option (Grid 12) := box11156_10_gram58_run0Rows.map Grid.ofRows
private theorem box11156_10_gram58_run0_eq : (box11156_10_gram54_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031)) = box11156_10_gram58_run0 := by decide +kernel

private theorem box11156_10_gram58_run : box11156_10_gram54_right.bind (run row11156Orientation.signs 7 0xb2737263b3423240b4a554634031) = box11156_10_gram58_run0 :=
  box11156_10_gram58_run0_eq

def box11156_10_gram58 : Tree 12 := .close 7 0xb2737263b3423240b4a554634031
private theorem box11156_10_gram58_checked : box11156_10_gram58.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram58_run (by decide +kernel)

def box11156_10_gram54 : Tree 12 := .split 0 0x0 3 4 (33467457828898) box11156_10_gram55 box11156_10_gram58
private theorem box11156_10_gram54_checked : box11156_10_gram54.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram54_run box11156_10_gram54_left_eq box11156_10_gram54_right_eq box11156_10_gram55_checked box11156_10_gram58_checked

private def box11156_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram53_right.bind (run row11156Orientation.signs 32 0xa372a34272a1a271a341a2412130321032b7a1b7a197a7b575a472634263b172b142b132713275212130321032b75186a7b586947263b3425142713275212130321032b784965186869472634263b3422130321084968694619491439162514221308496b4a59364326484637463546342638163654392438631))).map Grid.toRows)
private def box11156_10_gram59_run0 : Option (Grid 12) := box11156_10_gram59_run0Rows.map Grid.ofRows
private theorem box11156_10_gram59_run0_eq : (box11156_10_gram53_right.bind (run row11156Orientation.signs 32 0xa372a34272a1a271a341a2412130321032b7a1b7a197a7b575a472634263b172b142b132713275212130321032b75186a7b586947263b3425142713275212130321032b784965186869472634263b3422130321084968694619491439162514221308496b4a59364326484637463546342638163654392438631)) = box11156_10_gram59_run0 := by decide +kernel

private def box11156_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram59_run0.bind (run row11156Orientation.signs 29 0xa372a34272a1a271a341a2412130321032b7a1b7a197a7b575a472634263b172b142b132713275212130321032b75186a7b586947263b3425142))).map Grid.toRows)
private def box11156_10_gram59_run32 : Option (Grid 12) := box11156_10_gram59_run32Rows.map Grid.ofRows
private theorem box11156_10_gram59_run32_eq : (box11156_10_gram59_run0.bind (run row11156Orientation.signs 29 0xa372a34272a1a271a341a2412130321032b7a1b7a197a7b575a472634263b172b142b132713275212130321032b75186a7b586947263b3425142)) = box11156_10_gram59_run32 := by decide +kernel

private theorem box11156_10_gram59_run : box11156_10_gram53_right.bind (run row11156Orientation.signs 61 0xa372a34272a1a271a341a2412130321032b7a1b7a197a7b575a472634263b172b142b132713275212130321032b75186a7b586947263b3425142713275212130321032b784965186869472634263b3422130321084968694619491439162514221308496b4a59364326484637463546342638163654392438631) = box11156_10_gram59_run32 :=
  run_from_eq row11156Orientation.signs 32 29 0xa372a34272a1a271a341a2412130321032b7a1b7a197a7b575a472634263b172b142b132713275212130321032b75186a7b586947263b3425142713275212130321032b784965186869472634263b3422130321084968694619491439162514221308496b4a59364326484637463546342638163654392438631 box11156_10_gram59_run0_eq (box11156_10_gram59_run32_eq)

def box11156_10_gram59 : Tree 12 := .close 61 0xa372a34272a1a271a341a2412130321032b7a1b7a197a7b575a472634263b172b142b132713275212130321032b75186a7b586947263b3425142713275212130321032b784965186869472634263b3422130321084968694619491439162514221308496b4a59364326484637463546342638163654392438631
private theorem box11156_10_gram59_checked : box11156_10_gram59.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram59_run (by decide +kernel)

def box11156_10_gram53 : Tree 12 := .split 8 0x32107432213032107263213093643264 3 6 (125831964464896) box11156_10_gram54 box11156_10_gram59
private theorem box11156_10_gram53_checked : box11156_10_gram53.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram53_run box11156_10_gram53_left_eq box11156_10_gram53_right_eq box11156_10_gram54_checked box11156_10_gram59_checked

private def box11156_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram52_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_10_gram60_run0 : Option (Grid 12) := box11156_10_gram60_run0Rows.map Grid.ofRows
private theorem box11156_10_gram60_run0_eq : (box11156_10_gram52_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_10_gram60_run0 := by decide +kernel

private theorem box11156_10_gram60_run : box11156_10_gram52_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_10_gram60_run0 :=
  box11156_10_gram60_run0_eq

def box11156_10_gram60 : Tree 12 := .close 3 0x432032644031
private theorem box11156_10_gram60_checked : box11156_10_gram60.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram60_run (by decide +kernel)

def box11156_10_gram52 : Tree 12 := .split 0 0x0 3 4 (42529196793546) box11156_10_gram53 box11156_10_gram60
private theorem box11156_10_gram52_checked : box11156_10_gram52.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram52_run box11156_10_gram52_left_eq box11156_10_gram52_right_eq box11156_10_gram53_checked box11156_10_gram60_checked

private def box11156_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram51_right.bind (run row11156Orientation.signs 30 0xb2737263b3424321423021303210b376b685869463943264b6736543b842b34282314031213084965386b4a543658694326482548463546381636543))).map Grid.toRows)
private def box11156_10_gram61_run0 : Option (Grid 12) := box11156_10_gram61_run0Rows.map Grid.ofRows
private theorem box11156_10_gram61_run0_eq : (box11156_10_gram51_right.bind (run row11156Orientation.signs 30 0xb2737263b3424321423021303210b376b685869463943264b6736543b842b34282314031213084965386b4a543658694326482548463546381636543)) = box11156_10_gram61_run0 := by decide +kernel

private theorem box11156_10_gram61_run : box11156_10_gram51_right.bind (run row11156Orientation.signs 30 0xb2737263b3424321423021303210b376b685869463943264b6736543b842b34282314031213084965386b4a543658694326482548463546381636543) = box11156_10_gram61_run0 :=
  box11156_10_gram61_run0_eq

def box11156_10_gram61 : Tree 12 := .close 30 0xb2737263b3424321423021303210b376b685869463943264b6736543b842b34282314031213084965386b4a543658694326482548463546381636543
private theorem box11156_10_gram61_checked : box11156_10_gram61.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram61_run (by decide +kernel)

def box11156_10_gram51 : Tree 12 := .split 7 0x3210213032107261213063943264 3 6 (138370447568267) box11156_10_gram52 box11156_10_gram61
private theorem box11156_10_gram51_checked : box11156_10_gram51.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram51_run box11156_10_gram51_left_eq box11156_10_gram51_right_eq box11156_10_gram52_checked box11156_10_gram61_checked

private def box11156_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram50_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_10_gram62_run0 : Option (Grid 12) := box11156_10_gram62_run0Rows.map Grid.ofRows
private theorem box11156_10_gram62_run0_eq : (box11156_10_gram50_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_10_gram62_run0 := by decide +kernel

private theorem box11156_10_gram62_run : box11156_10_gram50_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_10_gram62_run0 :=
  box11156_10_gram62_run0_eq

def box11156_10_gram62 : Tree 12 := .close 3 0x432032644031
private theorem box11156_10_gram62_checked : box11156_10_gram62.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram62_run (by decide +kernel)

def box11156_10_gram50 : Tree 12 := .split 3 0x849643618631 3 4 (60652674722843) box11156_10_gram51 box11156_10_gram62
theorem box11156_10_gram50_checked : box11156_10_gram50.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11156_10_gram50_run box11156_10_gram50_left_eq box11156_10_gram50_right_eq box11156_10_gram51_checked box11156_10_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
