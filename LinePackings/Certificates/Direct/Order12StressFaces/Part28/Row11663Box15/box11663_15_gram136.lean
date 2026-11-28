module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

/-! # Gram checks for row 11663 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_15_gram136_run : box11663_15_gram135_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram135_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram135_left

private def box11663_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram135_left 0 0 8 11 (-72610256770087) false).map Grid.toRows)
private def box11663_15_gram136_left : Option (Grid 12) := box11663_15_gram136_leftRows.map Grid.ofRows
private theorem box11663_15_gram136_left_eq : splitChild? row11663Orientation.signs box11663_15_gram135_left 0 0 8 11 (-72610256770087) false = box11663_15_gram136_left := by decide +kernel

private def box11663_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram135_left 0 0 8 11 (-72610256770087) true).map Grid.toRows)
private def box11663_15_gram136_right : Option (Grid 12) := box11663_15_gram136_rightRows.map Grid.ofRows
private theorem box11663_15_gram136_right_eq : splitChild? row11663Orientation.signs box11663_15_gram135_left 0 0 8 11 (-72610256770087) true = box11663_15_gram136_right := by decide +kernel

private theorem box11663_15_gram137_run : box11663_15_gram136_left.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram136_left :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram136_left

private def box11663_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram136_left 0 0 0 11 (176082766348873) false).map Grid.toRows)
private def box11663_15_gram137_left : Option (Grid 12) := box11663_15_gram137_leftRows.map Grid.ofRows
private theorem box11663_15_gram137_left_eq : splitChild? row11663Orientation.signs box11663_15_gram136_left 0 0 0 11 (176082766348873) false = box11663_15_gram137_left := by decide +kernel

private def box11663_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram136_left 0 0 0 11 (176082766348873) true).map Grid.toRows)
private def box11663_15_gram137_right : Option (Grid 12) := box11663_15_gram137_rightRows.map Grid.ofRows
private theorem box11663_15_gram137_right_eq : splitChild? row11663Orientation.signs box11663_15_gram136_left 0 0 0 11 (176082766348873) true = box11663_15_gram137_right := by decide +kernel

private def box11663_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram137_left.bind (run row11663Orientation.signs 1 0x32b0))).map Grid.toRows)
private def box11663_15_gram138_run0 : Option (Grid 12) := box11663_15_gram138_run0Rows.map Grid.ofRows
private theorem box11663_15_gram138_run0_eq : (box11663_15_gram137_left.bind (run row11663Orientation.signs 1 0x32b0)) = box11663_15_gram138_run0 := by decide +kernel

private theorem box11663_15_gram138_run : box11663_15_gram137_left.bind (run row11663Orientation.signs 1 0x32b0) = box11663_15_gram138_run0 :=
  box11663_15_gram138_run0_eq

private def box11663_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram138_run0 0 0 3 11 (52354182665581) false).map Grid.toRows)
private def box11663_15_gram138_left : Option (Grid 12) := box11663_15_gram138_leftRows.map Grid.ofRows
private theorem box11663_15_gram138_left_eq : splitChild? row11663Orientation.signs box11663_15_gram138_run0 0 0 3 11 (52354182665581) false = box11663_15_gram138_left := by decide +kernel

private def box11663_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram138_run0 0 0 3 11 (52354182665581) true).map Grid.toRows)
private def box11663_15_gram138_right : Option (Grid 12) := box11663_15_gram138_rightRows.map Grid.ofRows
private theorem box11663_15_gram138_right_eq : splitChild? row11663Orientation.signs box11663_15_gram138_run0 0 0 3 11 (52354182665581) true = box11663_15_gram138_right := by decide +kernel

private def box11663_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram138_left.bind (run row11663Orientation.signs 6 0x632032b660b3b26332b0b230))).map Grid.toRows)
private def box11663_15_gram139_run0 : Option (Grid 12) := box11663_15_gram139_run0Rows.map Grid.ofRows
private theorem box11663_15_gram139_run0_eq : (box11663_15_gram138_left.bind (run row11663Orientation.signs 6 0x632032b660b3b26332b0b230)) = box11663_15_gram139_run0 := by decide +kernel

private theorem box11663_15_gram139_run : box11663_15_gram138_left.bind (run row11663Orientation.signs 6 0x632032b660b3b26332b0b230) = box11663_15_gram139_run0 :=
  box11663_15_gram139_run0_eq

def box11663_15_gram139 : Tree 12 := .close 6 0x632032b660b3b26332b0b230
private theorem box11663_15_gram139_checked : box11663_15_gram139.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram138_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram139_run (by decide +kernel)

private def box11663_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram138_right.bind (run row11663Orientation.signs 13 0x82b632b0b230b26332b0b230b26332b0b230b26332b0b230b130))).map Grid.toRows)
private def box11663_15_gram140_run0 : Option (Grid 12) := box11663_15_gram140_run0Rows.map Grid.ofRows
private theorem box11663_15_gram140_run0_eq : (box11663_15_gram138_right.bind (run row11663Orientation.signs 13 0x82b632b0b230b26332b0b230b26332b0b230b26332b0b230b130)) = box11663_15_gram140_run0 := by decide +kernel

private theorem box11663_15_gram140_run : box11663_15_gram138_right.bind (run row11663Orientation.signs 13 0x82b632b0b230b26332b0b230b26332b0b230b26332b0b230b130) = box11663_15_gram140_run0 :=
  box11663_15_gram140_run0_eq

private def box11663_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram140_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram140_left : Option (Grid 12) := box11663_15_gram140_leftRows.map Grid.ofRows
private theorem box11663_15_gram140_left_eq : splitChild? row11663Orientation.signs box11663_15_gram140_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram140_left := by decide +kernel

private def box11663_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram140_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram140_right : Option (Grid 12) := box11663_15_gram140_rightRows.map Grid.ofRows
private theorem box11663_15_gram140_right_eq : splitChild? row11663Orientation.signs box11663_15_gram140_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram140_right := by decide +kernel

private def box11663_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram140_left.bind (run row11663Orientation.signs 13 0x321032b882b6218381b232b0b280b230213082b632b0b280b230))).map Grid.toRows)
private def box11663_15_gram141_run0 : Option (Grid 12) := box11663_15_gram141_run0Rows.map Grid.ofRows
private theorem box11663_15_gram141_run0_eq : (box11663_15_gram140_left.bind (run row11663Orientation.signs 13 0x321032b882b6218381b232b0b280b230213082b632b0b280b230)) = box11663_15_gram141_run0 := by decide +kernel

private theorem box11663_15_gram141_run : box11663_15_gram140_left.bind (run row11663Orientation.signs 13 0x321032b882b6218381b232b0b280b230213082b632b0b280b230) = box11663_15_gram141_run0 :=
  box11663_15_gram141_run0_eq

def box11663_15_gram141 : Tree 12 := .close 13 0x321032b882b6218381b232b0b280b230213082b632b0b280b230
private theorem box11663_15_gram141_checked : box11663_15_gram141.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram140_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram141_run (by decide +kernel)

private def box11663_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram140_right.bind (run row11663Orientation.signs 4 0xb28382b032b0b280))).map Grid.toRows)
private def box11663_15_gram142_run0 : Option (Grid 12) := box11663_15_gram142_run0Rows.map Grid.ofRows
private theorem box11663_15_gram142_run0_eq : (box11663_15_gram140_right.bind (run row11663Orientation.signs 4 0xb28382b032b0b280)) = box11663_15_gram142_run0 := by decide +kernel

private theorem box11663_15_gram142_run : box11663_15_gram140_right.bind (run row11663Orientation.signs 4 0xb28382b032b0b280) = box11663_15_gram142_run0 :=
  box11663_15_gram142_run0_eq

def box11663_15_gram142 : Tree 12 := .close 4 0xb28382b032b0b280
private theorem box11663_15_gram142_checked : box11663_15_gram142.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram142_run (by decide +kernel)

def box11663_15_gram140 : Tree 12 := .split 13 0x82b632b0b230b26332b0b230b26332b0b230b26332b0b230b130 8 11 (-93977199178330) box11663_15_gram141 box11663_15_gram142
private theorem box11663_15_gram140_checked : box11663_15_gram140.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram138_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram140_run box11663_15_gram140_left_eq box11663_15_gram140_right_eq box11663_15_gram141_checked box11663_15_gram142_checked

def box11663_15_gram138 : Tree 12 := .split 1 0x32b0 3 11 (52354182665581) box11663_15_gram139 box11663_15_gram140
private theorem box11663_15_gram138_checked : box11663_15_gram138.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram137_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram138_run box11663_15_gram138_left_eq box11663_15_gram138_right_eq box11663_15_gram139_checked box11663_15_gram140_checked

private def box11663_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram137_right.bind (run row11663Orientation.signs 3 0xb32032b6b230))).map Grid.toRows)
private def box11663_15_gram143_run0 : Option (Grid 12) := box11663_15_gram143_run0Rows.map Grid.ofRows
private theorem box11663_15_gram143_run0_eq : (box11663_15_gram137_right.bind (run row11663Orientation.signs 3 0xb32032b6b230)) = box11663_15_gram143_run0 := by decide +kernel

private theorem box11663_15_gram143_run : box11663_15_gram137_right.bind (run row11663Orientation.signs 3 0xb32032b6b230) = box11663_15_gram143_run0 :=
  box11663_15_gram143_run0_eq

def box11663_15_gram143 : Tree 12 := .close 3 0xb32032b6b230
private theorem box11663_15_gram143_checked : box11663_15_gram143.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram137_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram143_run (by decide +kernel)

def box11663_15_gram137 : Tree 12 := .split 0 0x0 0 11 (176082766348873) box11663_15_gram138 box11663_15_gram143
private theorem box11663_15_gram137_checked : box11663_15_gram137.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram136_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram137_run box11663_15_gram137_left_eq box11663_15_gram137_right_eq box11663_15_gram138_checked box11663_15_gram143_checked

private def box11663_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram136_right.bind (run row11663Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box11663_15_gram144_run0 : Option (Grid 12) := box11663_15_gram144_run0Rows.map Grid.ofRows
private theorem box11663_15_gram144_run0_eq : (box11663_15_gram136_right.bind (run row11663Orientation.signs 2 0x86b996b8)) = box11663_15_gram144_run0 := by decide +kernel

private theorem box11663_15_gram144_run : box11663_15_gram136_right.bind (run row11663Orientation.signs 2 0x86b996b8) = box11663_15_gram144_run0 :=
  box11663_15_gram144_run0_eq

def box11663_15_gram144 : Tree 12 := .close 2 0x86b996b8
private theorem box11663_15_gram144_checked : box11663_15_gram144.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram136_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram144_run (by decide +kernel)

def box11663_15_gram136 : Tree 12 := .split 0 0x0 8 11 (-72610256770087) box11663_15_gram137 box11663_15_gram144
theorem box11663_15_gram136_checked : box11663_15_gram136.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram135_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram136_run box11663_15_gram136_left_eq box11663_15_gram136_right_eq box11663_15_gram137_checked box11663_15_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
