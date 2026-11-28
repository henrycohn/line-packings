module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

/-! # Gram checks for row 19941 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram0_right.bind (run row19941Orientation.signs 15 0x612065328230632032107253605250212130321021536032b35121303210))).map Grid.toRows)
private def box19941_3_gram132_run0 : Option (Grid 12) := box19941_3_gram132_run0Rows.map Grid.ofRows
private theorem box19941_3_gram132_run0_eq : (box19941_3_gram0_right.bind (run row19941Orientation.signs 15 0x612065328230632032107253605250212130321021536032b35121303210)) = box19941_3_gram132_run0 := by decide +kernel

private theorem box19941_3_gram132_run : box19941_3_gram0_right.bind (run row19941Orientation.signs 15 0x612065328230632032107253605250212130321021536032b35121303210) = box19941_3_gram132_run0 :=
  box19941_3_gram132_run0_eq

private def box19941_3_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram132_run0 0 0 4 11 (109871822293413) false).map Grid.toRows)
private def box19941_3_gram132_left : Option (Grid 12) := box19941_3_gram132_leftRows.map Grid.ofRows
private theorem box19941_3_gram132_left_eq : splitChild? row19941Orientation.signs box19941_3_gram132_run0 0 0 4 11 (109871822293413) false = box19941_3_gram132_left := by decide +kernel

private def box19941_3_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram132_run0 0 0 4 11 (109871822293413) true).map Grid.toRows)
private def box19941_3_gram132_right : Option (Grid 12) := box19941_3_gram132_rightRows.map Grid.ofRows
private theorem box19941_3_gram132_right_eq : splitChild? row19941Orientation.signs box19941_3_gram132_run0 0 0 4 11 (109871822293413) true = box19941_3_gram132_right := by decide +kernel

private theorem box19941_3_gram133_run : box19941_3_gram132_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram132_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram132_left

private def box19941_3_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram132_left 0 0 3 11 (-81471964010510) false).map Grid.toRows)
private def box19941_3_gram133_left : Option (Grid 12) := box19941_3_gram133_leftRows.map Grid.ofRows
private theorem box19941_3_gram133_left_eq : splitChild? row19941Orientation.signs box19941_3_gram132_left 0 0 3 11 (-81471964010510) false = box19941_3_gram133_left := by decide +kernel

private def box19941_3_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram132_left 0 0 3 11 (-81471964010510) true).map Grid.toRows)
private def box19941_3_gram133_right : Option (Grid 12) := box19941_3_gram133_rightRows.map Grid.ofRows
private theorem box19941_3_gram133_right_eq : splitChild? row19941Orientation.signs box19941_3_gram132_left 0 0 3 11 (-81471964010510) true = box19941_3_gram133_right := by decide +kernel

private theorem box19941_3_gram134_run : box19941_3_gram133_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram133_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram133_left

private def box19941_3_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram133_left 0 0 4 11 (62544355963930) false).map Grid.toRows)
private def box19941_3_gram134_left : Option (Grid 12) := box19941_3_gram134_leftRows.map Grid.ofRows
private theorem box19941_3_gram134_left_eq : splitChild? row19941Orientation.signs box19941_3_gram133_left 0 0 4 11 (62544355963930) false = box19941_3_gram134_left := by decide +kernel

private def box19941_3_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram133_left 0 0 4 11 (62544355963930) true).map Grid.toRows)
private def box19941_3_gram134_right : Option (Grid 12) := box19941_3_gram134_rightRows.map Grid.ofRows
private theorem box19941_3_gram134_right_eq : splitChild? row19941Orientation.signs box19941_3_gram133_left 0 0 4 11 (62544355963930) true = box19941_3_gram134_right := by decide +kernel

private def box19941_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram134_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_3_gram135_run0 : Option (Grid 12) := box19941_3_gram135_run0Rows.map Grid.ofRows
private theorem box19941_3_gram135_run0_eq : (box19941_3_gram134_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_3_gram135_run0 := by decide +kernel

private theorem box19941_3_gram135_run : box19941_3_gram134_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_3_gram135_run0 :=
  box19941_3_gram135_run0_eq

private def box19941_3_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram135_run0 0 0 1 11 (146271794160506) false).map Grid.toRows)
private def box19941_3_gram135_left : Option (Grid 12) := box19941_3_gram135_leftRows.map Grid.ofRows
private theorem box19941_3_gram135_left_eq : splitChild? row19941Orientation.signs box19941_3_gram135_run0 0 0 1 11 (146271794160506) false = box19941_3_gram135_left := by decide +kernel

private def box19941_3_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram135_run0 0 0 1 11 (146271794160506) true).map Grid.toRows)
private def box19941_3_gram135_right : Option (Grid 12) := box19941_3_gram135_rightRows.map Grid.ofRows
private theorem box19941_3_gram135_right_eq : splitChild? row19941Orientation.signs box19941_3_gram135_run0 0 0 1 11 (146271794160506) true = box19941_3_gram135_right := by decide +kernel

private def box19941_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram135_left.bind (run row19941Orientation.signs 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731))).map Grid.toRows)
private def box19941_3_gram136_run0 : Option (Grid 12) := box19941_3_gram136_run0Rows.map Grid.ofRows
private theorem box19941_3_gram136_run0_eq : (box19941_3_gram135_left.bind (run row19941Orientation.signs 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731)) = box19941_3_gram136_run0 := by decide +kernel

private theorem box19941_3_gram136_run : box19941_3_gram135_left.bind (run row19941Orientation.signs 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731) = box19941_3_gram136_run0 :=
  box19941_3_gram136_run0_eq

private def box19941_3_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram136_run0 0 0 3 11 (-108981447267371) false).map Grid.toRows)
private def box19941_3_gram136_left : Option (Grid 12) := box19941_3_gram136_leftRows.map Grid.ofRows
private theorem box19941_3_gram136_left_eq : splitChild? row19941Orientation.signs box19941_3_gram136_run0 0 0 3 11 (-108981447267371) false = box19941_3_gram136_left := by decide +kernel

private def box19941_3_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram136_run0 0 0 3 11 (-108981447267371) true).map Grid.toRows)
private def box19941_3_gram136_right : Option (Grid 12) := box19941_3_gram136_rightRows.map Grid.ofRows
private theorem box19941_3_gram136_right_eq : splitChild? row19941Orientation.signs box19941_3_gram136_run0 0 0 3 11 (-108981447267371) true = box19941_3_gram136_right := by decide +kernel

private def box19941_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram136_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_3_gram137_run0 : Option (Grid 12) := box19941_3_gram137_run0Rows.map Grid.ofRows
private theorem box19941_3_gram137_run0_eq : (box19941_3_gram136_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_3_gram137_run0 := by decide +kernel

private theorem box19941_3_gram137_run : box19941_3_gram136_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_3_gram137_run0 :=
  box19941_3_gram137_run0_eq

def box19941_3_gram137 : Tree 12 := .close 1 0xb031
private theorem box19941_3_gram137_checked : box19941_3_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram136_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram137_run (by decide +kernel)

private def box19941_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram136_right.bind (run row19941Orientation.signs 19 0xa63265326320605250b4b07370b4a27674a5b073a653a351705175baa5b3a532a2b372b3b253))).map Grid.toRows)
private def box19941_3_gram138_run0 : Option (Grid 12) := box19941_3_gram138_run0Rows.map Grid.ofRows
private theorem box19941_3_gram138_run0_eq : (box19941_3_gram136_right.bind (run row19941Orientation.signs 19 0xa63265326320605250b4b07370b4a27674a5b073a653a351705175baa5b3a532a2b372b3b253)) = box19941_3_gram138_run0 := by decide +kernel

private theorem box19941_3_gram138_run : box19941_3_gram136_right.bind (run row19941Orientation.signs 19 0xa63265326320605250b4b07370b4a27674a5b073a653a351705175baa5b3a532a2b372b3b253) = box19941_3_gram138_run0 :=
  box19941_3_gram138_run0_eq

private def box19941_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram138_run0 0 0 4 11 (38880622799189) false).map Grid.toRows)
private def box19941_3_gram138_left : Option (Grid 12) := box19941_3_gram138_leftRows.map Grid.ofRows
private theorem box19941_3_gram138_left_eq : splitChild? row19941Orientation.signs box19941_3_gram138_run0 0 0 4 11 (38880622799189) false = box19941_3_gram138_left := by decide +kernel

private def box19941_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram138_run0 0 0 4 11 (38880622799189) true).map Grid.toRows)
private def box19941_3_gram138_right : Option (Grid 12) := box19941_3_gram138_rightRows.map Grid.ofRows
private theorem box19941_3_gram138_right_eq : splitChild? row19941Orientation.signs box19941_3_gram138_run0 0 0 4 11 (38880622799189) true = box19941_3_gram138_right := by decide +kernel

private def box19941_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram138_left.bind (run row19941Orientation.signs 9 0xa153536265a76375a5b475b4a1b4b75454b1))).map Grid.toRows)
private def box19941_3_gram139_run0 : Option (Grid 12) := box19941_3_gram139_run0Rows.map Grid.ofRows
private theorem box19941_3_gram139_run0_eq : (box19941_3_gram138_left.bind (run row19941Orientation.signs 9 0xa153536265a76375a5b475b4a1b4b75454b1)) = box19941_3_gram139_run0 := by decide +kernel

private theorem box19941_3_gram139_run : box19941_3_gram138_left.bind (run row19941Orientation.signs 9 0xa153536265a76375a5b475b4a1b4b75454b1) = box19941_3_gram139_run0 :=
  box19941_3_gram139_run0_eq

def box19941_3_gram139 : Tree 12 := .close 9 0xa153536265a76375a5b475b4a1b4b75454b1
private theorem box19941_3_gram139_checked : box19941_3_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram138_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram139_run (by decide +kernel)

private def box19941_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram138_right.bind (run row19941Orientation.signs 13 0x63a5a6756375a5b375b353626352653265a7637575b4b75454b1))).map Grid.toRows)
private def box19941_3_gram140_run0 : Option (Grid 12) := box19941_3_gram140_run0Rows.map Grid.ofRows
private theorem box19941_3_gram140_run0_eq : (box19941_3_gram138_right.bind (run row19941Orientation.signs 13 0x63a5a6756375a5b375b353626352653265a7637575b4b75454b1)) = box19941_3_gram140_run0 := by decide +kernel

private theorem box19941_3_gram140_run : box19941_3_gram138_right.bind (run row19941Orientation.signs 13 0x63a5a6756375a5b375b353626352653265a7637575b4b75454b1) = box19941_3_gram140_run0 :=
  box19941_3_gram140_run0_eq

def box19941_3_gram140 : Tree 12 := .close 13 0x63a5a6756375a5b375b353626352653265a7637575b4b75454b1
private theorem box19941_3_gram140_checked : box19941_3_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram138_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram140_run (by decide +kernel)

def box19941_3_gram138 : Tree 12 := .split 19 0xa63265326320605250b4b07370b4a27674a5b073a653a351705175baa5b3a532a2b372b3b253 4 11 (38880622799189) box19941_3_gram139 box19941_3_gram140
private theorem box19941_3_gram138_checked : box19941_3_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram136_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram138_run box19941_3_gram138_left_eq box19941_3_gram138_right_eq box19941_3_gram139_checked box19941_3_gram140_checked

def box19941_3_gram136 : Tree 12 := .split 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731 3 11 (-108981447267371) box19941_3_gram137 box19941_3_gram138
private theorem box19941_3_gram136_checked : box19941_3_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram135_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram136_run box19941_3_gram136_left_eq box19941_3_gram136_right_eq box19941_3_gram137_checked box19941_3_gram138_checked

private def box19941_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram135_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_3_gram141_run0 : Option (Grid 12) := box19941_3_gram141_run0Rows.map Grid.ofRows
private theorem box19941_3_gram141_run0_eq : (box19941_3_gram135_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_3_gram141_run0 := by decide +kernel

private theorem box19941_3_gram141_run : box19941_3_gram135_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_3_gram141_run0 :=
  box19941_3_gram141_run0_eq

def box19941_3_gram141 : Tree 12 := .close 1 0xb031
private theorem box19941_3_gram141_checked : box19941_3_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram135_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram141_run (by decide +kernel)

def box19941_3_gram135 : Tree 12 := .split 1 0xa1b4 1 11 (146271794160506) box19941_3_gram136 box19941_3_gram141
private theorem box19941_3_gram135_checked : box19941_3_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram134_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram135_run box19941_3_gram135_left_eq box19941_3_gram135_right_eq box19941_3_gram136_checked box19941_3_gram141_checked

private theorem box19941_3_gram142_run : box19941_3_gram134_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram134_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram134_right

private def box19941_3_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram134_right 0 0 1 11 (144643087806539) false).map Grid.toRows)
private def box19941_3_gram142_left : Option (Grid 12) := box19941_3_gram142_leftRows.map Grid.ofRows
private theorem box19941_3_gram142_left_eq : splitChild? row19941Orientation.signs box19941_3_gram134_right 0 0 1 11 (144643087806539) false = box19941_3_gram142_left := by decide +kernel

private def box19941_3_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram134_right 0 0 1 11 (144643087806539) true).map Grid.toRows)
private def box19941_3_gram142_right : Option (Grid 12) := box19941_3_gram142_rightRows.map Grid.ofRows
private theorem box19941_3_gram142_right_eq : splitChild? row19941Orientation.signs box19941_3_gram134_right 0 0 1 11 (144643087806539) true = box19941_3_gram142_right := by decide +kernel

private def box19941_3_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram142_left.bind (run row19941Orientation.signs 6 0x7532435174baa5b454b1b731))).map Grid.toRows)
private def box19941_3_gram143_run0 : Option (Grid 12) := box19941_3_gram143_run0Rows.map Grid.ofRows
private theorem box19941_3_gram143_run0_eq : (box19941_3_gram142_left.bind (run row19941Orientation.signs 6 0x7532435174baa5b454b1b731)) = box19941_3_gram143_run0 := by decide +kernel

private theorem box19941_3_gram143_run : box19941_3_gram142_left.bind (run row19941Orientation.signs 6 0x7532435174baa5b454b1b731) = box19941_3_gram143_run0 :=
  box19941_3_gram143_run0_eq

private def box19941_3_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram143_run0 0 0 4 11 (86208089128671) false).map Grid.toRows)
private def box19941_3_gram143_left : Option (Grid 12) := box19941_3_gram143_leftRows.map Grid.ofRows
private theorem box19941_3_gram143_left_eq : splitChild? row19941Orientation.signs box19941_3_gram143_run0 0 0 4 11 (86208089128671) false = box19941_3_gram143_left := by decide +kernel

private def box19941_3_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram143_run0 0 0 4 11 (86208089128671) true).map Grid.toRows)
private def box19941_3_gram143_right : Option (Grid 12) := box19941_3_gram143_rightRows.map Grid.ofRows
private theorem box19941_3_gram143_right_eq : splitChild? row19941Orientation.signs box19941_3_gram143_run0 0 0 4 11 (86208089128671) true = box19941_3_gram143_right := by decide +kernel

private def box19941_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram143_left.bind (run row19941Orientation.signs 11 0x5362635265a7a6536532a3756375a5b475b4a35454b1))).map Grid.toRows)
private def box19941_3_gram144_run0 : Option (Grid 12) := box19941_3_gram144_run0Rows.map Grid.ofRows
private theorem box19941_3_gram144_run0_eq : (box19941_3_gram143_left.bind (run row19941Orientation.signs 11 0x5362635265a7a6536532a3756375a5b475b4a35454b1)) = box19941_3_gram144_run0 := by decide +kernel

private theorem box19941_3_gram144_run : box19941_3_gram143_left.bind (run row19941Orientation.signs 11 0x5362635265a7a6536532a3756375a5b475b4a35454b1) = box19941_3_gram144_run0 :=
  box19941_3_gram144_run0_eq

def box19941_3_gram144 : Tree 12 := .close 11 0x5362635265a7a6536532a3756375a5b475b4a35454b1
private theorem box19941_3_gram144_checked : box19941_3_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram144_run (by decide +kernel)

private def box19941_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram143_right.bind (run row19941Orientation.signs 13 0x10535362635265a775b4a65374baa375a5b475b4a35454b1b741))).map Grid.toRows)
private def box19941_3_gram145_run0 : Option (Grid 12) := box19941_3_gram145_run0Rows.map Grid.ofRows
private theorem box19941_3_gram145_run0_eq : (box19941_3_gram143_right.bind (run row19941Orientation.signs 13 0x10535362635265a775b4a65374baa375a5b475b4a35454b1b741)) = box19941_3_gram145_run0 := by decide +kernel

private theorem box19941_3_gram145_run : box19941_3_gram143_right.bind (run row19941Orientation.signs 13 0x10535362635265a775b4a65374baa375a5b475b4a35454b1b741) = box19941_3_gram145_run0 :=
  box19941_3_gram145_run0_eq

def box19941_3_gram145 : Tree 12 := .close 13 0x10535362635265a775b4a65374baa375a5b475b4a35454b1b741
private theorem box19941_3_gram145_checked : box19941_3_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram145_run (by decide +kernel)

def box19941_3_gram143 : Tree 12 := .split 6 0x7532435174baa5b454b1b731 4 11 (86208089128671) box19941_3_gram144 box19941_3_gram145
private theorem box19941_3_gram143_checked : box19941_3_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram142_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram143_run box19941_3_gram143_left_eq box19941_3_gram143_right_eq box19941_3_gram144_checked box19941_3_gram145_checked

private def box19941_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram142_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_3_gram146_run0 : Option (Grid 12) := box19941_3_gram146_run0Rows.map Grid.ofRows
private theorem box19941_3_gram146_run0_eq : (box19941_3_gram142_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_3_gram146_run0 := by decide +kernel

private theorem box19941_3_gram146_run : box19941_3_gram142_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_3_gram146_run0 :=
  box19941_3_gram146_run0_eq

def box19941_3_gram146 : Tree 12 := .close 1 0xb031
private theorem box19941_3_gram146_checked : box19941_3_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram142_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram146_run (by decide +kernel)

def box19941_3_gram142 : Tree 12 := .split 0 0x0 1 11 (144643087806539) box19941_3_gram143 box19941_3_gram146
private theorem box19941_3_gram142_checked : box19941_3_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram134_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram142_run box19941_3_gram142_left_eq box19941_3_gram142_right_eq box19941_3_gram143_checked box19941_3_gram146_checked

def box19941_3_gram134 : Tree 12 := .split 0 0x0 4 11 (62544355963930) box19941_3_gram135 box19941_3_gram142
private theorem box19941_3_gram134_checked : box19941_3_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram133_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram134_run box19941_3_gram134_left_eq box19941_3_gram134_right_eq box19941_3_gram135_checked box19941_3_gram142_checked

private def box19941_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram133_right.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_3_gram147_run0 : Option (Grid 12) := box19941_3_gram147_run0Rows.map Grid.ofRows
private theorem box19941_3_gram147_run0_eq : (box19941_3_gram133_right.bind (run row19941Orientation.signs 1 0xb253)) = box19941_3_gram147_run0 := by decide +kernel

private theorem box19941_3_gram147_run : box19941_3_gram133_right.bind (run row19941Orientation.signs 1 0xb253) = box19941_3_gram147_run0 :=
  box19941_3_gram147_run0_eq

private def box19941_3_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram147_run0 0 0 1 11 (157199288622896) false).map Grid.toRows)
private def box19941_3_gram147_left : Option (Grid 12) := box19941_3_gram147_leftRows.map Grid.ofRows
private theorem box19941_3_gram147_left_eq : splitChild? row19941Orientation.signs box19941_3_gram147_run0 0 0 1 11 (157199288622896) false = box19941_3_gram147_left := by decide +kernel

private def box19941_3_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram147_run0 0 0 1 11 (157199288622896) true).map Grid.toRows)
private def box19941_3_gram147_right : Option (Grid 12) := box19941_3_gram147_rightRows.map Grid.ofRows
private theorem box19941_3_gram147_right_eq : splitChild? row19941Orientation.signs box19941_3_gram147_run0 0 0 1 11 (157199288622896) true = box19941_3_gram147_right := by decide +kernel

private def box19941_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram147_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_3_gram148_run0 : Option (Grid 12) := box19941_3_gram148_run0Rows.map Grid.ofRows
private theorem box19941_3_gram148_run0_eq : (box19941_3_gram147_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_3_gram148_run0 := by decide +kernel

private theorem box19941_3_gram148_run : box19941_3_gram147_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_3_gram148_run0 :=
  box19941_3_gram148_run0_eq

private def box19941_3_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram148_run0 0 0 4 11 (62544355963930) false).map Grid.toRows)
private def box19941_3_gram148_left : Option (Grid 12) := box19941_3_gram148_leftRows.map Grid.ofRows
private theorem box19941_3_gram148_left_eq : splitChild? row19941Orientation.signs box19941_3_gram148_run0 0 0 4 11 (62544355963930) false = box19941_3_gram148_left := by decide +kernel

private def box19941_3_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram148_run0 0 0 4 11 (62544355963930) true).map Grid.toRows)
private def box19941_3_gram148_right : Option (Grid 12) := box19941_3_gram148_rightRows.map Grid.ofRows
private theorem box19941_3_gram148_right_eq : splitChild? row19941Orientation.signs box19941_3_gram148_run0 0 0 4 11 (62544355963930) true = box19941_3_gram148_right := by decide +kernel

private def box19941_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram148_left.bind (run row19941Orientation.signs 27 0x32a6a276a675637575b4b754a5b3b7a3a653a253a35154bab4a574a575b475a4b754b354a5b37541a341743143b5a2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_3_gram149_run0 : Option (Grid 12) := box19941_3_gram149_run0Rows.map Grid.ofRows
private theorem box19941_3_gram149_run0_eq : (box19941_3_gram148_left.bind (run row19941Orientation.signs 27 0x32a6a276a675637575b4b754a5b3b7a3a653a253a35154bab4a574a575b475a4b754b354a5b37541a341743143b5a2b5a5b4a1b454b1)) = box19941_3_gram149_run0 := by decide +kernel

private theorem box19941_3_gram149_run : box19941_3_gram148_left.bind (run row19941Orientation.signs 27 0x32a6a276a675637575b4b754a5b3b7a3a653a253a35154bab4a574a575b475a4b754b354a5b37541a341743143b5a2b5a5b4a1b454b1) = box19941_3_gram149_run0 :=
  box19941_3_gram149_run0_eq

def box19941_3_gram149 : Tree 12 := .close 27 0x32a6a276a675637575b4b754a5b3b7a3a653a253a35154bab4a574a575b475a4b754b354a5b37541a341743143b5a2b5a5b4a1b454b1
private theorem box19941_3_gram149_checked : box19941_3_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram148_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram149_run (by decide +kernel)

private theorem box19941_3_gram150_run : box19941_3_gram148_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram148_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram148_right

private def box19941_3_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram148_right 0 0 3 11 (-48344426822479) false).map Grid.toRows)
private def box19941_3_gram150_left : Option (Grid 12) := box19941_3_gram150_leftRows.map Grid.ofRows
private theorem box19941_3_gram150_left_eq : splitChild? row19941Orientation.signs box19941_3_gram148_right 0 0 3 11 (-48344426822479) false = box19941_3_gram150_left := by decide +kernel

private def box19941_3_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram148_right 0 0 3 11 (-48344426822479) true).map Grid.toRows)
private def box19941_3_gram150_right : Option (Grid 12) := box19941_3_gram150_rightRows.map Grid.ofRows
private theorem box19941_3_gram150_right_eq : splitChild? row19941Orientation.signs box19941_3_gram148_right 0 0 3 11 (-48344426822479) true = box19941_3_gram150_right := by decide +kernel

private def box19941_3_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram150_left.bind (run row19941Orientation.signs 2 0x74bab721))).map Grid.toRows)
private def box19941_3_gram151_run0 : Option (Grid 12) := box19941_3_gram151_run0Rows.map Grid.ofRows
private theorem box19941_3_gram151_run0_eq : (box19941_3_gram150_left.bind (run row19941Orientation.signs 2 0x74bab721)) = box19941_3_gram151_run0 := by decide +kernel

private theorem box19941_3_gram151_run : box19941_3_gram150_left.bind (run row19941Orientation.signs 2 0x74bab721) = box19941_3_gram151_run0 :=
  box19941_3_gram151_run0_eq

private def box19941_3_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram151_run0 0 0 1 11 (133535555458154) false).map Grid.toRows)
private def box19941_3_gram151_left : Option (Grid 12) := box19941_3_gram151_leftRows.map Grid.ofRows
private theorem box19941_3_gram151_left_eq : splitChild? row19941Orientation.signs box19941_3_gram151_run0 0 0 1 11 (133535555458154) false = box19941_3_gram151_left := by decide +kernel

private def box19941_3_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram151_run0 0 0 1 11 (133535555458154) true).map Grid.toRows)
private def box19941_3_gram151_right : Option (Grid 12) := box19941_3_gram151_rightRows.map Grid.ofRows
private theorem box19941_3_gram151_right_eq : splitChild? row19941Orientation.signs box19941_3_gram151_run0 0 0 1 11 (133535555458154) true = box19941_3_gram151_right := by decide +kernel

private def box19941_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram151_left.bind (run row19941Orientation.signs 32 0x30626352605250212130321065a721b575b475a4a5b3a653b2536532b7306320321074ba21b570b4a354a5b3b25360524351a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721))).map Grid.toRows)
private def box19941_3_gram152_run0 : Option (Grid 12) := box19941_3_gram152_run0Rows.map Grid.ofRows
private theorem box19941_3_gram152_run0_eq : (box19941_3_gram151_left.bind (run row19941Orientation.signs 32 0x30626352605250212130321065a721b575b475a4a5b3a653b2536532b7306320321074ba21b570b4a354a5b3b25360524351a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721)) = box19941_3_gram152_run0 := by decide +kernel

private def box19941_3_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram152_run0.bind (run row19941Orientation.signs 7 0x30626352605250212130321065a7))).map Grid.toRows)
private def box19941_3_gram152_run32 : Option (Grid 12) := box19941_3_gram152_run32Rows.map Grid.ofRows
private theorem box19941_3_gram152_run32_eq : (box19941_3_gram152_run0.bind (run row19941Orientation.signs 7 0x30626352605250212130321065a7)) = box19941_3_gram152_run32 := by decide +kernel

private theorem box19941_3_gram152_run : box19941_3_gram151_left.bind (run row19941Orientation.signs 39 0x30626352605250212130321065a721b575b475a4a5b3a653b2536532b7306320321074ba21b570b4a354a5b3b25360524351a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721) = box19941_3_gram152_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x30626352605250212130321065a721b575b475a4a5b3a653b2536532b7306320321074ba21b570b4a354a5b3b25360524351a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721 box19941_3_gram152_run0_eq (box19941_3_gram152_run32_eq)

def box19941_3_gram152 : Tree 12 := .close 39 0x30626352605250212130321065a721b575b475a4a5b3a653b2536532b7306320321074ba21b570b4a354a5b3b25360524351a341502143b0b7302130321074ba21b5a5b4a1b470b454b1b051b721
private theorem box19941_3_gram152_checked : box19941_3_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram151_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram152_run (by decide +kernel)

private def box19941_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram151_right.bind (run row19941Orientation.signs 21 0x30626352605265a775b4a5b3a65374baa354a5b343517541a34143b0b730a5b4a1b454b17081b05181b0))).map Grid.toRows)
private def box19941_3_gram153_run0 : Option (Grid 12) := box19941_3_gram153_run0Rows.map Grid.ofRows
private theorem box19941_3_gram153_run0_eq : (box19941_3_gram151_right.bind (run row19941Orientation.signs 21 0x30626352605265a775b4a5b3a65374baa354a5b343517541a34143b0b730a5b4a1b454b17081b05181b0)) = box19941_3_gram153_run0 := by decide +kernel

private theorem box19941_3_gram153_run : box19941_3_gram151_right.bind (run row19941Orientation.signs 21 0x30626352605265a775b4a5b3a65374baa354a5b343517541a34143b0b730a5b4a1b454b17081b05181b0) = box19941_3_gram153_run0 :=
  box19941_3_gram153_run0_eq

def box19941_3_gram153 : Tree 12 := .close 21 0x30626352605265a775b4a5b3a65374baa354a5b343517541a34143b0b730a5b4a1b454b17081b05181b0
private theorem box19941_3_gram153_checked : box19941_3_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram151_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram153_run (by decide +kernel)

def box19941_3_gram151 : Tree 12 := .split 2 0x74bab721 1 11 (133535555458154) box19941_3_gram152 box19941_3_gram153
private theorem box19941_3_gram151_checked : box19941_3_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram150_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram151_run box19941_3_gram151_left_eq box19941_3_gram151_right_eq box19941_3_gram152_checked box19941_3_gram153_checked

private def box19941_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram150_right.bind (run row19941Orientation.signs 14 0xb063b65363b260b25362b652653232b06320321021b5b683b083b253))).map Grid.toRows)
private def box19941_3_gram154_run0 : Option (Grid 12) := box19941_3_gram154_run0Rows.map Grid.ofRows
private theorem box19941_3_gram154_run0_eq : (box19941_3_gram150_right.bind (run row19941Orientation.signs 14 0xb063b65363b260b25362b652653232b06320321021b5b683b083b253)) = box19941_3_gram154_run0 := by decide +kernel

private theorem box19941_3_gram154_run : box19941_3_gram150_right.bind (run row19941Orientation.signs 14 0xb063b65363b260b25362b652653232b06320321021b5b683b083b253) = box19941_3_gram154_run0 :=
  box19941_3_gram154_run0_eq

def box19941_3_gram154 : Tree 12 := .close 14 0xb063b65363b260b25362b652653232b06320321021b5b683b083b253
private theorem box19941_3_gram154_checked : box19941_3_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram150_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram154_run (by decide +kernel)

def box19941_3_gram150 : Tree 12 := .split 0 0x0 3 11 (-48344426822479) box19941_3_gram151 box19941_3_gram154
private theorem box19941_3_gram150_checked : box19941_3_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram148_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram150_run box19941_3_gram150_left_eq box19941_3_gram150_right_eq box19941_3_gram151_checked box19941_3_gram154_checked

def box19941_3_gram148 : Tree 12 := .split 1 0xb051 4 11 (62544355963930) box19941_3_gram149 box19941_3_gram150
private theorem box19941_3_gram148_checked : box19941_3_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram147_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram148_run box19941_3_gram148_left_eq box19941_3_gram148_right_eq box19941_3_gram149_checked box19941_3_gram150_checked

private def box19941_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram147_right.bind (run row19941Orientation.signs 18 0x74a5a5b3a35175baa5b3a351a5b3a351a5b3a341743043b5a5b4a1b454b1b451b351b051))).map Grid.toRows)
private def box19941_3_gram155_run0 : Option (Grid 12) := box19941_3_gram155_run0Rows.map Grid.ofRows
private theorem box19941_3_gram155_run0_eq : (box19941_3_gram147_right.bind (run row19941Orientation.signs 18 0x74a5a5b3a35175baa5b3a351a5b3a351a5b3a341743043b5a5b4a1b454b1b451b351b051)) = box19941_3_gram155_run0 := by decide +kernel

private theorem box19941_3_gram155_run : box19941_3_gram147_right.bind (run row19941Orientation.signs 18 0x74a5a5b3a35175baa5b3a351a5b3a351a5b3a341743043b5a5b4a1b454b1b451b351b051) = box19941_3_gram155_run0 :=
  box19941_3_gram155_run0_eq

private def box19941_3_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram155_run0 0 0 3 11 (-46937928746072) false).map Grid.toRows)
private def box19941_3_gram155_left : Option (Grid 12) := box19941_3_gram155_leftRows.map Grid.ofRows
private theorem box19941_3_gram155_left_eq : splitChild? row19941Orientation.signs box19941_3_gram155_run0 0 0 3 11 (-46937928746072) false = box19941_3_gram155_left := by decide +kernel

private def box19941_3_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram155_run0 0 0 3 11 (-46937928746072) true).map Grid.toRows)
private def box19941_3_gram155_right : Option (Grid 12) := box19941_3_gram155_rightRows.map Grid.ofRows
private theorem box19941_3_gram155_right_eq : splitChild? row19941Orientation.signs box19941_3_gram155_run0 0 0 3 11 (-46937928746072) true = box19941_3_gram155_right := by decide +kernel

private def box19941_3_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram155_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_3_gram156_run0 : Option (Grid 12) := box19941_3_gram156_run0Rows.map Grid.ofRows
private theorem box19941_3_gram156_run0_eq : (box19941_3_gram155_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_3_gram156_run0 := by decide +kernel

private theorem box19941_3_gram156_run : box19941_3_gram155_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_3_gram156_run0 :=
  box19941_3_gram156_run0_eq

def box19941_3_gram156 : Tree 12 := .close 1 0xb031
private theorem box19941_3_gram156_checked : box19941_3_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram155_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram156_run (by decide +kernel)

private def box19941_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram155_right.bind (run row19941Orientation.signs 11 0x30626352605265a750b475a4a5b354b3b083a653a351))).map Grid.toRows)
private def box19941_3_gram157_run0 : Option (Grid 12) := box19941_3_gram157_run0Rows.map Grid.ofRows
private theorem box19941_3_gram157_run0_eq : (box19941_3_gram155_right.bind (run row19941Orientation.signs 11 0x30626352605265a750b475a4a5b354b3b083a653a351)) = box19941_3_gram157_run0 := by decide +kernel

private theorem box19941_3_gram157_run : box19941_3_gram155_right.bind (run row19941Orientation.signs 11 0x30626352605265a750b475a4a5b354b3b083a653a351) = box19941_3_gram157_run0 :=
  box19941_3_gram157_run0_eq

def box19941_3_gram157 : Tree 12 := .close 11 0x30626352605265a750b475a4a5b354b3b083a653a351
private theorem box19941_3_gram157_checked : box19941_3_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram155_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram157_run (by decide +kernel)

def box19941_3_gram155 : Tree 12 := .split 18 0x74a5a5b3a35175baa5b3a351a5b3a351a5b3a341743043b5a5b4a1b454b1b451b351b051 3 11 (-46937928746072) box19941_3_gram156 box19941_3_gram157
private theorem box19941_3_gram155_checked : box19941_3_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram147_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram155_run box19941_3_gram155_left_eq box19941_3_gram155_right_eq box19941_3_gram156_checked box19941_3_gram157_checked

def box19941_3_gram147 : Tree 12 := .split 1 0xb253 1 11 (157199288622896) box19941_3_gram148 box19941_3_gram155
private theorem box19941_3_gram147_checked : box19941_3_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram133_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram147_run box19941_3_gram147_left_eq box19941_3_gram147_right_eq box19941_3_gram148_checked box19941_3_gram155_checked

def box19941_3_gram133 : Tree 12 := .split 0 0x0 3 11 (-81471964010510) box19941_3_gram134 box19941_3_gram147
private theorem box19941_3_gram133_checked : box19941_3_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram132_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram133_run box19941_3_gram133_left_eq box19941_3_gram133_right_eq box19941_3_gram134_checked box19941_3_gram147_checked

private theorem box19941_3_gram158_run : box19941_3_gram132_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram132_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram132_right

private def box19941_3_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram132_right 0 0 3 11 (-81471964010510) false).map Grid.toRows)
private def box19941_3_gram158_left : Option (Grid 12) := box19941_3_gram158_leftRows.map Grid.ofRows
private theorem box19941_3_gram158_left_eq : splitChild? row19941Orientation.signs box19941_3_gram132_right 0 0 3 11 (-81471964010510) false = box19941_3_gram158_left := by decide +kernel

private def box19941_3_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram132_right 0 0 3 11 (-81471964010510) true).map Grid.toRows)
private def box19941_3_gram158_right : Option (Grid 12) := box19941_3_gram158_rightRows.map Grid.ofRows
private theorem box19941_3_gram158_right_eq : splitChild? row19941Orientation.signs box19941_3_gram132_right 0 0 3 11 (-81471964010510) true = box19941_3_gram158_right := by decide +kernel

private def box19941_3_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram158_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731))).map Grid.toRows)
private def box19941_3_gram159_run0 : Option (Grid 12) := box19941_3_gram159_run0Rows.map Grid.ofRows
private theorem box19941_3_gram159_run0_eq : (box19941_3_gram158_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731)) = box19941_3_gram159_run0 := by decide +kernel

private theorem box19941_3_gram159_run : box19941_3_gram158_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731) = box19941_3_gram159_run0 :=
  box19941_3_gram159_run0_eq

private def box19941_3_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram159_run0 0 0 4 11 (157199288622896) false).map Grid.toRows)
private def box19941_3_gram159_left : Option (Grid 12) := box19941_3_gram159_leftRows.map Grid.ofRows
private theorem box19941_3_gram159_left_eq : splitChild? row19941Orientation.signs box19941_3_gram159_run0 0 0 4 11 (157199288622896) false = box19941_3_gram159_left := by decide +kernel

private def box19941_3_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram159_run0 0 0 4 11 (157199288622896) true).map Grid.toRows)
private def box19941_3_gram159_right : Option (Grid 12) := box19941_3_gram159_rightRows.map Grid.ofRows
private theorem box19941_3_gram159_right_eq : splitChild? row19941Orientation.signs box19941_3_gram159_run0 0 0 4 11 (157199288622896) true = box19941_3_gram159_right := by decide +kernel

private theorem box19941_3_gram160_run : box19941_3_gram159_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram159_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram159_left

private def box19941_3_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram159_left 0 0 1 11 (146275987800307) false).map Grid.toRows)
private def box19941_3_gram160_left : Option (Grid 12) := box19941_3_gram160_leftRows.map Grid.ofRows
private theorem box19941_3_gram160_left_eq : splitChild? row19941Orientation.signs box19941_3_gram159_left 0 0 1 11 (146275987800307) false = box19941_3_gram160_left := by decide +kernel

private def box19941_3_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram159_left 0 0 1 11 (146275987800307) true).map Grid.toRows)
private def box19941_3_gram160_right : Option (Grid 12) := box19941_3_gram160_rightRows.map Grid.ofRows
private theorem box19941_3_gram160_right_eq : splitChild? row19941Orientation.signs box19941_3_gram159_left 0 0 1 11 (146275987800307) true = box19941_3_gram160_right := by decide +kernel

private def box19941_3_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram160_left.bind (run row19941Orientation.signs 32 0x962121902130912061209210321061b960b9b6a7219661b4a67491749074906264b1b69192719761904174bab6a764a7b7a46194917474ba64a797b4b7a491a4b974a974a674a174b74174bab741))).map Grid.toRows)
private def box19941_3_gram161_run0 : Option (Grid 12) := box19941_3_gram161_run0Rows.map Grid.ofRows
private theorem box19941_3_gram161_run0_eq : (box19941_3_gram160_left.bind (run row19941Orientation.signs 32 0x962121902130912061209210321061b960b9b6a7219661b4a67491749074906264b1b69192719761904174bab6a764a7b7a46194917474ba64a797b4b7a491a4b974a974a674a174b74174bab741)) = box19941_3_gram161_run0 := by decide +kernel

private def box19941_3_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram161_run0.bind (run row19941Orientation.signs 7 0x9621219021309120612092103210))).map Grid.toRows)
private def box19941_3_gram161_run32 : Option (Grid 12) := box19941_3_gram161_run32Rows.map Grid.ofRows
private theorem box19941_3_gram161_run32_eq : (box19941_3_gram161_run0.bind (run row19941Orientation.signs 7 0x9621219021309120612092103210)) = box19941_3_gram161_run32 := by decide +kernel

private theorem box19941_3_gram161_run : box19941_3_gram160_left.bind (run row19941Orientation.signs 39 0x962121902130912061209210321061b960b9b6a7219661b4a67491749074906264b1b69192719761904174bab6a764a7b7a46194917474ba64a797b4b7a491a4b974a974a674a174b74174bab741) = box19941_3_gram161_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x962121902130912061209210321061b960b9b6a7219661b4a67491749074906264b1b69192719761904174bab6a764a7b7a46194917474ba64a797b4b7a491a4b974a974a674a174b74174bab741 box19941_3_gram161_run0_eq (box19941_3_gram161_run32_eq)

def box19941_3_gram161 : Tree 12 := .close 39 0x962121902130912061209210321061b960b9b6a7219661b4a67491749074906264b1b69192719761904174bab6a764a7b7a46194917474ba64a797b4b7a491a4b974a974a674a174b74174bab741
private theorem box19941_3_gram161_checked : box19941_3_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram160_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram161_run (by decide +kernel)

private def box19941_3_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram160_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_3_gram162_run0 : Option (Grid 12) := box19941_3_gram162_run0Rows.map Grid.ofRows
private theorem box19941_3_gram162_run0_eq : (box19941_3_gram160_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_3_gram162_run0 := by decide +kernel

private theorem box19941_3_gram162_run : box19941_3_gram160_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_3_gram162_run0 :=
  box19941_3_gram162_run0_eq

def box19941_3_gram162 : Tree 12 := .close 1 0xb031
private theorem box19941_3_gram162_checked : box19941_3_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram160_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram162_run (by decide +kernel)

def box19941_3_gram160 : Tree 12 := .split 0 0x0 1 11 (146275987800307) box19941_3_gram161 box19941_3_gram162
private theorem box19941_3_gram160_checked : box19941_3_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram159_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram160_run box19941_3_gram160_left_eq box19941_3_gram160_right_eq box19941_3_gram161_checked box19941_3_gram162_checked

private def box19941_3_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram159_right.bind (run row19941Orientation.signs 14 0xb198b19797b4b7a4b9749174b783874174bab7a49784b783874184b0))).map Grid.toRows)
private def box19941_3_gram163_run0 : Option (Grid 12) := box19941_3_gram163_run0Rows.map Grid.ofRows
private theorem box19941_3_gram163_run0_eq : (box19941_3_gram159_right.bind (run row19941Orientation.signs 14 0xb198b19797b4b7a4b9749174b783874174bab7a49784b783874184b0)) = box19941_3_gram163_run0 := by decide +kernel

private theorem box19941_3_gram163_run : box19941_3_gram159_right.bind (run row19941Orientation.signs 14 0xb198b19797b4b7a4b9749174b783874174bab7a49784b783874184b0) = box19941_3_gram163_run0 :=
  box19941_3_gram163_run0_eq

def box19941_3_gram163 : Tree 12 := .close 14 0xb198b19797b4b7a4b9749174b783874174bab7a49784b783874184b0
private theorem box19941_3_gram163_checked : box19941_3_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram159_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram163_run (by decide +kernel)

def box19941_3_gram159 : Tree 12 := .split 5 0xb05174ba81b3b153b731 4 11 (157199288622896) box19941_3_gram160 box19941_3_gram163
private theorem box19941_3_gram159_checked : box19941_3_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram158_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram159_run box19941_3_gram159_left_eq box19941_3_gram159_right_eq box19941_3_gram160_checked box19941_3_gram163_checked

private def box19941_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram158_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_3_gram164_run0 : Option (Grid 12) := box19941_3_gram164_run0Rows.map Grid.ofRows
private theorem box19941_3_gram164_run0_eq : (box19941_3_gram158_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_3_gram164_run0 := by decide +kernel

private theorem box19941_3_gram164_run : box19941_3_gram158_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_3_gram164_run0 :=
  box19941_3_gram164_run0_eq

private def box19941_3_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram164_run0 0 0 1 11 (157199288622896) false).map Grid.toRows)
private def box19941_3_gram164_left : Option (Grid 12) := box19941_3_gram164_leftRows.map Grid.ofRows
private theorem box19941_3_gram164_left_eq : splitChild? row19941Orientation.signs box19941_3_gram164_run0 0 0 1 11 (157199288622896) false = box19941_3_gram164_left := by decide +kernel

private def box19941_3_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram164_run0 0 0 1 11 (157199288622896) true).map Grid.toRows)
private def box19941_3_gram164_right : Option (Grid 12) := box19941_3_gram164_rightRows.map Grid.ofRows
private theorem box19941_3_gram164_right_eq : splitChild? row19941Orientation.signs box19941_3_gram164_run0 0 0 1 11 (157199288622896) true = box19941_3_gram164_right := by decide +kernel

private def box19941_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram164_left.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74184b081b074bab051b721))).map Grid.toRows)
private def box19941_3_gram165_run0 : Option (Grid 12) := box19941_3_gram165_run0Rows.map Grid.ofRows
private theorem box19941_3_gram165_run0_eq : (box19941_3_gram164_left.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74184b081b074bab051b721)) = box19941_3_gram165_run0 := by decide +kernel

private theorem box19941_3_gram165_run : box19941_3_gram164_left.bind (run row19941Orientation.signs 11 0x74bab74174bab74174bab74184b081b074bab051b721) = box19941_3_gram165_run0 :=
  box19941_3_gram165_run0_eq

private def box19941_3_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram165_run0 0 0 4 11 (157199288622896) false).map Grid.toRows)
private def box19941_3_gram165_left : Option (Grid 12) := box19941_3_gram165_leftRows.map Grid.ofRows
private theorem box19941_3_gram165_left_eq : splitChild? row19941Orientation.signs box19941_3_gram165_run0 0 0 4 11 (157199288622896) false = box19941_3_gram165_left := by decide +kernel

private def box19941_3_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram165_run0 0 0 4 11 (157199288622896) true).map Grid.toRows)
private def box19941_3_gram165_right : Option (Grid 12) := box19941_3_gram165_rightRows.map Grid.ofRows
private theorem box19941_3_gram165_right_eq : splitChild? row19941Orientation.signs box19941_3_gram165_run0 0 0 4 11 (157199288622896) true = box19941_3_gram165_right := by decide +kernel

private def box19941_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram165_left.bind (run row19941Orientation.signs 32 0x863186b063b0b680b630632061203210b6a72196b7a48194a674917492b3978386736073615393b263b260b2b671b741874164b074bab6a77084b974a674b6718471b741874074bab741))).map Grid.toRows)
private def box19941_3_gram166_run0 : Option (Grid 12) := box19941_3_gram166_run0Rows.map Grid.ofRows
private theorem box19941_3_gram166_run0_eq : (box19941_3_gram165_left.bind (run row19941Orientation.signs 32 0x863186b063b0b680b630632061203210b6a72196b7a48194a674917492b3978386736073615393b263b260b2b671b741874164b074bab6a77084b974a674b6718471b741874074bab741)) = box19941_3_gram166_run0 := by decide +kernel

private def box19941_3_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram166_run0.bind (run row19941Orientation.signs 5 0x863186b063b0b680b630))).map Grid.toRows)
private def box19941_3_gram166_run32 : Option (Grid 12) := box19941_3_gram166_run32Rows.map Grid.ofRows
private theorem box19941_3_gram166_run32_eq : (box19941_3_gram166_run0.bind (run row19941Orientation.signs 5 0x863186b063b0b680b630)) = box19941_3_gram166_run32 := by decide +kernel

private theorem box19941_3_gram166_run : box19941_3_gram165_left.bind (run row19941Orientation.signs 37 0x863186b063b0b680b630632061203210b6a72196b7a48194a674917492b3978386736073615393b263b260b2b671b741874164b074bab6a77084b974a674b6718471b741874074bab741) = box19941_3_gram166_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x863186b063b0b680b630632061203210b6a72196b7a48194a674917492b3978386736073615393b263b260b2b671b741874164b074bab6a77084b974a674b6718471b741874074bab741 box19941_3_gram166_run0_eq (box19941_3_gram166_run32_eq)

def box19941_3_gram166 : Tree 12 := .close 37 0x863186b063b0b680b630632061203210b6a72196b7a48194a674917492b3978386736073615393b263b260b2b671b741874164b074bab6a77084b974a674b6718471b741874074bab741
private theorem box19941_3_gram166_checked : box19941_3_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram166_run (by decide +kernel)

private def box19941_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram165_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0))).map Grid.toRows)
private def box19941_3_gram167_run0 : Option (Grid 12) := box19941_3_gram167_run0Rows.map Grid.ofRows
private theorem box19941_3_gram167_run0_eq : (box19941_3_gram165_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0)) = box19941_3_gram167_run0 := by decide +kernel

private theorem box19941_3_gram167_run : box19941_3_gram165_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0) = box19941_3_gram167_run0 :=
  box19941_3_gram167_run0_eq

def box19941_3_gram167 : Tree 12 := .close 10 0x81949174978393b2874174bab7a4b974b74184b0
private theorem box19941_3_gram167_checked : box19941_3_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram165_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram167_run (by decide +kernel)

def box19941_3_gram165 : Tree 12 := .split 11 0x74bab74174bab74174bab74184b081b074bab051b721 4 11 (157199288622896) box19941_3_gram166 box19941_3_gram167
private theorem box19941_3_gram165_checked : box19941_3_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram164_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram165_run box19941_3_gram165_left_eq box19941_3_gram165_right_eq box19941_3_gram166_checked box19941_3_gram167_checked

private def box19941_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram164_right.bind (run row19941Orientation.signs 12 0x81b2b0817081821081b2821081b082b3b253b351b051b731))).map Grid.toRows)
private def box19941_3_gram168_run0 : Option (Grid 12) := box19941_3_gram168_run0Rows.map Grid.ofRows
private theorem box19941_3_gram168_run0_eq : (box19941_3_gram164_right.bind (run row19941Orientation.signs 12 0x81b2b0817081821081b2821081b082b3b253b351b051b731)) = box19941_3_gram168_run0 := by decide +kernel

private theorem box19941_3_gram168_run : box19941_3_gram164_right.bind (run row19941Orientation.signs 12 0x81b2b0817081821081b2821081b082b3b253b351b051b731) = box19941_3_gram168_run0 :=
  box19941_3_gram168_run0_eq

private def box19941_3_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram168_run0 0 0 4 11 (157199288622896) false).map Grid.toRows)
private def box19941_3_gram168_left : Option (Grid 12) := box19941_3_gram168_leftRows.map Grid.ofRows
private theorem box19941_3_gram168_left_eq : splitChild? row19941Orientation.signs box19941_3_gram168_run0 0 0 4 11 (157199288622896) false = box19941_3_gram168_left := by decide +kernel

private def box19941_3_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram168_run0 0 0 4 11 (157199288622896) true).map Grid.toRows)
private def box19941_3_gram168_right : Option (Grid 12) := box19941_3_gram168_rightRows.map Grid.ofRows
private theorem box19941_3_gram168_right_eq : splitChild? row19941Orientation.signs box19941_3_gram168_run0 0 0 4 11 (157199288622896) true = box19941_3_gram168_right := by decide +kernel

private def box19941_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram168_left.bind (run row19941Orientation.signs 6 0xa3b7b730b3414351a5b454b1))).map Grid.toRows)
private def box19941_3_gram169_run0 : Option (Grid 12) := box19941_3_gram169_run0Rows.map Grid.ofRows
private theorem box19941_3_gram169_run0_eq : (box19941_3_gram168_left.bind (run row19941Orientation.signs 6 0xa3b7b730b3414351a5b454b1)) = box19941_3_gram169_run0 := by decide +kernel

private theorem box19941_3_gram169_run : box19941_3_gram168_left.bind (run row19941Orientation.signs 6 0xa3b7b730b3414351a5b454b1) = box19941_3_gram169_run0 :=
  box19941_3_gram169_run0_eq

private def box19941_3_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram169_run0 0 0 3 11 (-42266158993753) false).map Grid.toRows)
private def box19941_3_gram169_left : Option (Grid 12) := box19941_3_gram169_leftRows.map Grid.ofRows
private theorem box19941_3_gram169_left_eq : splitChild? row19941Orientation.signs box19941_3_gram169_run0 0 0 3 11 (-42266158993753) false = box19941_3_gram169_left := by decide +kernel

private def box19941_3_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram169_run0 0 0 3 11 (-42266158993753) true).map Grid.toRows)
private def box19941_3_gram169_right : Option (Grid 12) := box19941_3_gram169_rightRows.map Grid.ofRows
private theorem box19941_3_gram169_right_eq : splitChild? row19941Orientation.signs box19941_3_gram169_run0 0 0 3 11 (-42266158993753) true = box19941_3_gram169_right := by decide +kernel

private def box19941_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram169_left.bind (run row19941Orientation.signs 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731))).map Grid.toRows)
private def box19941_3_gram170_run0 : Option (Grid 12) := box19941_3_gram170_run0Rows.map Grid.ofRows
private theorem box19941_3_gram170_run0_eq : (box19941_3_gram169_left.bind (run row19941Orientation.signs 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731)) = box19941_3_gram170_run0 := by decide +kernel

private theorem box19941_3_gram170_run : box19941_3_gram169_left.bind (run row19941Orientation.signs 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731) = box19941_3_gram170_run0 :=
  box19941_3_gram170_run0_eq

def box19941_3_gram170 : Tree 12 := .close 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731
private theorem box19941_3_gram170_checked : box19941_3_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram169_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram170_run (by decide +kernel)

private def box19941_3_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram169_right.bind (run row19941Orientation.signs 12 0x206363b260b2b682867187b382b381b3b683b083b253b730))).map Grid.toRows)
private def box19941_3_gram171_run0 : Option (Grid 12) := box19941_3_gram171_run0Rows.map Grid.ofRows
private theorem box19941_3_gram171_run0_eq : (box19941_3_gram169_right.bind (run row19941Orientation.signs 12 0x206363b260b2b682867187b382b381b3b683b083b253b730)) = box19941_3_gram171_run0 := by decide +kernel

private theorem box19941_3_gram171_run : box19941_3_gram169_right.bind (run row19941Orientation.signs 12 0x206363b260b2b682867187b382b381b3b683b083b253b730) = box19941_3_gram171_run0 :=
  box19941_3_gram171_run0_eq

def box19941_3_gram171 : Tree 12 := .close 12 0x206363b260b2b682867187b382b381b3b683b083b253b730
private theorem box19941_3_gram171_checked : box19941_3_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram169_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram171_run (by decide +kernel)

def box19941_3_gram169 : Tree 12 := .split 6 0xa3b7b730b3414351a5b454b1 3 11 (-42266158993753) box19941_3_gram170 box19941_3_gram171
private theorem box19941_3_gram169_checked : box19941_3_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram168_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram169_run box19941_3_gram169_left_eq box19941_3_gram169_right_eq box19941_3_gram170_checked box19941_3_gram171_checked

private def box19941_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram168_right.bind (run row19941Orientation.signs 30 0xb798b7a4b9747481b741874174bab7a481747481874184b0b73074bab7a4708474814081b741874184b074bab7a47481408184b0874074ba408184b0))).map Grid.toRows)
private def box19941_3_gram172_run0 : Option (Grid 12) := box19941_3_gram172_run0Rows.map Grid.ofRows
private theorem box19941_3_gram172_run0_eq : (box19941_3_gram168_right.bind (run row19941Orientation.signs 30 0xb798b7a4b9747481b741874174bab7a481747481874184b0b73074bab7a4708474814081b741874184b074bab7a47481408184b0874074ba408184b0)) = box19941_3_gram172_run0 := by decide +kernel

private theorem box19941_3_gram172_run : box19941_3_gram168_right.bind (run row19941Orientation.signs 30 0xb798b7a4b9747481b741874174bab7a481747481874184b0b73074bab7a4708474814081b741874184b074bab7a47481408184b0874074ba408184b0) = box19941_3_gram172_run0 :=
  box19941_3_gram172_run0_eq

def box19941_3_gram172 : Tree 12 := .close 30 0xb798b7a4b9747481b741874174bab7a481747481874184b0b73074bab7a4708474814081b741874184b074bab7a47481408184b0874074ba408184b0
private theorem box19941_3_gram172_checked : box19941_3_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram168_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram172_run (by decide +kernel)

def box19941_3_gram168 : Tree 12 := .split 12 0x81b2b0817081821081b2821081b082b3b253b351b051b731 4 11 (157199288622896) box19941_3_gram169 box19941_3_gram172
private theorem box19941_3_gram168_checked : box19941_3_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram164_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram168_run box19941_3_gram168_left_eq box19941_3_gram168_right_eq box19941_3_gram169_checked box19941_3_gram172_checked

def box19941_3_gram164 : Tree 12 := .split 2 0xb083b253 1 11 (157199288622896) box19941_3_gram165 box19941_3_gram168
private theorem box19941_3_gram164_checked : box19941_3_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram158_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram164_run box19941_3_gram164_left_eq box19941_3_gram164_right_eq box19941_3_gram165_checked box19941_3_gram168_checked

def box19941_3_gram158 : Tree 12 := .split 0 0x0 3 11 (-81471964010510) box19941_3_gram159 box19941_3_gram164
private theorem box19941_3_gram158_checked : box19941_3_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram132_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram158_run box19941_3_gram158_left_eq box19941_3_gram158_right_eq box19941_3_gram159_checked box19941_3_gram164_checked

def box19941_3_gram132 : Tree 12 := .split 15 0x612065328230632032107253605250212130321021536032b35121303210 4 11 (109871822293413) box19941_3_gram133 box19941_3_gram158
theorem box19941_3_gram132_checked : box19941_3_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram132_run box19941_3_gram132_left_eq box19941_3_gram132_right_eq box19941_3_gram133_checked box19941_3_gram158_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
