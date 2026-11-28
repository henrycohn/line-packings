module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box13.Bounds

/-! # Gram checks for row 12077 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_13_gram46_run : box12077_13_gram20_right.bind (run row12077Orientation.signs 0 0x0) = box12077_13_gram20_right :=
  run_from_zero row12077Orientation.signs 0 box12077_13_gram20_right

private def box12077_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram20_right 0 0 10 11 (-186300274118918) false).map Grid.toRows)
private def box12077_13_gram46_left : Option (Grid 12) := box12077_13_gram46_leftRows.map Grid.ofRows
private theorem box12077_13_gram46_left_eq : splitChild? row12077Orientation.signs box12077_13_gram20_right 0 0 10 11 (-186300274118918) false = box12077_13_gram46_left := by decide +kernel

private def box12077_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram20_right 0 0 10 11 (-186300274118918) true).map Grid.toRows)
private def box12077_13_gram46_right : Option (Grid 12) := box12077_13_gram46_rightRows.map Grid.ofRows
private theorem box12077_13_gram46_right_eq : splitChild? row12077Orientation.signs box12077_13_gram20_right 0 0 10 11 (-186300274118918) true = box12077_13_gram46_right := by decide +kernel

private theorem box12077_13_gram47_run : box12077_13_gram46_left.bind (run row12077Orientation.signs 0 0x0) = box12077_13_gram46_left :=
  run_from_zero row12077Orientation.signs 0 box12077_13_gram46_left

private def box12077_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram46_left 0 0 8 10 (-49564264991084) false).map Grid.toRows)
private def box12077_13_gram47_left : Option (Grid 12) := box12077_13_gram47_leftRows.map Grid.ofRows
private theorem box12077_13_gram47_left_eq : splitChild? row12077Orientation.signs box12077_13_gram46_left 0 0 8 10 (-49564264991084) false = box12077_13_gram47_left := by decide +kernel

private def box12077_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram46_left 0 0 8 10 (-49564264991084) true).map Grid.toRows)
private def box12077_13_gram47_right : Option (Grid 12) := box12077_13_gram47_rightRows.map Grid.ofRows
private theorem box12077_13_gram47_right_eq : splitChild? row12077Orientation.signs box12077_13_gram46_left 0 0 8 10 (-49564264991084) true = box12077_13_gram47_right := by decide +kernel

private def box12077_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram47_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_13_gram48_run0 : Option (Grid 12) := box12077_13_gram48_run0Rows.map Grid.ofRows
private theorem box12077_13_gram48_run0_eq : (box12077_13_gram47_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_13_gram48_run0 := by decide +kernel

private theorem box12077_13_gram48_run : box12077_13_gram47_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_13_gram48_run0 :=
  box12077_13_gram48_run0_eq

private def box12077_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram48_run0 0 0 10 11 (-197630129977246) false).map Grid.toRows)
private def box12077_13_gram48_left : Option (Grid 12) := box12077_13_gram48_leftRows.map Grid.ofRows
private theorem box12077_13_gram48_left_eq : splitChild? row12077Orientation.signs box12077_13_gram48_run0 0 0 10 11 (-197630129977246) false = box12077_13_gram48_left := by decide +kernel

private def box12077_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram48_run0 0 0 10 11 (-197630129977246) true).map Grid.toRows)
private def box12077_13_gram48_right : Option (Grid 12) := box12077_13_gram48_rightRows.map Grid.ofRows
private theorem box12077_13_gram48_right_eq : splitChild? row12077Orientation.signs box12077_13_gram48_run0 0 0 10 11 (-197630129977246) true = box12077_13_gram48_right := by decide +kernel

private def box12077_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram48_left.bind (run row12077Orientation.signs 3 0x91a4a9b8a9b7))).map Grid.toRows)
private def box12077_13_gram49_run0 : Option (Grid 12) := box12077_13_gram49_run0Rows.map Grid.ofRows
private theorem box12077_13_gram49_run0_eq : (box12077_13_gram48_left.bind (run row12077Orientation.signs 3 0x91a4a9b8a9b7)) = box12077_13_gram49_run0 := by decide +kernel

private theorem box12077_13_gram49_run : box12077_13_gram48_left.bind (run row12077Orientation.signs 3 0x91a4a9b8a9b7) = box12077_13_gram49_run0 :=
  box12077_13_gram49_run0_eq

private def box12077_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram49_run0 0 0 8 10 (-60505251435462) false).map Grid.toRows)
private def box12077_13_gram49_left : Option (Grid 12) := box12077_13_gram49_leftRows.map Grid.ofRows
private theorem box12077_13_gram49_left_eq : splitChild? row12077Orientation.signs box12077_13_gram49_run0 0 0 8 10 (-60505251435462) false = box12077_13_gram49_left := by decide +kernel

private def box12077_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram49_run0 0 0 8 10 (-60505251435462) true).map Grid.toRows)
private def box12077_13_gram49_right : Option (Grid 12) := box12077_13_gram49_rightRows.map Grid.ofRows
private theorem box12077_13_gram49_right_eq : splitChild? row12077Orientation.signs box12077_13_gram49_run0 0 0 8 10 (-60505251435462) true = box12077_13_gram49_right := by decide +kernel

private def box12077_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram49_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_13_gram50_run0 : Option (Grid 12) := box12077_13_gram50_run0Rows.map Grid.ofRows
private theorem box12077_13_gram50_run0_eq : (box12077_13_gram49_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8)) = box12077_13_gram50_run0 := by decide +kernel

private theorem box12077_13_gram50_run : box12077_13_gram49_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8) = box12077_13_gram50_run0 :=
  box12077_13_gram50_run0_eq

def box12077_13_gram50 : Tree 12 := .close 9 0x312021977295917497ba74bab4a9a9b875a8
private theorem box12077_13_gram50_checked : box12077_13_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram50_run (by decide +kernel)

private def box12077_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram49_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_13_gram51_run0 : Option (Grid 12) := box12077_13_gram51_run0Rows.map Grid.ofRows
private theorem box12077_13_gram51_run0_eq : (box12077_13_gram49_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8)) = box12077_13_gram51_run0 := by decide +kernel

private theorem box12077_13_gram51_run : box12077_13_gram49_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8) = box12077_13_gram51_run0 :=
  box12077_13_gram51_run0_eq

def box12077_13_gram51 : Tree 12 := .close 9 0x312021977295917497ba74bab4a9a9b875a8
private theorem box12077_13_gram51_checked : box12077_13_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram51_run (by decide +kernel)

def box12077_13_gram49 : Tree 12 := .split 3 0x91a4a9b8a9b7 8 10 (-60505251435462) box12077_13_gram50 box12077_13_gram51
private theorem box12077_13_gram49_checked : box12077_13_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram49_run box12077_13_gram49_left_eq box12077_13_gram49_right_eq box12077_13_gram50_checked box12077_13_gram51_checked

private def box12077_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram48_right.bind (run row12077Orientation.signs 8 0x7295a6b875a891a497ba87baa6b9a9b8))).map Grid.toRows)
private def box12077_13_gram52_run0 : Option (Grid 12) := box12077_13_gram52_run0Rows.map Grid.ofRows
private theorem box12077_13_gram52_run0_eq : (box12077_13_gram48_right.bind (run row12077Orientation.signs 8 0x7295a6b875a891a497ba87baa6b9a9b8)) = box12077_13_gram52_run0 := by decide +kernel

private theorem box12077_13_gram52_run : box12077_13_gram48_right.bind (run row12077Orientation.signs 8 0x7295a6b875a891a497ba87baa6b9a9b8) = box12077_13_gram52_run0 :=
  box12077_13_gram52_run0_eq

private def box12077_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram52_run0 0 0 8 10 (-60505251435462) false).map Grid.toRows)
private def box12077_13_gram52_left : Option (Grid 12) := box12077_13_gram52_leftRows.map Grid.ofRows
private theorem box12077_13_gram52_left_eq : splitChild? row12077Orientation.signs box12077_13_gram52_run0 0 0 8 10 (-60505251435462) false = box12077_13_gram52_left := by decide +kernel

private def box12077_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram52_run0 0 0 8 10 (-60505251435462) true).map Grid.toRows)
private def box12077_13_gram52_right : Option (Grid 12) := box12077_13_gram52_rightRows.map Grid.ofRows
private theorem box12077_13_gram52_right_eq : splitChild? row12077Orientation.signs box12077_13_gram52_run0 0 0 8 10 (-60505251435462) true = box12077_13_gram52_right := by decide +kernel

private def box12077_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram52_left.bind (run row12077Orientation.signs 14 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b876a8))).map Grid.toRows)
private def box12077_13_gram53_run0 : Option (Grid 12) := box12077_13_gram53_run0Rows.map Grid.ofRows
private theorem box12077_13_gram53_run0_eq : (box12077_13_gram52_left.bind (run row12077Orientation.signs 14 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b876a8)) = box12077_13_gram53_run0 := by decide +kernel

private theorem box12077_13_gram53_run : box12077_13_gram52_left.bind (run row12077Orientation.signs 14 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b876a8) = box12077_13_gram53_run0 :=
  box12077_13_gram53_run0_eq

def box12077_13_gram53 : Tree 12 := .close 14 0x61a76197a19661a4a19461949174917297ba74ba64b9b4a9a9b876a8
private theorem box12077_13_gram53_checked : box12077_13_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram53_run (by decide +kernel)

private def box12077_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram52_right.bind (run row12077Orientation.signs 12 0x61a76197a19461949174917297ba74bab4a9a9b8a6b876a8))).map Grid.toRows)
private def box12077_13_gram54_run0 : Option (Grid 12) := box12077_13_gram54_run0Rows.map Grid.ofRows
private theorem box12077_13_gram54_run0_eq : (box12077_13_gram52_right.bind (run row12077Orientation.signs 12 0x61a76197a19461949174917297ba74bab4a9a9b8a6b876a8)) = box12077_13_gram54_run0 := by decide +kernel

private theorem box12077_13_gram54_run : box12077_13_gram52_right.bind (run row12077Orientation.signs 12 0x61a76197a19461949174917297ba74bab4a9a9b8a6b876a8) = box12077_13_gram54_run0 :=
  box12077_13_gram54_run0_eq

def box12077_13_gram54 : Tree 12 := .close 12 0x61a76197a19461949174917297ba74bab4a9a9b8a6b876a8
private theorem box12077_13_gram54_checked : box12077_13_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram54_run (by decide +kernel)

def box12077_13_gram52 : Tree 12 := .split 8 0x7295a6b875a891a497ba87baa6b9a9b8 8 10 (-60505251435462) box12077_13_gram53 box12077_13_gram54
private theorem box12077_13_gram52_checked : box12077_13_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram52_run box12077_13_gram52_left_eq box12077_13_gram52_right_eq box12077_13_gram53_checked box12077_13_gram54_checked

def box12077_13_gram48 : Tree 12 := .split 3 0xa9b797b887ba 10 11 (-197630129977246) box12077_13_gram49 box12077_13_gram52
private theorem box12077_13_gram48_checked : box12077_13_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram48_run box12077_13_gram48_left_eq box12077_13_gram48_right_eq box12077_13_gram49_checked box12077_13_gram52_checked

private def box12077_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram47_right.bind (run row12077Orientation.signs 4 0xa9b797b875a887ba))).map Grid.toRows)
private def box12077_13_gram55_run0 : Option (Grid 12) := box12077_13_gram55_run0Rows.map Grid.ofRows
private theorem box12077_13_gram55_run0_eq : (box12077_13_gram47_right.bind (run row12077Orientation.signs 4 0xa9b797b875a887ba)) = box12077_13_gram55_run0 := by decide +kernel

private theorem box12077_13_gram55_run : box12077_13_gram47_right.bind (run row12077Orientation.signs 4 0xa9b797b875a887ba) = box12077_13_gram55_run0 :=
  box12077_13_gram55_run0_eq

private def box12077_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram55_run0 0 0 10 11 (-197630129977246) false).map Grid.toRows)
private def box12077_13_gram55_left : Option (Grid 12) := box12077_13_gram55_leftRows.map Grid.ofRows
private theorem box12077_13_gram55_left_eq : splitChild? row12077Orientation.signs box12077_13_gram55_run0 0 0 10 11 (-197630129977246) false = box12077_13_gram55_left := by decide +kernel

private def box12077_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram55_run0 0 0 10 11 (-197630129977246) true).map Grid.toRows)
private def box12077_13_gram55_right : Option (Grid 12) := box12077_13_gram55_rightRows.map Grid.ofRows
private theorem box12077_13_gram55_right_eq : splitChild? row12077Orientation.signs box12077_13_gram55_run0 0 0 10 11 (-197630129977246) true = box12077_13_gram55_right := by decide +kernel

private def box12077_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram55_left.bind (run row12077Orientation.signs 23 0x719661949174617461a791a4a194917297ba74baa6b9b4a9a9b8a9b7b4a7729574ba97b876b875a8b4a787ba74ba))).map Grid.toRows)
private def box12077_13_gram56_run0 : Option (Grid 12) := box12077_13_gram56_run0Rows.map Grid.ofRows
private theorem box12077_13_gram56_run0_eq : (box12077_13_gram55_left.bind (run row12077Orientation.signs 23 0x719661949174617461a791a4a194917297ba74baa6b9b4a9a9b8a9b7b4a7729574ba97b876b875a8b4a787ba74ba)) = box12077_13_gram56_run0 := by decide +kernel

private theorem box12077_13_gram56_run : box12077_13_gram55_left.bind (run row12077Orientation.signs 23 0x719661949174617461a791a4a194917297ba74baa6b9b4a9a9b8a9b7b4a7729574ba97b876b875a8b4a787ba74ba) = box12077_13_gram56_run0 :=
  box12077_13_gram56_run0_eq

def box12077_13_gram56 : Tree 12 := .close 23 0x719661949174617461a791a4a194917297ba74baa6b9b4a9a9b8a9b7b4a7729574ba97b876b875a8b4a787ba74ba
private theorem box12077_13_gram56_checked : box12077_13_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram56_run (by decide +kernel)

private def box12077_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram55_right.bind (run row12077Orientation.signs 18 0x61a76197a1946194917491722130321074ba76a82197729591a497ba87baa6b9b4a9a9b8))).map Grid.toRows)
private def box12077_13_gram57_run0 : Option (Grid 12) := box12077_13_gram57_run0Rows.map Grid.ofRows
private theorem box12077_13_gram57_run0_eq : (box12077_13_gram55_right.bind (run row12077Orientation.signs 18 0x61a76197a1946194917491722130321074ba76a82197729591a497ba87baa6b9b4a9a9b8)) = box12077_13_gram57_run0 := by decide +kernel

private theorem box12077_13_gram57_run : box12077_13_gram55_right.bind (run row12077Orientation.signs 18 0x61a76197a1946194917491722130321074ba76a82197729591a497ba87baa6b9b4a9a9b8) = box12077_13_gram57_run0 :=
  box12077_13_gram57_run0_eq

def box12077_13_gram57 : Tree 12 := .close 18 0x61a76197a1946194917491722130321074ba76a82197729591a497ba87baa6b9b4a9a9b8
private theorem box12077_13_gram57_checked : box12077_13_gram57.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram57_run (by decide +kernel)

def box12077_13_gram55 : Tree 12 := .split 4 0xa9b797b875a887ba 10 11 (-197630129977246) box12077_13_gram56 box12077_13_gram57
private theorem box12077_13_gram55_checked : box12077_13_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram55_run box12077_13_gram55_left_eq box12077_13_gram55_right_eq box12077_13_gram56_checked box12077_13_gram57_checked

def box12077_13_gram47 : Tree 12 := .split 0 0x0 8 10 (-49564264991084) box12077_13_gram48 box12077_13_gram55
private theorem box12077_13_gram47_checked : box12077_13_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram47_run box12077_13_gram47_left_eq box12077_13_gram47_right_eq box12077_13_gram48_checked box12077_13_gram55_checked

private def box12077_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram46_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_13_gram58_run0 : Option (Grid 12) := box12077_13_gram58_run0Rows.map Grid.ofRows
private theorem box12077_13_gram58_run0_eq : (box12077_13_gram46_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_13_gram58_run0 := by decide +kernel

private theorem box12077_13_gram58_run : box12077_13_gram46_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_13_gram58_run0 :=
  box12077_13_gram58_run0_eq

private def box12077_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram58_run0 0 0 8 10 (-49564264991084) false).map Grid.toRows)
private def box12077_13_gram58_left : Option (Grid 12) := box12077_13_gram58_leftRows.map Grid.ofRows
private theorem box12077_13_gram58_left_eq : splitChild? row12077Orientation.signs box12077_13_gram58_run0 0 0 8 10 (-49564264991084) false = box12077_13_gram58_left := by decide +kernel

private def box12077_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram58_run0 0 0 8 10 (-49564264991084) true).map Grid.toRows)
private def box12077_13_gram58_right : Option (Grid 12) := box12077_13_gram58_rightRows.map Grid.ofRows
private theorem box12077_13_gram58_right_eq : splitChild? row12077Orientation.signs box12077_13_gram58_run0 0 0 8 10 (-49564264991084) true = box12077_13_gram58_right := by decide +kernel

private def box12077_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram58_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_13_gram59_run0 : Option (Grid 12) := box12077_13_gram59_run0Rows.map Grid.ofRows
private theorem box12077_13_gram59_run0_eq : (box12077_13_gram58_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_13_gram59_run0 := by decide +kernel

private theorem box12077_13_gram59_run : box12077_13_gram58_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_13_gram59_run0 :=
  box12077_13_gram59_run0_eq

private def box12077_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram59_run0 0 0 10 11 (-174970418260590) false).map Grid.toRows)
private def box12077_13_gram59_left : Option (Grid 12) := box12077_13_gram59_leftRows.map Grid.ofRows
private theorem box12077_13_gram59_left_eq : splitChild? row12077Orientation.signs box12077_13_gram59_run0 0 0 10 11 (-174970418260590) false = box12077_13_gram59_left := by decide +kernel

private def box12077_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram59_run0 0 0 10 11 (-174970418260590) true).map Grid.toRows)
private def box12077_13_gram59_right : Option (Grid 12) := box12077_13_gram59_rightRows.map Grid.ofRows
private theorem box12077_13_gram59_right_eq : splitChild? row12077Orientation.signs box12077_13_gram59_run0 0 0 10 11 (-174970418260590) true = box12077_13_gram59_right := by decide +kernel

private def box12077_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram59_left.bind (run row12077Orientation.signs 25 0x7194974191a7a19471949172723072957064403195b8b5a8b5a743a676a875a863a8a38791a497ba87ba74bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_13_gram60_run0 : Option (Grid 12) := box12077_13_gram60_run0Rows.map Grid.ofRows
private theorem box12077_13_gram60_run0_eq : (box12077_13_gram59_left.bind (run row12077Orientation.signs 25 0x7194974191a7a19471949172723072957064403195b8b5a8b5a743a676a875a863a8a38791a497ba87ba74bab4a9a9b8a6b8)) = box12077_13_gram60_run0 := by decide +kernel

private theorem box12077_13_gram60_run : box12077_13_gram59_left.bind (run row12077Orientation.signs 25 0x7194974191a7a19471949172723072957064403195b8b5a8b5a743a676a875a863a8a38791a497ba87ba74bab4a9a9b8a6b8) = box12077_13_gram60_run0 :=
  box12077_13_gram60_run0_eq

def box12077_13_gram60 : Tree 12 := .close 25 0x7194974191a7a19471949172723072957064403195b8b5a8b5a743a676a875a863a8a38791a497ba87ba74bab4a9a9b8a6b8
private theorem box12077_13_gram60_checked : box12077_13_gram60.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram60_run (by decide +kernel)

private def box12077_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram59_right.bind (run row12077Orientation.signs 32 0xb1a9a1b891b8b1a791a7b1a681a6b1a4a1947194617491727230613063a860a8a0b7a376b0847064403143a6729576a875a863a8a38791a497ba87ba74ba84b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_13_gram61_run0 : Option (Grid 12) := box12077_13_gram61_run0Rows.map Grid.ofRows
private theorem box12077_13_gram61_run0_eq : (box12077_13_gram59_right.bind (run row12077Orientation.signs 32 0xb1a9a1b891b8b1a791a7b1a681a6b1a4a1947194617491727230613063a860a8a0b7a376b0847064403143a6729576a875a863a8a38791a497ba87ba74ba84b9b4a9a9b8a6b8)) = box12077_13_gram61_run0 := by decide +kernel

private def box12077_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram61_run0.bind (run row12077Orientation.signs 3 0xb1a9a1b891b8))).map Grid.toRows)
private def box12077_13_gram61_run32 : Option (Grid 12) := box12077_13_gram61_run32Rows.map Grid.ofRows
private theorem box12077_13_gram61_run32_eq : (box12077_13_gram61_run0.bind (run row12077Orientation.signs 3 0xb1a9a1b891b8)) = box12077_13_gram61_run32 := by decide +kernel

private theorem box12077_13_gram61_run : box12077_13_gram59_right.bind (run row12077Orientation.signs 35 0xb1a9a1b891b8b1a791a7b1a681a6b1a4a1947194617491727230613063a860a8a0b7a376b0847064403143a6729576a875a863a8a38791a497ba87ba74ba84b9b4a9a9b8a6b8) = box12077_13_gram61_run32 :=
  run_from_eq row12077Orientation.signs 32 3 0xb1a9a1b891b8b1a791a7b1a681a6b1a4a1947194617491727230613063a860a8a0b7a376b0847064403143a6729576a875a863a8a38791a497ba87ba74ba84b9b4a9a9b8a6b8 box12077_13_gram61_run0_eq (box12077_13_gram61_run32_eq)

def box12077_13_gram61 : Tree 12 := .close 35 0xb1a9a1b891b8b1a791a7b1a681a6b1a4a1947194617491727230613063a860a8a0b7a376b0847064403143a6729576a875a863a8a38791a497ba87ba74ba84b9b4a9a9b8a6b8
private theorem box12077_13_gram61_checked : box12077_13_gram61.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram61_run (by decide +kernel)

def box12077_13_gram59 : Tree 12 := .split 2 0xa6b9a9b8 10 11 (-174970418260590) box12077_13_gram60 box12077_13_gram61
private theorem box12077_13_gram59_checked : box12077_13_gram59.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box12077_13_gram59_run box12077_13_gram59_left_eq box12077_13_gram59_right_eq box12077_13_gram60_checked box12077_13_gram61_checked

private def box12077_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram58_right.bind (run row12077Orientation.signs 11 0x729591a4b173a9b897b875a8b3a7a387a98687baa6b8))).map Grid.toRows)
private def box12077_13_gram62_run0 : Option (Grid 12) := box12077_13_gram62_run0Rows.map Grid.ofRows
private theorem box12077_13_gram62_run0_eq : (box12077_13_gram58_right.bind (run row12077Orientation.signs 11 0x729591a4b173a9b897b875a8b3a7a387a98687baa6b8)) = box12077_13_gram62_run0 := by decide +kernel

private theorem box12077_13_gram62_run : box12077_13_gram58_right.bind (run row12077Orientation.signs 11 0x729591a4b173a9b897b875a8b3a7a387a98687baa6b8) = box12077_13_gram62_run0 :=
  box12077_13_gram62_run0_eq

private def box12077_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram62_run0 0 0 10 11 (-174970418260590) false).map Grid.toRows)
private def box12077_13_gram62_left : Option (Grid 12) := box12077_13_gram62_leftRows.map Grid.ofRows
private theorem box12077_13_gram62_left_eq : splitChild? row12077Orientation.signs box12077_13_gram62_run0 0 0 10 11 (-174970418260590) false = box12077_13_gram62_left := by decide +kernel

private def box12077_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_13_gram62_run0 0 0 10 11 (-174970418260590) true).map Grid.toRows)
private def box12077_13_gram62_right : Option (Grid 12) := box12077_13_gram62_rightRows.map Grid.ofRows
private theorem box12077_13_gram62_right_eq : splitChild? row12077Orientation.signs box12077_13_gram62_run0 0 0 10 11 (-174970418260590) true = box12077_13_gram62_right := by decide +kernel

private def box12077_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram62_left.bind (run row12077Orientation.signs 8 0x31202197917497ba74bab4a9a9b8b4a6))).map Grid.toRows)
private def box12077_13_gram63_run0 : Option (Grid 12) := box12077_13_gram63_run0Rows.map Grid.ofRows
private theorem box12077_13_gram63_run0_eq : (box12077_13_gram62_left.bind (run row12077Orientation.signs 8 0x31202197917497ba74bab4a9a9b8b4a6)) = box12077_13_gram63_run0 := by decide +kernel

private theorem box12077_13_gram63_run : box12077_13_gram62_left.bind (run row12077Orientation.signs 8 0x31202197917497ba74bab4a9a9b8b4a6) = box12077_13_gram63_run0 :=
  box12077_13_gram63_run0_eq

def box12077_13_gram63 : Tree 12 := .close 8 0x31202197917497ba74bab4a9a9b8b4a6
private theorem box12077_13_gram63_checked : box12077_13_gram63.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box12077_13_gram63_run (by decide +kernel)

private def box12077_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_13_gram62_right.bind (run row12077Orientation.signs 19 0x61a4619491746174613074ba76a863a8a1b7a387b1a491a4a194917297ba87bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_13_gram64_run0 : Option (Grid 12) := box12077_13_gram64_run0Rows.map Grid.ofRows
private theorem box12077_13_gram64_run0_eq : (box12077_13_gram62_right.bind (run row12077Orientation.signs 19 0x61a4619491746174613074ba76a863a8a1b7a387b1a491a4a194917297ba87bab4a9a9b8a6b8)) = box12077_13_gram64_run0 := by decide +kernel

private theorem box12077_13_gram64_run : box12077_13_gram62_right.bind (run row12077Orientation.signs 19 0x61a4619491746174613074ba76a863a8a1b7a387b1a491a4a194917297ba87bab4a9a9b8a6b8) = box12077_13_gram64_run0 :=
  box12077_13_gram64_run0_eq

def box12077_13_gram64 : Tree 12 := .close 19 0x61a4619491746174613074ba76a863a8a1b7a387b1a491a4a194917297ba87bab4a9a9b8a6b8
private theorem box12077_13_gram64_checked : box12077_13_gram64.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box12077_13_gram64_run (by decide +kernel)

def box12077_13_gram62 : Tree 12 := .split 11 0x729591a4b173a9b897b875a8b3a7a387a98687baa6b8 10 11 (-174970418260590) box12077_13_gram63 box12077_13_gram64
private theorem box12077_13_gram62_checked : box12077_13_gram62.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram62_run box12077_13_gram62_left_eq box12077_13_gram62_right_eq box12077_13_gram63_checked box12077_13_gram64_checked

def box12077_13_gram58 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-49564264991084) box12077_13_gram59 box12077_13_gram62
private theorem box12077_13_gram58_checked : box12077_13_gram58.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram58_run box12077_13_gram58_left_eq box12077_13_gram58_right_eq box12077_13_gram59_checked box12077_13_gram62_checked

def box12077_13_gram46 : Tree 12 := .split 0 0x0 10 11 (-186300274118918) box12077_13_gram47 box12077_13_gram58
theorem box12077_13_gram46_checked : box12077_13_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box12077_13_gram46_run box12077_13_gram46_left_eq box12077_13_gram46_right_eq box12077_13_gram47_checked box12077_13_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
