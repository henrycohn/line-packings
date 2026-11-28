module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12313_5_start : Option (Grid 12) := box12313_5_startRows.map Grid.ofRows
private theorem box12313_5_start_eq : (some (angleStart row12313Pattern row12313Cuts (205635062673177, 206004498580110))) = box12313_5_start := by decide +kernel

private def box12313_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_start.bind (run row12313Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box12313_5_gram0_run0 : Option (Grid 12) := box12313_5_gram0_run0Rows.map Grid.ofRows
private theorem box12313_5_gram0_run0_eq : (box12313_5_start.bind (run row12313Orientation.signs 3 0x321021303210)) = box12313_5_gram0_run0 := by decide +kernel

private theorem box12313_5_gram0_run : box12313_5_start.bind (run row12313Orientation.signs 3 0x321021303210) = box12313_5_gram0_run0 :=
  box12313_5_gram0_run0_eq

private def box12313_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram0_run0 0 0 6 11 (-112494026408898) false).map Grid.toRows)
private def box12313_5_gram0_left : Option (Grid 12) := box12313_5_gram0_leftRows.map Grid.ofRows
private theorem box12313_5_gram0_left_eq : splitChild? row12313Orientation.signs box12313_5_gram0_run0 0 0 6 11 (-112494026408898) false = box12313_5_gram0_left := by decide +kernel

private def box12313_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram0_run0 0 0 6 11 (-112494026408898) true).map Grid.toRows)
private def box12313_5_gram0_right : Option (Grid 12) := box12313_5_gram0_rightRows.map Grid.ofRows
private theorem box12313_5_gram0_right_eq : splitChild? row12313Orientation.signs box12313_5_gram0_run0 0 0 6 11 (-112494026408898) true = box12313_5_gram0_right := by decide +kernel

private def box12313_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram0_left.bind (run row12313Orientation.signs 16 0x829563b792b6b682829592b6b68282959265617364ba65b863b785b682b6b386))).map Grid.toRows)
private def box12313_5_gram1_run0 : Option (Grid 12) := box12313_5_gram1_run0Rows.map Grid.ofRows
private theorem box12313_5_gram1_run0_eq : (box12313_5_gram0_left.bind (run row12313Orientation.signs 16 0x829563b792b6b682829592b6b68282959265617364ba65b863b785b682b6b386)) = box12313_5_gram1_run0 := by decide +kernel

private theorem box12313_5_gram1_run : box12313_5_gram0_left.bind (run row12313Orientation.signs 16 0x829563b792b6b682829592b6b68282959265617364ba65b863b785b682b6b386) = box12313_5_gram1_run0 :=
  box12313_5_gram1_run0_eq

private def box12313_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram1_run0 0 0 9 11 (-81667850810513) false).map Grid.toRows)
private def box12313_5_gram1_left : Option (Grid 12) := box12313_5_gram1_leftRows.map Grid.ofRows
private theorem box12313_5_gram1_left_eq : splitChild? row12313Orientation.signs box12313_5_gram1_run0 0 0 9 11 (-81667850810513) false = box12313_5_gram1_left := by decide +kernel

private def box12313_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram1_run0 0 0 9 11 (-81667850810513) true).map Grid.toRows)
private def box12313_5_gram1_right : Option (Grid 12) := box12313_5_gram1_rightRows.map Grid.ofRows
private theorem box12313_5_gram1_right_eq : splitChild? row12313Orientation.signs box12313_5_gram1_run0 0 0 9 11 (-81667850810513) true = box12313_5_gram1_right := by decide +kernel

private def box12313_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram1_left.bind (run row12313Orientation.signs 18 0xa17661a4618381a2a14221303210a7b9a197a7b6429632868295a964213064b9b69792b6))).map Grid.toRows)
private def box12313_5_gram2_run0 : Option (Grid 12) := box12313_5_gram2_run0Rows.map Grid.ofRows
private theorem box12313_5_gram2_run0_eq : (box12313_5_gram1_left.bind (run row12313Orientation.signs 18 0xa17661a4618381a2a14221303210a7b9a197a7b6429632868295a964213064b9b69792b6)) = box12313_5_gram2_run0 := by decide +kernel

private theorem box12313_5_gram2_run : box12313_5_gram1_left.bind (run row12313Orientation.signs 18 0xa17661a4618381a2a14221303210a7b9a197a7b6429632868295a964213064b9b69792b6) = box12313_5_gram2_run0 :=
  box12313_5_gram2_run0_eq

def box12313_5_gram2 : Tree 12 := .close 18 0xa17661a4618381a2a14221303210a7b9a197a7b6429632868295a964213064b9b69792b6
private theorem box12313_5_gram2_checked : box12313_5_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_5_gram2_run (by decide +kernel)

private def box12313_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram1_right.bind (run row12313Orientation.signs 32 0x61a4a142a132213032a842964251a3216480a1425142a132425140316130213051203210508643756082514242512130321074a6429632868295213051203210a7b692b65086b6826082514221304296a3863286a37642a58295a5b23210a7b692b6b682213065b853b8b28632868295846585b974b964b992b6b682))).map Grid.toRows)
private def box12313_5_gram3_run0 : Option (Grid 12) := box12313_5_gram3_run0Rows.map Grid.ofRows
private theorem box12313_5_gram3_run0_eq : (box12313_5_gram1_right.bind (run row12313Orientation.signs 32 0x61a4a142a132213032a842964251a3216480a1425142a132425140316130213051203210508643756082514242512130321074a6429632868295213051203210a7b692b65086b6826082514221304296a3863286a37642a58295a5b23210a7b692b6b682213065b853b8b28632868295846585b974b964b992b6b682)) = box12313_5_gram3_run0 := by decide +kernel

private def box12313_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram3_run0.bind (run row12313Orientation.signs 30 0x61a4a142a132213032a842964251a3216480a1425142a132425140316130213051203210508643756082514242512130321074a64296328682952130))).map Grid.toRows)
private def box12313_5_gram3_run32 : Option (Grid 12) := box12313_5_gram3_run32Rows.map Grid.ofRows
private theorem box12313_5_gram3_run32_eq : (box12313_5_gram3_run0.bind (run row12313Orientation.signs 30 0x61a4a142a132213032a842964251a3216480a1425142a132425140316130213051203210508643756082514242512130321074a64296328682952130)) = box12313_5_gram3_run32 := by decide +kernel

private theorem box12313_5_gram3_run : box12313_5_gram1_right.bind (run row12313Orientation.signs 62 0x61a4a142a132213032a842964251a3216480a1425142a132425140316130213051203210508643756082514242512130321074a6429632868295213051203210a7b692b65086b6826082514221304296a3863286a37642a58295a5b23210a7b692b6b682213065b853b8b28632868295846585b974b964b992b6b682) = box12313_5_gram3_run32 :=
  run_from_eq row12313Orientation.signs 32 30 0x61a4a142a132213032a842964251a3216480a1425142a132425140316130213051203210508643756082514242512130321074a6429632868295213051203210a7b692b65086b6826082514221304296a3863286a37642a58295a5b23210a7b692b6b682213065b853b8b28632868295846585b974b964b992b6b682 box12313_5_gram3_run0_eq (box12313_5_gram3_run32_eq)

def box12313_5_gram3 : Tree 12 := .close 62 0x61a4a142a132213032a842964251a3216480a1425142a132425140316130213051203210508643756082514242512130321074a6429632868295213051203210a7b692b65086b6826082514221304296a3863286a37642a58295a5b23210a7b692b6b682213065b853b8b28632868295846585b974b964b992b6b682
private theorem box12313_5_gram3_checked : box12313_5_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_5_gram3_run (by decide +kernel)

def box12313_5_gram1 : Tree 12 := .split 16 0x829563b792b6b682829592b6b68282959265617364ba65b863b785b682b6b386 9 11 (-81667850810513) box12313_5_gram2 box12313_5_gram3
private theorem box12313_5_gram1_checked : box12313_5_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_5_gram1_run box12313_5_gram1_left_eq box12313_5_gram1_right_eq box12313_5_gram2_checked box12313_5_gram3_checked

private theorem box12313_5_gram4_run : box12313_5_gram0_right.bind (run row12313Orientation.signs 0 0x0) = box12313_5_gram0_right :=
  run_from_zero row12313Orientation.signs 0 box12313_5_gram0_right

private def box12313_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram0_right 0 0 9 11 (-112494026408898) false).map Grid.toRows)
private def box12313_5_gram4_left : Option (Grid 12) := box12313_5_gram4_leftRows.map Grid.ofRows
private theorem box12313_5_gram4_left_eq : splitChild? row12313Orientation.signs box12313_5_gram0_right 0 0 9 11 (-112494026408898) false = box12313_5_gram4_left := by decide +kernel

private def box12313_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram0_right 0 0 9 11 (-112494026408898) true).map Grid.toRows)
private def box12313_5_gram4_right : Option (Grid 12) := box12313_5_gram4_rightRows.map Grid.ofRows
private theorem box12313_5_gram4_right_eq : splitChild? row12313Orientation.signs box12313_5_gram0_right 0 0 9 11 (-112494026408898) true = box12313_5_gram4_right := by decide +kernel

private def box12313_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram4_left.bind (run row12313Orientation.signs 4 0x74b9b398b39792b5))).map Grid.toRows)
private def box12313_5_gram5_run0 : Option (Grid 12) := box12313_5_gram5_run0Rows.map Grid.ofRows
private theorem box12313_5_gram5_run0_eq : (box12313_5_gram4_left.bind (run row12313Orientation.signs 4 0x74b9b398b39792b5)) = box12313_5_gram5_run0 := by decide +kernel

private theorem box12313_5_gram5_run : box12313_5_gram4_left.bind (run row12313Orientation.signs 4 0x74b9b398b39792b5) = box12313_5_gram5_run0 :=
  box12313_5_gram5_run0_eq

private def box12313_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram5_run0 0 0 6 11 (-65738790323292) false).map Grid.toRows)
private def box12313_5_gram5_left : Option (Grid 12) := box12313_5_gram5_leftRows.map Grid.ofRows
private theorem box12313_5_gram5_left_eq : splitChild? row12313Orientation.signs box12313_5_gram5_run0 0 0 6 11 (-65738790323292) false = box12313_5_gram5_left := by decide +kernel

private def box12313_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram5_run0 0 0 6 11 (-65738790323292) true).map Grid.toRows)
private def box12313_5_gram5_right : Option (Grid 12) := box12313_5_gram5_rightRows.map Grid.ofRows
private theorem box12313_5_gram5_right_eq : splitChild? row12313Orientation.signs box12313_5_gram5_run0 0 0 6 11 (-65738790323292) true = box12313_5_gram5_right := by decide +kernel

private def box12313_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram5_left.bind (run row12313Orientation.signs 17 0x51949174517451422130321074a64296213064b932a993b8a3b7a9b6a7b692b6b986))).map Grid.toRows)
private def box12313_5_gram6_run0 : Option (Grid 12) := box12313_5_gram6_run0Rows.map Grid.ofRows
private theorem box12313_5_gram6_run0_eq : (box12313_5_gram5_left.bind (run row12313Orientation.signs 17 0x51949174517451422130321074a64296213064b932a993b8a3b7a9b6a7b692b6b986)) = box12313_5_gram6_run0 := by decide +kernel

private theorem box12313_5_gram6_run : box12313_5_gram5_left.bind (run row12313Orientation.signs 17 0x51949174517451422130321074a64296213064b932a993b8a3b7a9b6a7b692b6b986) = box12313_5_gram6_run0 :=
  box12313_5_gram6_run0_eq

def box12313_5_gram6 : Tree 12 := .close 17 0x51949174517451422130321074a64296213064b932a993b8a3b7a9b6a7b692b6b986
private theorem box12313_5_gram6_checked : box12313_5_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_5_gram6_run (by decide +kernel)

private def box12313_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram5_right.bind (run row12313Orientation.signs 12 0x312032a882b682b5b29592a393b8a9b7a3b7b9a7b6a7a7b6))).map Grid.toRows)
private def box12313_5_gram7_run0 : Option (Grid 12) := box12313_5_gram7_run0Rows.map Grid.ofRows
private theorem box12313_5_gram7_run0_eq : (box12313_5_gram5_right.bind (run row12313Orientation.signs 12 0x312032a882b682b5b29592a393b8a9b7a3b7b9a7b6a7a7b6)) = box12313_5_gram7_run0 := by decide +kernel

private theorem box12313_5_gram7_run : box12313_5_gram5_right.bind (run row12313Orientation.signs 12 0x312032a882b682b5b29592a393b8a9b7a3b7b9a7b6a7a7b6) = box12313_5_gram7_run0 :=
  box12313_5_gram7_run0_eq

def box12313_5_gram7 : Tree 12 := .close 12 0x312032a882b682b5b29592a393b8a9b7a3b7b9a7b6a7a7b6
private theorem box12313_5_gram7_checked : box12313_5_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_5_gram7_run (by decide +kernel)

def box12313_5_gram5 : Tree 12 := .split 4 0x74b9b398b39792b5 6 11 (-65738790323292) box12313_5_gram6 box12313_5_gram7
private theorem box12313_5_gram5_checked : box12313_5_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12313_5_gram5_run box12313_5_gram5_left_eq box12313_5_gram5_right_eq box12313_5_gram6_checked box12313_5_gram7_checked

private theorem box12313_5_gram8_run : box12313_5_gram4_right.bind (run row12313Orientation.signs 0 0x0) = box12313_5_gram4_right :=
  run_from_zero row12313Orientation.signs 0 box12313_5_gram4_right

private def box12313_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram4_right 0 0 6 11 (-65738790323292) false).map Grid.toRows)
private def box12313_5_gram8_left : Option (Grid 12) := box12313_5_gram8_leftRows.map Grid.ofRows
private theorem box12313_5_gram8_left_eq : splitChild? row12313Orientation.signs box12313_5_gram4_right 0 0 6 11 (-65738790323292) false = box12313_5_gram8_left := by decide +kernel

private def box12313_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram4_right 0 0 6 11 (-65738790323292) true).map Grid.toRows)
private def box12313_5_gram8_right : Option (Grid 12) := box12313_5_gram8_rightRows.map Grid.ofRows
private theorem box12313_5_gram8_right_eq : splitChild? row12313Orientation.signs box12313_5_gram4_right 0 0 6 11 (-65738790323292) true = box12313_5_gram8_right := by decide +kernel

private def box12313_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram8_left.bind (run row12313Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12313_5_gram9_run0 : Option (Grid 12) := box12313_5_gram9_run0Rows.map Grid.ofRows
private theorem box12313_5_gram9_run0_eq : (box12313_5_gram8_left.bind (run row12313Orientation.signs 2 0xa7b6b386)) = box12313_5_gram9_run0 := by decide +kernel

private theorem box12313_5_gram9_run : box12313_5_gram8_left.bind (run row12313Orientation.signs 2 0xa7b6b386) = box12313_5_gram9_run0 :=
  box12313_5_gram9_run0_eq

private def box12313_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram9_run0 0 0 9 11 (-65738790323292) false).map Grid.toRows)
private def box12313_5_gram9_left : Option (Grid 12) := box12313_5_gram9_leftRows.map Grid.ofRows
private theorem box12313_5_gram9_left_eq : splitChild? row12313Orientation.signs box12313_5_gram9_run0 0 0 9 11 (-65738790323292) false = box12313_5_gram9_left := by decide +kernel

private def box12313_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram9_run0 0 0 9 11 (-65738790323292) true).map Grid.toRows)
private def box12313_5_gram9_right : Option (Grid 12) := box12313_5_gram9_rightRows.map Grid.ofRows
private theorem box12313_5_gram9_right_eq : splitChild? row12313Orientation.signs box12313_5_gram9_run0 0 0 9 11 (-65738790323292) true = box12313_5_gram9_right := by decide +kernel

private theorem box12313_5_gram10_run : box12313_5_gram9_left.bind (run row12313Orientation.signs 0 0x0) = box12313_5_gram9_left :=
  run_from_zero row12313Orientation.signs 0 box12313_5_gram9_left

private def box12313_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram9_left 0 0 6 11 (-89116408366095) false).map Grid.toRows)
private def box12313_5_gram10_left : Option (Grid 12) := box12313_5_gram10_leftRows.map Grid.ofRows
private theorem box12313_5_gram10_left_eq : splitChild? row12313Orientation.signs box12313_5_gram9_left 0 0 6 11 (-89116408366095) false = box12313_5_gram10_left := by decide +kernel

private def box12313_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram9_left 0 0 6 11 (-89116408366095) true).map Grid.toRows)
private def box12313_5_gram10_right : Option (Grid 12) := box12313_5_gram10_rightRows.map Grid.ofRows
private theorem box12313_5_gram10_right_eq : splitChild? row12313Orientation.signs box12313_5_gram9_left 0 0 6 11 (-89116408366095) true = box12313_5_gram10_right := by decide +kernel

private def box12313_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram10_left.bind (run row12313Orientation.signs 7 0x87a6b29593b8a7b692b682b6b386))).map Grid.toRows)
private def box12313_5_gram11_run0 : Option (Grid 12) := box12313_5_gram11_run0Rows.map Grid.ofRows
private theorem box12313_5_gram11_run0_eq : (box12313_5_gram10_left.bind (run row12313Orientation.signs 7 0x87a6b29593b8a7b692b682b6b386)) = box12313_5_gram11_run0 := by decide +kernel

private theorem box12313_5_gram11_run : box12313_5_gram10_left.bind (run row12313Orientation.signs 7 0x87a6b29593b8a7b692b682b6b386) = box12313_5_gram11_run0 :=
  box12313_5_gram11_run0_eq

private def box12313_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram11_run0 0 0 9 11 (-89116408366095) false).map Grid.toRows)
private def box12313_5_gram11_left : Option (Grid 12) := box12313_5_gram11_leftRows.map Grid.ofRows
private theorem box12313_5_gram11_left_eq : splitChild? row12313Orientation.signs box12313_5_gram11_run0 0 0 9 11 (-89116408366095) false = box12313_5_gram11_left := by decide +kernel

private def box12313_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram11_run0 0 0 9 11 (-89116408366095) true).map Grid.toRows)
private def box12313_5_gram11_right : Option (Grid 12) := box12313_5_gram11_rightRows.map Grid.ofRows
private theorem box12313_5_gram11_right_eq : splitChild? row12313Orientation.signs box12313_5_gram11_run0 0 0 9 11 (-89116408366095) true = box12313_5_gram11_right := by decide +kernel

private def box12313_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram11_left.bind (run row12313Orientation.signs 21 0x519491745174514274512130321051a25142213032b8a2b674a64296b295829585b964b9a197a9b692b6))).map Grid.toRows)
private def box12313_5_gram12_run0 : Option (Grid 12) := box12313_5_gram12_run0Rows.map Grid.ofRows
private theorem box12313_5_gram12_run0_eq : (box12313_5_gram11_left.bind (run row12313Orientation.signs 21 0x519491745174514274512130321051a25142213032b8a2b674a64296b295829585b964b9a197a9b692b6)) = box12313_5_gram12_run0 := by decide +kernel

private theorem box12313_5_gram12_run : box12313_5_gram11_left.bind (run row12313Orientation.signs 21 0x519491745174514274512130321051a25142213032b8a2b674a64296b295829585b964b9a197a9b692b6) = box12313_5_gram12_run0 :=
  box12313_5_gram12_run0_eq

def box12313_5_gram12 : Tree 12 := .close 21 0x519491745174514274512130321051a25142213032b8a2b674a64296b295829585b964b9a197a9b692b6
private theorem box12313_5_gram12_checked : box12313_5_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_5_gram12_run (by decide +kernel)

private def box12313_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram11_right.bind (run row12313Orientation.signs 6 0x437553b874a6829585b964b9))).map Grid.toRows)
private def box12313_5_gram13_run0 : Option (Grid 12) := box12313_5_gram13_run0Rows.map Grid.ofRows
private theorem box12313_5_gram13_run0_eq : (box12313_5_gram11_right.bind (run row12313Orientation.signs 6 0x437553b874a6829585b964b9)) = box12313_5_gram13_run0 := by decide +kernel

private theorem box12313_5_gram13_run : box12313_5_gram11_right.bind (run row12313Orientation.signs 6 0x437553b874a6829585b964b9) = box12313_5_gram13_run0 :=
  box12313_5_gram13_run0_eq

private def box12313_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram13_run0 0 0 6 11 (-100805217387497) false).map Grid.toRows)
private def box12313_5_gram13_left : Option (Grid 12) := box12313_5_gram13_leftRows.map Grid.ofRows
private theorem box12313_5_gram13_left_eq : splitChild? row12313Orientation.signs box12313_5_gram13_run0 0 0 6 11 (-100805217387497) false = box12313_5_gram13_left := by decide +kernel

private def box12313_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram13_run0 0 0 6 11 (-100805217387497) true).map Grid.toRows)
private def box12313_5_gram13_right : Option (Grid 12) := box12313_5_gram13_rightRows.map Grid.ofRows
private theorem box12313_5_gram13_right_eq : splitChild? row12313Orientation.signs box12313_5_gram13_run0 0 0 6 11 (-100805217387497) true = box12313_5_gram13_right := by decide +kernel

private def box12313_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram13_left.bind (run row12313Orientation.signs 28 0x519491745174718381a2a14251422130321032b887a674a64296a276b2957295213064ba87b964b932b8a7b697b687b692b682b672b6b386))).map Grid.toRows)
private def box12313_5_gram14_run0 : Option (Grid 12) := box12313_5_gram14_run0Rows.map Grid.ofRows
private theorem box12313_5_gram14_run0_eq : (box12313_5_gram13_left.bind (run row12313Orientation.signs 28 0x519491745174718381a2a14251422130321032b887a674a64296a276b2957295213064ba87b964b932b8a7b697b687b692b682b672b6b386)) = box12313_5_gram14_run0 := by decide +kernel

private theorem box12313_5_gram14_run : box12313_5_gram13_left.bind (run row12313Orientation.signs 28 0x519491745174718381a2a14251422130321032b887a674a64296a276b2957295213064ba87b964b932b8a7b697b687b692b682b672b6b386) = box12313_5_gram14_run0 :=
  box12313_5_gram14_run0_eq

def box12313_5_gram14 : Tree 12 := .close 28 0x519491745174718381a2a14251422130321032b887a674a64296a276b2957295213064ba87b964b932b8a7b697b687b692b682b672b6b386
private theorem box12313_5_gram14_checked : box12313_5_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_5_gram14_run (by decide +kernel)

private def box12313_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram13_right.bind (run row12313Orientation.signs 32 0x54212130321021b932a8b197519797a6a296a394b194519491742130431032a8a3b7a9b6a8b674a6429691a44031431086b9a9b7a197a9b6a7b697b692b64031))).map Grid.toRows)
private def box12313_5_gram15_run0 : Option (Grid 12) := box12313_5_gram15_run0Rows.map Grid.ofRows
private theorem box12313_5_gram15_run0_eq : (box12313_5_gram13_right.bind (run row12313Orientation.signs 32 0x54212130321021b932a8b197519797a6a296a394b194519491742130431032a8a3b7a9b6a8b674a6429691a44031431086b9a9b7a197a9b6a7b697b692b64031)) = box12313_5_gram15_run0 := by decide +kernel

private theorem box12313_5_gram15_run : box12313_5_gram13_right.bind (run row12313Orientation.signs 32 0x54212130321021b932a8b197519797a6a296a394b194519491742130431032a8a3b7a9b6a8b674a6429691a44031431086b9a9b7a197a9b6a7b697b692b64031) = box12313_5_gram15_run0 :=
  box12313_5_gram15_run0_eq

def box12313_5_gram15 : Tree 12 := .close 32 0x54212130321021b932a8b197519797a6a296a394b194519491742130431032a8a3b7a9b6a8b674a6429691a44031431086b9a9b7a197a9b6a7b697b692b64031
private theorem box12313_5_gram15_checked : box12313_5_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box12313_5_gram15_run (by decide +kernel)

def box12313_5_gram13 : Tree 12 := .split 6 0x437553b874a6829585b964b9 6 11 (-100805217387497) box12313_5_gram14 box12313_5_gram15
private theorem box12313_5_gram13_checked : box12313_5_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_5_gram13_run box12313_5_gram13_left_eq box12313_5_gram13_right_eq box12313_5_gram14_checked box12313_5_gram15_checked

def box12313_5_gram11 : Tree 12 := .split 7 0x87a6b29593b8a7b692b682b6b386 9 11 (-89116408366095) box12313_5_gram12 box12313_5_gram13
private theorem box12313_5_gram11_checked : box12313_5_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_5_gram11_run box12313_5_gram11_left_eq box12313_5_gram11_right_eq box12313_5_gram12_checked box12313_5_gram13_checked

private def box12313_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6))).map Grid.toRows)
private def box12313_5_gram16_run0 : Option (Grid 12) := box12313_5_gram16_run0Rows.map Grid.ofRows
private theorem box12313_5_gram16_run0_eq : (box12313_5_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6)) = box12313_5_gram16_run0 := by decide +kernel

private theorem box12313_5_gram16_run : box12313_5_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6) = box12313_5_gram16_run0 :=
  box12313_5_gram16_run0_eq

private def box12313_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram16_run0 0 0 9 11 (-89116408366095) false).map Grid.toRows)
private def box12313_5_gram16_left : Option (Grid 12) := box12313_5_gram16_leftRows.map Grid.ofRows
private theorem box12313_5_gram16_left_eq : splitChild? row12313Orientation.signs box12313_5_gram16_run0 0 0 9 11 (-89116408366095) false = box12313_5_gram16_left := by decide +kernel

private def box12313_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram16_run0 0 0 9 11 (-89116408366095) true).map Grid.toRows)
private def box12313_5_gram16_right : Option (Grid 12) := box12313_5_gram16_rightRows.map Grid.ofRows
private theorem box12313_5_gram16_right_eq : splitChild? row12313Orientation.signs box12313_5_gram16_run0 0 0 9 11 (-89116408366095) true = box12313_5_gram16_right := by decide +kernel

private def box12313_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram16_left.bind (run row12313Orientation.signs 14 0xa14221303210213072ba32a84296b295829585b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_5_gram17_run0 : Option (Grid 12) := box12313_5_gram17_run0Rows.map Grid.ofRows
private theorem box12313_5_gram17_run0_eq : (box12313_5_gram16_left.bind (run row12313Orientation.signs 14 0xa14221303210213072ba32a84296b295829585b964b9a3b7b39792b6)) = box12313_5_gram17_run0 := by decide +kernel

private theorem box12313_5_gram17_run : box12313_5_gram16_left.bind (run row12313Orientation.signs 14 0xa14221303210213072ba32a84296b295829585b964b9a3b7b39792b6) = box12313_5_gram17_run0 :=
  box12313_5_gram17_run0_eq

private def box12313_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram17_run0 0 0 6 11 (-77427599344694) false).map Grid.toRows)
private def box12313_5_gram17_left : Option (Grid 12) := box12313_5_gram17_leftRows.map Grid.ofRows
private theorem box12313_5_gram17_left_eq : splitChild? row12313Orientation.signs box12313_5_gram17_run0 0 0 6 11 (-77427599344694) false = box12313_5_gram17_left := by decide +kernel

private def box12313_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram17_run0 0 0 6 11 (-77427599344694) true).map Grid.toRows)
private def box12313_5_gram17_right : Option (Grid 12) := box12313_5_gram17_rightRows.map Grid.ofRows
private theorem box12313_5_gram17_right_eq : splitChild? row12313Orientation.signs box12313_5_gram17_run0 0 0 6 11 (-77427599344694) true = box12313_5_gram17_right := by decide +kernel

private def box12313_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram17_left.bind (run row12313Orientation.signs 19 0x321032a8a276217661a4718381a2a182a142a321213064b932a8a3b7a7b687b6a2b672b63210))).map Grid.toRows)
private def box12313_5_gram18_run0 : Option (Grid 12) := box12313_5_gram18_run0Rows.map Grid.ofRows
private theorem box12313_5_gram18_run0_eq : (box12313_5_gram17_left.bind (run row12313Orientation.signs 19 0x321032a8a276217661a4718381a2a182a142a321213064b932a8a3b7a7b687b6a2b672b63210)) = box12313_5_gram18_run0 := by decide +kernel

private theorem box12313_5_gram18_run : box12313_5_gram17_left.bind (run row12313Orientation.signs 19 0x321032a8a276217661a4718381a2a182a142a321213064b932a8a3b7a7b687b6a2b672b63210) = box12313_5_gram18_run0 :=
  box12313_5_gram18_run0_eq

def box12313_5_gram18 : Tree 12 := .close 19 0x321032a8a276217661a4718381a2a182a142a321213064b932a8a3b7a7b687b6a2b672b63210
private theorem box12313_5_gram18_checked : box12313_5_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box12313_5_gram18_run (by decide +kernel)

private def box12313_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram17_right.bind (run row12313Orientation.signs 23 0x321032a82176829561a4718381a261a2a182a142a321213072ba32a8a3b7b397a7b697b687b6a2b692b682a33210))).map Grid.toRows)
private def box12313_5_gram19_run0 : Option (Grid 12) := box12313_5_gram19_run0Rows.map Grid.ofRows
private theorem box12313_5_gram19_run0_eq : (box12313_5_gram17_right.bind (run row12313Orientation.signs 23 0x321032a82176829561a4718381a261a2a182a142a321213072ba32a8a3b7b397a7b697b687b6a2b692b682a33210)) = box12313_5_gram19_run0 := by decide +kernel

private theorem box12313_5_gram19_run : box12313_5_gram17_right.bind (run row12313Orientation.signs 23 0x321032a82176829561a4718381a261a2a182a142a321213072ba32a8a3b7b397a7b697b687b6a2b692b682a33210) = box12313_5_gram19_run0 :=
  box12313_5_gram19_run0_eq

def box12313_5_gram19 : Tree 12 := .close 23 0x321032a82176829561a4718381a261a2a182a142a321213072ba32a8a3b7b397a7b697b687b6a2b692b682a33210
private theorem box12313_5_gram19_checked : box12313_5_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box12313_5_gram19_run (by decide +kernel)

def box12313_5_gram17 : Tree 12 := .split 14 0xa14221303210213072ba32a84296b295829585b964b9a3b7b39792b6 6 11 (-77427599344694) box12313_5_gram18 box12313_5_gram19
private theorem box12313_5_gram17_checked : box12313_5_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box12313_5_gram17_run box12313_5_gram17_left_eq box12313_5_gram17_right_eq box12313_5_gram18_checked box12313_5_gram19_checked

private def box12313_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram16_right.bind (run row12313Orientation.signs 4 0x829585b9a9b797b6))).map Grid.toRows)
private def box12313_5_gram20_run0 : Option (Grid 12) := box12313_5_gram20_run0Rows.map Grid.ofRows
private theorem box12313_5_gram20_run0_eq : (box12313_5_gram16_right.bind (run row12313Orientation.signs 4 0x829585b9a9b797b6)) = box12313_5_gram20_run0 := by decide +kernel

private theorem box12313_5_gram20_run : box12313_5_gram16_right.bind (run row12313Orientation.signs 4 0x829585b9a9b797b6) = box12313_5_gram20_run0 :=
  box12313_5_gram20_run0_eq

private def box12313_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram20_run0 0 0 6 11 (-77427599344694) false).map Grid.toRows)
private def box12313_5_gram20_left : Option (Grid 12) := box12313_5_gram20_leftRows.map Grid.ofRows
private theorem box12313_5_gram20_left_eq : splitChild? row12313Orientation.signs box12313_5_gram20_run0 0 0 6 11 (-77427599344694) false = box12313_5_gram20_left := by decide +kernel

private def box12313_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram20_run0 0 0 6 11 (-77427599344694) true).map Grid.toRows)
private def box12313_5_gram20_right : Option (Grid 12) := box12313_5_gram20_rightRows.map Grid.ofRows
private theorem box12313_5_gram20_right_eq : splitChild? row12313Orientation.signs box12313_5_gram20_run0 0 0 6 11 (-77427599344694) true = box12313_5_gram20_right := by decide +kernel

private def box12313_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram20_left.bind (run row12313Orientation.signs 32 0x312021b932a8b19792b6a296b2959175b1a491a45194514292712130321032a8a197a8b697a6429642a58295729591a4213086b9a5b964a932a8a3b7a197a9b6a7b697b692b672b6b386))).map Grid.toRows)
private def box12313_5_gram21_run0 : Option (Grid 12) := box12313_5_gram21_run0Rows.map Grid.ofRows
private theorem box12313_5_gram21_run0_eq : (box12313_5_gram20_left.bind (run row12313Orientation.signs 32 0x312021b932a8b19792b6a296b2959175b1a491a45194514292712130321032a8a197a8b697a6429642a58295729591a4213086b9a5b964a932a8a3b7a197a9b6a7b697b692b672b6b386)) = box12313_5_gram21_run0 := by decide +kernel

private def box12313_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram21_run0.bind (run row12313Orientation.signs 5 0x312021b932a8b19792b6))).map Grid.toRows)
private def box12313_5_gram21_run32 : Option (Grid 12) := box12313_5_gram21_run32Rows.map Grid.ofRows
private theorem box12313_5_gram21_run32_eq : (box12313_5_gram21_run0.bind (run row12313Orientation.signs 5 0x312021b932a8b19792b6)) = box12313_5_gram21_run32 := by decide +kernel

private theorem box12313_5_gram21_run : box12313_5_gram20_left.bind (run row12313Orientation.signs 37 0x312021b932a8b19792b6a296b2959175b1a491a45194514292712130321032a8a197a8b697a6429642a58295729591a4213086b9a5b964a932a8a3b7a197a9b6a7b697b692b672b6b386) = box12313_5_gram21_run32 :=
  run_from_eq row12313Orientation.signs 32 5 0x312021b932a8b19792b6a296b2959175b1a491a45194514292712130321032a8a197a8b697a6429642a58295729591a4213086b9a5b964a932a8a3b7a197a9b6a7b697b692b672b6b386 box12313_5_gram21_run0_eq (box12313_5_gram21_run32_eq)

def box12313_5_gram21 : Tree 12 := .close 37 0x312021b932a8b19792b6a296b2959175b1a491a45194514292712130321032a8a197a8b697a6429642a58295729591a4213086b9a5b964a932a8a3b7a197a9b6a7b697b692b672b6b386
private theorem box12313_5_gram21_checked : box12313_5_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box12313_5_gram21_run (by decide +kernel)

private def box12313_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram20_right.bind (run row12313Orientation.signs 31 0x654242515421519791a451a45142a1322130321032a8a3b7b387a8b687b697a6a596429642a582959265213086b965b964a965b832a8a3b7a597a9b6a7b6))).map Grid.toRows)
private def box12313_5_gram22_run0 : Option (Grid 12) := box12313_5_gram22_run0Rows.map Grid.ofRows
private theorem box12313_5_gram22_run0_eq : (box12313_5_gram20_right.bind (run row12313Orientation.signs 31 0x654242515421519791a451a45142a1322130321032a8a3b7b387a8b687b697a6a596429642a582959265213086b965b964a965b832a8a3b7a597a9b6a7b6)) = box12313_5_gram22_run0 := by decide +kernel

private theorem box12313_5_gram22_run : box12313_5_gram20_right.bind (run row12313Orientation.signs 31 0x654242515421519791a451a45142a1322130321032a8a3b7b387a8b687b697a6a596429642a582959265213086b965b964a965b832a8a3b7a597a9b6a7b6) = box12313_5_gram22_run0 :=
  box12313_5_gram22_run0_eq

def box12313_5_gram22 : Tree 12 := .close 31 0x654242515421519791a451a45142a1322130321032a8a3b7b387a8b687b697a6a596429642a582959265213086b965b964a965b832a8a3b7a597a9b6a7b6
private theorem box12313_5_gram22_checked : box12313_5_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box12313_5_gram22_run (by decide +kernel)

def box12313_5_gram20 : Tree 12 := .split 4 0x829585b9a9b797b6 6 11 (-77427599344694) box12313_5_gram21 box12313_5_gram22
private theorem box12313_5_gram20_checked : box12313_5_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box12313_5_gram20_run box12313_5_gram20_left_eq box12313_5_gram20_right_eq box12313_5_gram21_checked box12313_5_gram22_checked

def box12313_5_gram16 : Tree 12 := .split 3 0x87a6a7b692b6 9 11 (-89116408366095) box12313_5_gram17 box12313_5_gram20
private theorem box12313_5_gram16_checked : box12313_5_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_5_gram16_run box12313_5_gram16_left_eq box12313_5_gram16_right_eq box12313_5_gram17_checked box12313_5_gram20_checked

def box12313_5_gram10 : Tree 12 := .split 0 0x0 6 11 (-89116408366095) box12313_5_gram11 box12313_5_gram16
private theorem box12313_5_gram10_checked : box12313_5_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_5_gram10_run box12313_5_gram10_left_eq box12313_5_gram10_right_eq box12313_5_gram11_checked box12313_5_gram16_checked

private def box12313_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram9_right.bind (run row12313Orientation.signs 32 0x43104096437590a4605440a260829052a0425042403142a064808460431075b965b984b984a674a64296a08650868295b98543759265608240316480431086b985b975b965b984b965b853b8b387a9b684a674a6b985437540316480431087b986b985b984b953b8b38774a6a0768295b9854375846592656082403187b986b985b965b964b965b853b8b3878295b9854375926587b986b985b965b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7))).map Grid.toRows)
private def box12313_5_gram23_run0 : Option (Grid 12) := box12313_5_gram23_run0Rows.map Grid.ofRows
private theorem box12313_5_gram23_run0_eq : (box12313_5_gram9_right.bind (run row12313Orientation.signs 32 0x43104096437590a4605440a260829052a0425042403142a064808460431075b965b984b984a674a64296a08650868295b98543759265608240316480431086b985b975b965b984b965b853b8b387a9b684a674a6b985437540316480431087b986b985b984b953b8b38774a6a0768295b9854375846592656082403187b986b985b965b964b965b853b8b3878295b9854375926587b986b985b965b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7)) = box12313_5_gram23_run0 := by decide +kernel

private def box12313_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram23_run0.bind (run row12313Orientation.signs 32 0x43104096437590a4605440a260829052a0425042403142a064808460431075b965b984b984a674a64296a08650868295b98543759265608240316480431086b985b975b965b984b965b853b8b387a9b684a674a6b985437540316480431087b986b985b984b953b8b38774a6a0768295b9854375846592656082))).map Grid.toRows)
private def box12313_5_gram23_run32 : Option (Grid 12) := box12313_5_gram23_run32Rows.map Grid.ofRows
private theorem box12313_5_gram23_run32_eq : (box12313_5_gram23_run0.bind (run row12313Orientation.signs 32 0x43104096437590a4605440a260829052a0425042403142a064808460431075b965b984b984a674a64296a08650868295b98543759265608240316480431086b985b975b965b984b965b853b8b387a9b684a674a6b985437540316480431087b986b985b984b953b8b38774a6a0768295b9854375846592656082)) = box12313_5_gram23_run32 := by decide +kernel

private def box12313_5_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram23_run32.bind (run row12313Orientation.signs 29 0x43104096437590a4605440a260829052a0425042403142a064808460431075b965b984b984a674a64296a08650868295b9854375926560824031))).map Grid.toRows)
private def box12313_5_gram23_run64 : Option (Grid 12) := box12313_5_gram23_run64Rows.map Grid.ofRows
private theorem box12313_5_gram23_run64_eq : (box12313_5_gram23_run32.bind (run row12313Orientation.signs 29 0x43104096437590a4605440a260829052a0425042403142a064808460431075b965b984b984a674a64296a08650868295b9854375926560824031)) = box12313_5_gram23_run64 := by decide +kernel

private theorem box12313_5_gram23_run : box12313_5_gram9_right.bind (run row12313Orientation.signs 93 0x43104096437590a4605440a260829052a0425042403142a064808460431075b965b984b984a674a64296a08650868295b98543759265608240316480431086b985b975b965b984b965b853b8b387a9b684a674a6b985437540316480431087b986b985b984b953b8b38774a6a0768295b9854375846592656082403187b986b985b965b964b965b853b8b3878295b9854375926587b986b985b965b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7) = box12313_5_gram23_run64 :=
  run_from_eq row12313Orientation.signs 32 61 0x43104096437590a4605440a260829052a0425042403142a064808460431075b965b984b984a674a64296a08650868295b98543759265608240316480431086b985b975b965b984b965b853b8b387a9b684a674a6b985437540316480431087b986b985b984b953b8b38774a6a0768295b9854375846592656082403187b986b985b965b964b965b853b8b3878295b9854375926587b986b985b965b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7 box12313_5_gram23_run0_eq (run_from_eq row12313Orientation.signs 32 29 0x43104096437590a4605440a260829052a0425042403142a064808460431075b965b984b984a674a64296a08650868295b98543759265608240316480431086b985b975b965b984b965b853b8b387a9b684a674a6b985437540316480431087b986b985b984b953b8b38774a6a0768295b9854375846592656082 box12313_5_gram23_run32_eq (box12313_5_gram23_run64_eq))

def box12313_5_gram23 : Tree 12 := .close 93 0x43104096437590a4605440a260829052a0425042403142a064808460431075b965b984b984a674a64296a08650868295b98543759265608240316480431086b985b975b965b984b965b853b8b387a9b684a674a6b985437540316480431087b986b985b984b953b8b38774a6a0768295b9854375846592656082403187b986b985b965b964b965b853b8b3878295b9854375926587b986b985b965b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7
private theorem box12313_5_gram23_checked : box12313_5_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_5_gram23_run (by decide +kernel)

def box12313_5_gram9 : Tree 12 := .split 2 0xa7b6b386 9 11 (-65738790323292) box12313_5_gram10 box12313_5_gram23
private theorem box12313_5_gram9_checked : box12313_5_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_5_gram9_run box12313_5_gram9_left_eq box12313_5_gram9_right_eq box12313_5_gram10_checked box12313_5_gram23_checked

private def box12313_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram8_right.bind (run row12313Orientation.signs 11 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6))).map Grid.toRows)
private def box12313_5_gram24_run0 : Option (Grid 12) := box12313_5_gram24_run0Rows.map Grid.ofRows
private theorem box12313_5_gram24_run0_eq : (box12313_5_gram8_right.bind (run row12313Orientation.signs 11 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6)) = box12313_5_gram24_run0 := by decide +kernel

private theorem box12313_5_gram24_run : box12313_5_gram8_right.bind (run row12313Orientation.signs 11 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6) = box12313_5_gram24_run0 :=
  box12313_5_gram24_run0_eq

private def box12313_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram24_run0 0 0 9 11 (-65738790323292) false).map Grid.toRows)
private def box12313_5_gram24_left : Option (Grid 12) := box12313_5_gram24_leftRows.map Grid.ofRows
private theorem box12313_5_gram24_left_eq : splitChild? row12313Orientation.signs box12313_5_gram24_run0 0 0 9 11 (-65738790323292) false = box12313_5_gram24_left := by decide +kernel

private def box12313_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_5_gram24_run0 0 0 9 11 (-65738790323292) true).map Grid.toRows)
private def box12313_5_gram24_right : Option (Grid 12) := box12313_5_gram24_rightRows.map Grid.ofRows
private theorem box12313_5_gram24_right_eq : splitChild? row12313Orientation.signs box12313_5_gram24_run0 0 0 9 11 (-65738790323292) true = box12313_5_gram24_right := by decide +kernel

private def box12313_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram24_left.bind (run row12313Orientation.signs 32 0x321032a8219792b682b672b697a6a296b286b2958295729591a482a392712130321032a8a3b7a197b387a9b6a8b6a7b687b672b697a6b386729591a42130321032a8a3b763b7b6a7a197b387a9b6a8b6a7b697b687b6b3868295213085b9a9b763b7b6a7b387a7b697b687b692b6))).map Grid.toRows)
private def box12313_5_gram25_run0 : Option (Grid 12) := box12313_5_gram25_run0Rows.map Grid.ofRows
private theorem box12313_5_gram25_run0_eq : (box12313_5_gram24_left.bind (run row12313Orientation.signs 32 0x321032a8219792b682b672b697a6a296b286b2958295729591a482a392712130321032a8a3b7a197b387a9b6a8b6a7b687b672b697a6b386729591a42130321032a8a3b763b7b6a7a197b387a9b6a8b6a7b697b687b6b3868295213085b9a9b763b7b6a7b387a7b697b687b692b6)) = box12313_5_gram25_run0 := by decide +kernel

private def box12313_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram25_run0.bind (run row12313Orientation.signs 23 0x321032a8219792b682b672b697a6a296b286b2958295729591a482a392712130321032a8a3b7a197b387a9b6a8b6))).map Grid.toRows)
private def box12313_5_gram25_run32 : Option (Grid 12) := box12313_5_gram25_run32Rows.map Grid.ofRows
private theorem box12313_5_gram25_run32_eq : (box12313_5_gram25_run0.bind (run row12313Orientation.signs 23 0x321032a8219792b682b672b697a6a296b286b2958295729591a482a392712130321032a8a3b7a197b387a9b6a8b6)) = box12313_5_gram25_run32 := by decide +kernel

private theorem box12313_5_gram25_run : box12313_5_gram24_left.bind (run row12313Orientation.signs 55 0x321032a8219792b682b672b697a6a296b286b2958295729591a482a392712130321032a8a3b7a197b387a9b6a8b6a7b687b672b697a6b386729591a42130321032a8a3b763b7b6a7a197b387a9b6a8b6a7b697b687b6b3868295213085b9a9b763b7b6a7b387a7b697b687b692b6) = box12313_5_gram25_run32 :=
  run_from_eq row12313Orientation.signs 32 23 0x321032a8219792b682b672b697a6a296b286b2958295729591a482a392712130321032a8a3b7a197b387a9b6a8b6a7b687b672b697a6b386729591a42130321032a8a3b763b7b6a7a197b387a9b6a8b6a7b697b687b6b3868295213085b9a9b763b7b6a7b387a7b697b687b692b6 box12313_5_gram25_run0_eq (box12313_5_gram25_run32_eq)

def box12313_5_gram25 : Tree 12 := .close 55 0x321032a8219792b682b672b697a6a296b286b2958295729591a482a392712130321032a8a3b7a197b387a9b6a8b6a7b687b672b697a6b386729591a42130321032a8a3b763b7b6a7a197b387a9b6a8b6a7b697b687b6b3868295213085b9a9b763b7b6a7b387a7b697b687b692b6
private theorem box12313_5_gram25_checked : box12313_5_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box12313_5_gram25_run (by decide +kernel)

private def box12313_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_5_gram24_right.bind (run row12313Orientation.signs 29 0x219772b697a67296926591a42130321065b965b832a8a3b7b6a7a197b387a9b697b687b68295b98591a4213085b9a9b7a7b697b6b38692b5b2a5))).map Grid.toRows)
private def box12313_5_gram26_run0 : Option (Grid 12) := box12313_5_gram26_run0Rows.map Grid.ofRows
private theorem box12313_5_gram26_run0_eq : (box12313_5_gram24_right.bind (run row12313Orientation.signs 29 0x219772b697a67296926591a42130321065b965b832a8a3b7b6a7a197b387a9b697b687b68295b98591a4213085b9a9b7a7b697b6b38692b5b2a5)) = box12313_5_gram26_run0 := by decide +kernel

private theorem box12313_5_gram26_run : box12313_5_gram24_right.bind (run row12313Orientation.signs 29 0x219772b697a67296926591a42130321065b965b832a8a3b7b6a7a197b387a9b697b687b68295b98591a4213085b9a9b7a7b697b6b38692b5b2a5) = box12313_5_gram26_run0 :=
  box12313_5_gram26_run0_eq

def box12313_5_gram26 : Tree 12 := .close 29 0x219772b697a67296926591a42130321065b965b832a8a3b7b6a7a197b387a9b697b687b68295b98591a4213085b9a9b7a7b697b6b38692b5b2a5
private theorem box12313_5_gram26_checked : box12313_5_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box12313_5_gram26_run (by decide +kernel)

def box12313_5_gram24 : Tree 12 := .split 11 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6 9 11 (-65738790323292) box12313_5_gram25 box12313_5_gram26
private theorem box12313_5_gram24_checked : box12313_5_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box12313_5_gram24_run box12313_5_gram24_left_eq box12313_5_gram24_right_eq box12313_5_gram25_checked box12313_5_gram26_checked

def box12313_5_gram8 : Tree 12 := .split 0 0x0 6 11 (-65738790323292) box12313_5_gram9 box12313_5_gram24
private theorem box12313_5_gram8_checked : box12313_5_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_5_gram8_run box12313_5_gram8_left_eq box12313_5_gram8_right_eq box12313_5_gram9_checked box12313_5_gram24_checked

def box12313_5_gram4 : Tree 12 := .split 0 0x0 9 11 (-112494026408898) box12313_5_gram5 box12313_5_gram8
private theorem box12313_5_gram4_checked : box12313_5_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_5_gram4_run box12313_5_gram4_left_eq box12313_5_gram4_right_eq box12313_5_gram5_checked box12313_5_gram8_checked

def box12313_5_gram0 : Tree 12 := .split 3 0x321021303210 6 11 (-112494026408898) box12313_5_gram1 box12313_5_gram4
private theorem box12313_5_gram0_checked : box12313_5_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_5_start = true :=
  Tree.checkToFrom_split_eq box12313_5_gram0_run box12313_5_gram0_left_eq box12313_5_gram0_right_eq box12313_5_gram1_checked box12313_5_gram4_checked

def box12313_5 : CoherenceTree 12 := .box box12313_5_gram0

theorem box12313_5_checked : box12313_5.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12313_5_gram0)
    box12313_5_start_eq box12313_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
