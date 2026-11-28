module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12864_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12864_1_start : Option (Grid 12) := box12864_1_startRows.map Grid.ofRows
private theorem box12864_1_start_eq : (some (angleStart row12864Pattern row12864Cuts (204157319045446, 204526754952379))) = box12864_1_start := by decide +kernel

private def box12864_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_start.bind (run row12864Orientation.signs 17 0x42baba7591a272a12130321075ba40312130321085b743b7829563b4b17321303210))).map Grid.toRows)
private def box12864_1_gram0_run0 : Option (Grid 12) := box12864_1_gram0_run0Rows.map Grid.ofRows
private theorem box12864_1_gram0_run0_eq : (box12864_1_start.bind (run row12864Orientation.signs 17 0x42baba7591a272a12130321075ba40312130321085b743b7829563b4b17321303210)) = box12864_1_gram0_run0 := by decide +kernel

private theorem box12864_1_gram0_run : box12864_1_start.bind (run row12864Orientation.signs 17 0x42baba7591a272a12130321075ba40312130321085b743b7829563b4b17321303210) = box12864_1_gram0_run0 :=
  box12864_1_gram0_run0_eq

private def box12864_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram0_run0 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box12864_1_gram0_left : Option (Grid 12) := box12864_1_gram0_leftRows.map Grid.ofRows
private theorem box12864_1_gram0_left_eq : splitChild? row12864Orientation.signs box12864_1_gram0_run0 0 0 4 6 (-109603744591010) false = box12864_1_gram0_left := by decide +kernel

private def box12864_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram0_run0 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box12864_1_gram0_right : Option (Grid 12) := box12864_1_gram0_rightRows.map Grid.ofRows
private theorem box12864_1_gram0_right_eq : splitChild? row12864Orientation.signs box12864_1_gram0_run0 0 0 4 6 (-109603744591010) true = box12864_1_gram0_right := by decide +kernel

private def box12864_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram0_left.bind (run row12864Orientation.signs 2 0x63b465a4))).map Grid.toRows)
private def box12864_1_gram1_run0 : Option (Grid 12) := box12864_1_gram1_run0Rows.map Grid.ofRows
private theorem box12864_1_gram1_run0_eq : (box12864_1_gram0_left.bind (run row12864Orientation.signs 2 0x63b465a4)) = box12864_1_gram1_run0 := by decide +kernel

private theorem box12864_1_gram1_run : box12864_1_gram0_left.bind (run row12864Orientation.signs 2 0x63b465a4) = box12864_1_gram1_run0 :=
  box12864_1_gram1_run0_eq

private def box12864_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram1_run0 0 0 5 6 (77507760610255) false).map Grid.toRows)
private def box12864_1_gram1_left : Option (Grid 12) := box12864_1_gram1_leftRows.map Grid.ofRows
private theorem box12864_1_gram1_left_eq : splitChild? row12864Orientation.signs box12864_1_gram1_run0 0 0 5 6 (77507760610255) false = box12864_1_gram1_left := by decide +kernel

private def box12864_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram1_run0 0 0 5 6 (77507760610255) true).map Grid.toRows)
private def box12864_1_gram1_right : Option (Grid 12) := box12864_1_gram1_rightRows.map Grid.ofRows
private theorem box12864_1_gram1_right_eq : splitChild? row12864Orientation.signs box12864_1_gram1_run0 0 0 5 6 (77507760610255) true = box12864_1_gram1_right := by decide +kernel

private theorem box12864_1_gram2_run : box12864_1_gram1_left.bind (run row12864Orientation.signs 0 0x0) = box12864_1_gram1_left :=
  run_from_zero row12864Orientation.signs 0 box12864_1_gram1_left

private def box12864_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram1_left 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box12864_1_gram2_left : Option (Grid 12) := box12864_1_gram2_leftRows.map Grid.ofRows
private theorem box12864_1_gram2_left_eq : splitChild? row12864Orientation.signs box12864_1_gram1_left 0 0 4 6 (-157065249771695) false = box12864_1_gram2_left := by decide +kernel

private def box12864_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram1_left 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box12864_1_gram2_right : Option (Grid 12) := box12864_1_gram2_rightRows.map Grid.ofRows
private theorem box12864_1_gram2_right_eq : splitChild? row12864Orientation.signs box12864_1_gram1_left 0 0 4 6 (-157065249771695) true = box12864_1_gram2_right := by decide +kernel

private def box12864_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram2_left.bind (run row12864Orientation.signs 3 0x605465b2b264))).map Grid.toRows)
private def box12864_1_gram3_run0 : Option (Grid 12) := box12864_1_gram3_run0Rows.map Grid.ofRows
private theorem box12864_1_gram3_run0_eq : (box12864_1_gram2_left.bind (run row12864Orientation.signs 3 0x605465b2b264)) = box12864_1_gram3_run0 := by decide +kernel

private theorem box12864_1_gram3_run : box12864_1_gram2_left.bind (run row12864Orientation.signs 3 0x605465b2b264) = box12864_1_gram3_run0 :=
  box12864_1_gram3_run0_eq

def box12864_1_gram3 : Tree 12 := .close 3 0x605465b2b264
private theorem box12864_1_gram3_checked : box12864_1_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_1_gram3_run (by decide +kernel)

private def box12864_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram2_right.bind (run row12864Orientation.signs 14 0x61a7a694a921213032102176619491a272a12130321021766194a964))).map Grid.toRows)
private def box12864_1_gram4_run0 : Option (Grid 12) := box12864_1_gram4_run0Rows.map Grid.ofRows
private theorem box12864_1_gram4_run0_eq : (box12864_1_gram2_right.bind (run row12864Orientation.signs 14 0x61a7a694a921213032102176619491a272a12130321021766194a964)) = box12864_1_gram4_run0 := by decide +kernel

private theorem box12864_1_gram4_run : box12864_1_gram2_right.bind (run row12864Orientation.signs 14 0x61a7a694a921213032102176619491a272a12130321021766194a964) = box12864_1_gram4_run0 :=
  box12864_1_gram4_run0_eq

def box12864_1_gram4 : Tree 12 := .close 14 0x61a7a694a921213032102176619491a272a12130321021766194a964
private theorem box12864_1_gram4_checked : box12864_1_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box12864_1_gram4_run (by decide +kernel)

def box12864_1_gram2 : Tree 12 := .split 0 0x0 4 6 (-157065249771695) box12864_1_gram3 box12864_1_gram4
private theorem box12864_1_gram2_checked : box12864_1_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_1_gram2_run box12864_1_gram2_left_eq box12864_1_gram2_right_eq box12864_1_gram3_checked box12864_1_gram4_checked

private def box12864_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram1_right.bind (run row12864Orientation.signs 30 0x321021767265326575a46194536463546453654391a2536243212130321021a9427674a575a4a964a67174a5649575a465a46194536464957465a654))).map Grid.toRows)
private def box12864_1_gram5_run0 : Option (Grid 12) := box12864_1_gram5_run0Rows.map Grid.ofRows
private theorem box12864_1_gram5_run0_eq : (box12864_1_gram1_right.bind (run row12864Orientation.signs 30 0x321021767265326575a46194536463546453654391a2536243212130321021a9427674a575a4a964a67174a5649575a465a46194536464957465a654)) = box12864_1_gram5_run0 := by decide +kernel

private theorem box12864_1_gram5_run : box12864_1_gram1_right.bind (run row12864Orientation.signs 30 0x321021767265326575a46194536463546453654391a2536243212130321021a9427674a575a4a964a67174a5649575a465a46194536464957465a654) = box12864_1_gram5_run0 :=
  box12864_1_gram5_run0_eq

def box12864_1_gram5 : Tree 12 := .close 30 0x321021767265326575a46194536463546453654391a2536243212130321021a9427674a575a4a964a67174a5649575a465a46194536464957465a654
private theorem box12864_1_gram5_checked : box12864_1_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_1_gram5_run (by decide +kernel)

def box12864_1_gram1 : Tree 12 := .split 2 0x63b465a4 5 6 (77507760610255) box12864_1_gram2 box12864_1_gram5
private theorem box12864_1_gram1_checked : box12864_1_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_1_gram1_run box12864_1_gram1_left_eq box12864_1_gram1_right_eq box12864_1_gram2_checked box12864_1_gram5_checked

private theorem box12864_1_gram6_run : box12864_1_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_1_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_1_gram0_right

private def box12864_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram0_right 0 0 5 6 (104140002608185) false).map Grid.toRows)
private def box12864_1_gram6_left : Option (Grid 12) := box12864_1_gram6_leftRows.map Grid.ofRows
private theorem box12864_1_gram6_left_eq : splitChild? row12864Orientation.signs box12864_1_gram0_right 0 0 5 6 (104140002608185) false = box12864_1_gram6_left := by decide +kernel

private def box12864_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram0_right 0 0 5 6 (104140002608185) true).map Grid.toRows)
private def box12864_1_gram6_right : Option (Grid 12) := box12864_1_gram6_rightRows.map Grid.ofRows
private theorem box12864_1_gram6_right_eq : splitChild? row12864Orientation.signs box12864_1_gram0_right 0 0 5 6 (104140002608185) true = box12864_1_gram6_right := by decide +kernel

private theorem box12864_1_gram7_run : box12864_1_gram6_left.bind (run row12864Orientation.signs 0 0x0) = box12864_1_gram6_left :=
  run_from_zero row12864Orientation.signs 0 box12864_1_gram6_left

private def box12864_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram6_left 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box12864_1_gram7_left : Option (Grid 12) := box12864_1_gram7_leftRows.map Grid.ofRows
private theorem box12864_1_gram7_left_eq : splitChild? row12864Orientation.signs box12864_1_gram6_left 0 0 4 6 (-62142239410325) false = box12864_1_gram7_left := by decide +kernel

private def box12864_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram6_left 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box12864_1_gram7_right : Option (Grid 12) := box12864_1_gram7_rightRows.map Grid.ofRows
private theorem box12864_1_gram7_right_eq : splitChild? row12864Orientation.signs box12864_1_gram6_left 0 0 4 6 (-62142239410325) true = box12864_1_gram7_right := by decide +kernel

private theorem box12864_1_gram8_run : box12864_1_gram7_left.bind (run row12864Orientation.signs 0 0x0) = box12864_1_gram7_left :=
  run_from_zero row12864Orientation.signs 0 box12864_1_gram7_left

private def box12864_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram7_left 0 0 5 6 (59410368418912) false).map Grid.toRows)
private def box12864_1_gram8_left : Option (Grid 12) := box12864_1_gram8_leftRows.map Grid.ofRows
private theorem box12864_1_gram8_left_eq : splitChild? row12864Orientation.signs box12864_1_gram7_left 0 0 5 6 (59410368418912) false = box12864_1_gram8_left := by decide +kernel

private def box12864_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram7_left 0 0 5 6 (59410368418912) true).map Grid.toRows)
private def box12864_1_gram8_right : Option (Grid 12) := box12864_1_gram8_rightRows.map Grid.ofRows
private theorem box12864_1_gram8_right_eq : splitChild? row12864Orientation.signs box12864_1_gram7_left 0 0 5 6 (59410368418912) true = box12864_1_gram8_right := by decide +kernel

private def box12864_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_1_gram9_run0 : Option (Grid 12) := box12864_1_gram9_run0Rows.map Grid.ofRows
private theorem box12864_1_gram9_run0_eq : (box12864_1_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_1_gram9_run0 := by decide +kernel

private theorem box12864_1_gram9_run : box12864_1_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_1_gram9_run0 :=
  box12864_1_gram9_run0_eq

def box12864_1_gram9 : Tree 12 := .close 2 0xb652b265
private theorem box12864_1_gram9_checked : box12864_1_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_1_gram9_run (by decide +kernel)

private def box12864_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram8_right.bind (run row12864Orientation.signs 3 0x91a2a964a654))).map Grid.toRows)
private def box12864_1_gram10_run0 : Option (Grid 12) := box12864_1_gram10_run0Rows.map Grid.ofRows
private theorem box12864_1_gram10_run0_eq : (box12864_1_gram8_right.bind (run row12864Orientation.signs 3 0x91a2a964a654)) = box12864_1_gram10_run0 := by decide +kernel

private theorem box12864_1_gram10_run : box12864_1_gram8_right.bind (run row12864Orientation.signs 3 0x91a2a964a654) = box12864_1_gram10_run0 :=
  box12864_1_gram10_run0_eq

private def box12864_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram10_run0 0 0 4 6 (-85872992000668) false).map Grid.toRows)
private def box12864_1_gram10_left : Option (Grid 12) := box12864_1_gram10_leftRows.map Grid.ofRows
private theorem box12864_1_gram10_left_eq : splitChild? row12864Orientation.signs box12864_1_gram10_run0 0 0 4 6 (-85872992000668) false = box12864_1_gram10_left := by decide +kernel

private def box12864_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram10_run0 0 0 4 6 (-85872992000668) true).map Grid.toRows)
private def box12864_1_gram10_right : Option (Grid 12) := box12864_1_gram10_rightRows.map Grid.ofRows
private theorem box12864_1_gram10_right_eq : splitChild? row12864Orientation.signs box12864_1_gram10_run0 0 0 4 6 (-85872992000668) true = box12864_1_gram10_right := by decide +kernel

private def box12864_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram10_left.bind (run row12864Orientation.signs 18 0x312021a6a29595a4a6946194a964916461a26152a671a9212130321021a96194a964a654))).map Grid.toRows)
private def box12864_1_gram11_run0 : Option (Grid 12) := box12864_1_gram11_run0Rows.map Grid.ofRows
private theorem box12864_1_gram11_run0_eq : (box12864_1_gram10_left.bind (run row12864Orientation.signs 18 0x312021a6a29595a4a6946194a964916461a26152a671a9212130321021a96194a964a654)) = box12864_1_gram11_run0 := by decide +kernel

private theorem box12864_1_gram11_run : box12864_1_gram10_left.bind (run row12864Orientation.signs 18 0x312021a6a29595a4a6946194a964916461a26152a671a9212130321021a96194a964a654) = box12864_1_gram11_run0 :=
  box12864_1_gram11_run0_eq

def box12864_1_gram11 : Tree 12 := .close 18 0x312021a6a29595a4a6946194a964916461a26152a671a9212130321021a96194a964a654
private theorem box12864_1_gram11_checked : box12864_1_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_1_gram11_run (by decide +kernel)

private def box12864_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram10_right.bind (run row12864Orientation.signs 16 0x312021a6a29595a4a96461a26152a671a921213032102176619491a2a964a654))).map Grid.toRows)
private def box12864_1_gram12_run0 : Option (Grid 12) := box12864_1_gram12_run0Rows.map Grid.ofRows
private theorem box12864_1_gram12_run0_eq : (box12864_1_gram10_right.bind (run row12864Orientation.signs 16 0x312021a6a29595a4a96461a26152a671a921213032102176619491a2a964a654)) = box12864_1_gram12_run0 := by decide +kernel

private theorem box12864_1_gram12_run : box12864_1_gram10_right.bind (run row12864Orientation.signs 16 0x312021a6a29595a4a96461a26152a671a921213032102176619491a2a964a654) = box12864_1_gram12_run0 :=
  box12864_1_gram12_run0_eq

def box12864_1_gram12 : Tree 12 := .close 16 0x312021a6a29595a4a96461a26152a671a921213032102176619491a2a964a654
private theorem box12864_1_gram12_checked : box12864_1_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box12864_1_gram12_run (by decide +kernel)

def box12864_1_gram10 : Tree 12 := .split 3 0x91a2a964a654 4 6 (-85872992000668) box12864_1_gram11 box12864_1_gram12
private theorem box12864_1_gram10_checked : box12864_1_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_1_gram10_run box12864_1_gram10_left_eq box12864_1_gram10_right_eq box12864_1_gram11_checked box12864_1_gram12_checked

def box12864_1_gram8 : Tree 12 := .split 0 0x0 5 6 (59410368418912) box12864_1_gram9 box12864_1_gram10
private theorem box12864_1_gram8_checked : box12864_1_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box12864_1_gram8_run box12864_1_gram8_left_eq box12864_1_gram8_right_eq box12864_1_gram9_checked box12864_1_gram10_checked

private theorem box12864_1_gram13_run : box12864_1_gram7_right.bind (run row12864Orientation.signs 0 0x0) = box12864_1_gram7_right :=
  run_from_zero row12864Orientation.signs 0 box12864_1_gram7_right

private def box12864_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram7_right 0 0 5 6 (59410368418912) false).map Grid.toRows)
private def box12864_1_gram13_left : Option (Grid 12) := box12864_1_gram13_leftRows.map Grid.ofRows
private theorem box12864_1_gram13_left_eq : splitChild? row12864Orientation.signs box12864_1_gram7_right 0 0 5 6 (59410368418912) false = box12864_1_gram13_left := by decide +kernel

private def box12864_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram7_right 0 0 5 6 (59410368418912) true).map Grid.toRows)
private def box12864_1_gram13_right : Option (Grid 12) := box12864_1_gram13_rightRows.map Grid.ofRows
private theorem box12864_1_gram13_right_eq : splitChild? row12864Orientation.signs box12864_1_gram7_right 0 0 5 6 (59410368418912) true = box12864_1_gram13_right := by decide +kernel

private def box12864_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_1_gram14_run0 : Option (Grid 12) := box12864_1_gram14_run0Rows.map Grid.ofRows
private theorem box12864_1_gram14_run0_eq : (box12864_1_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_1_gram14_run0 := by decide +kernel

private theorem box12864_1_gram14_run : box12864_1_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_1_gram14_run0 :=
  box12864_1_gram14_run0_eq

def box12864_1_gram14 : Tree 12 := .close 2 0xb652b265
private theorem box12864_1_gram14_checked : box12864_1_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box12864_1_gram14_run (by decide +kernel)

private def box12864_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram13_right.bind (run row12864Orientation.signs 18 0x3241403121304320324140312130432032414031213032412130b9523241432042b6b265))).map Grid.toRows)
private def box12864_1_gram15_run0 : Option (Grid 12) := box12864_1_gram15_run0Rows.map Grid.ofRows
private theorem box12864_1_gram15_run0_eq : (box12864_1_gram13_right.bind (run row12864Orientation.signs 18 0x3241403121304320324140312130432032414031213032412130b9523241432042b6b265)) = box12864_1_gram15_run0 := by decide +kernel

private theorem box12864_1_gram15_run : box12864_1_gram13_right.bind (run row12864Orientation.signs 18 0x3241403121304320324140312130432032414031213032412130b9523241432042b6b265) = box12864_1_gram15_run0 :=
  box12864_1_gram15_run0_eq

private def box12864_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram15_run0 0 0 4 6 (-38411486819983) false).map Grid.toRows)
private def box12864_1_gram15_left : Option (Grid 12) := box12864_1_gram15_leftRows.map Grid.ofRows
private theorem box12864_1_gram15_left_eq : splitChild? row12864Orientation.signs box12864_1_gram15_run0 0 0 4 6 (-38411486819983) false = box12864_1_gram15_left := by decide +kernel

private def box12864_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram15_run0 0 0 4 6 (-38411486819983) true).map Grid.toRows)
private def box12864_1_gram15_right : Option (Grid 12) := box12864_1_gram15_rightRows.map Grid.ofRows
private theorem box12864_1_gram15_right_eq : splitChild? row12864Orientation.signs box12864_1_gram15_run0 0 0 4 6 (-38411486819983) true = box12864_1_gram15_right := by decide +kernel

private def box12864_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram15_left.bind (run row12864Orientation.signs 32 0x65212130321061a751a621a6a2b5b26565a46194ba64a164516491a2a671213061a7b46565a46194a964617391a2a67132412130612063a742656194a65491a23241a3212130))).map Grid.toRows)
private def box12864_1_gram16_run0 : Option (Grid 12) := box12864_1_gram16_run0Rows.map Grid.ofRows
private theorem box12864_1_gram16_run0_eq : (box12864_1_gram15_left.bind (run row12864Orientation.signs 32 0x65212130321061a751a621a6a2b5b26565a46194ba64a164516491a2a671213061a7b46565a46194a964617391a2a67132412130612063a742656194a65491a23241a3212130)) = box12864_1_gram16_run0 := by decide +kernel

private def box12864_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram16_run0.bind (run row12864Orientation.signs 3 0x652121303210))).map Grid.toRows)
private def box12864_1_gram16_run32 : Option (Grid 12) := box12864_1_gram16_run32Rows.map Grid.ofRows
private theorem box12864_1_gram16_run32_eq : (box12864_1_gram16_run0.bind (run row12864Orientation.signs 3 0x652121303210)) = box12864_1_gram16_run32 := by decide +kernel

private theorem box12864_1_gram16_run : box12864_1_gram15_left.bind (run row12864Orientation.signs 35 0x65212130321061a751a621a6a2b5b26565a46194ba64a164516491a2a671213061a7b46565a46194a964617391a2a67132412130612063a742656194a65491a23241a3212130) = box12864_1_gram16_run32 :=
  run_from_eq row12864Orientation.signs 32 3 0x65212130321061a751a621a6a2b5b26565a46194ba64a164516491a2a671213061a7b46565a46194a964617391a2a67132412130612063a742656194a65491a23241a3212130 box12864_1_gram16_run0_eq (box12864_1_gram16_run32_eq)

def box12864_1_gram16 : Tree 12 := .close 35 0x65212130321061a751a621a6a2b5b26565a46194ba64a164516491a2a671213061a7b46565a46194a964617391a2a67132412130612063a742656194a65491a23241a3212130
private theorem box12864_1_gram16_checked : box12864_1_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box12864_1_gram16_run (by decide +kernel)

private def box12864_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram15_right.bind (run row12864Orientation.signs 32 0x8571875185b0859090b8b0989065516487b3b0436043b062506275a1604140314021b340634021402130432051b79076b364b164a1646043b1a2b06270623241904160414031402121402130432063a761a797646173604391a232414031a32140212130432063a742656194a65432414031a32121304320))).map Grid.toRows)
private def box12864_1_gram17_run0 : Option (Grid 12) := box12864_1_gram17_run0Rows.map Grid.ofRows
private theorem box12864_1_gram17_run0_eq : (box12864_1_gram15_right.bind (run row12864Orientation.signs 32 0x8571875185b0859090b8b0989065516487b3b0436043b062506275a1604140314021b340634021402130432051b79076b364b164a1646043b1a2b06270623241904160414031402121402130432063a761a797646173604391a232414031a32140212130432063a742656194a65432414031a32121304320)) = box12864_1_gram17_run0 := by decide +kernel

private def box12864_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram17_run0.bind (run row12864Orientation.signs 28 0x8571875185b0859090b8b0989065516487b3b0436043b062506275a1604140314021b340634021402130432051b79076b364b164a1646043))).map Grid.toRows)
private def box12864_1_gram17_run32 : Option (Grid 12) := box12864_1_gram17_run32Rows.map Grid.ofRows
private theorem box12864_1_gram17_run32_eq : (box12864_1_gram17_run0.bind (run row12864Orientation.signs 28 0x8571875185b0859090b8b0989065516487b3b0436043b062506275a1604140314021b340634021402130432051b79076b364b164a1646043)) = box12864_1_gram17_run32 := by decide +kernel

private theorem box12864_1_gram17_run : box12864_1_gram15_right.bind (run row12864Orientation.signs 60 0x8571875185b0859090b8b0989065516487b3b0436043b062506275a1604140314021b340634021402130432051b79076b364b164a1646043b1a2b06270623241904160414031402121402130432063a761a797646173604391a232414031a32140212130432063a742656194a65432414031a32121304320) = box12864_1_gram17_run32 :=
  run_from_eq row12864Orientation.signs 32 28 0x8571875185b0859090b8b0989065516487b3b0436043b062506275a1604140314021b340634021402130432051b79076b364b164a1646043b1a2b06270623241904160414031402121402130432063a761a797646173604391a232414031a32140212130432063a742656194a65432414031a32121304320 box12864_1_gram17_run0_eq (box12864_1_gram17_run32_eq)

def box12864_1_gram17 : Tree 12 := .close 60 0x8571875185b0859090b8b0989065516487b3b0436043b062506275a1604140314021b340634021402130432051b79076b364b164a1646043b1a2b06270623241904160414031402121402130432063a761a797646173604391a232414031a32140212130432063a742656194a65432414031a32121304320
private theorem box12864_1_gram17_checked : box12864_1_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box12864_1_gram17_run (by decide +kernel)

def box12864_1_gram15 : Tree 12 := .split 18 0x3241403121304320324140312130432032414031213032412130b9523241432042b6b265 4 6 (-38411486819983) box12864_1_gram16 box12864_1_gram17
private theorem box12864_1_gram15_checked : box12864_1_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box12864_1_gram15_run box12864_1_gram15_left_eq box12864_1_gram15_right_eq box12864_1_gram16_checked box12864_1_gram17_checked

def box12864_1_gram13 : Tree 12 := .split 0 0x0 5 6 (59410368418912) box12864_1_gram14 box12864_1_gram15
private theorem box12864_1_gram13_checked : box12864_1_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box12864_1_gram13_run box12864_1_gram13_left_eq box12864_1_gram13_right_eq box12864_1_gram14_checked box12864_1_gram15_checked

def box12864_1_gram7 : Tree 12 := .split 0 0x0 4 6 (-62142239410325) box12864_1_gram8 box12864_1_gram13
private theorem box12864_1_gram7_checked : box12864_1_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box12864_1_gram7_run box12864_1_gram7_left_eq box12864_1_gram7_right_eq box12864_1_gram8_checked box12864_1_gram13_checked

private def box12864_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram6_right.bind (run row12864Orientation.signs 2 0x86956052))).map Grid.toRows)
private def box12864_1_gram18_run0 : Option (Grid 12) := box12864_1_gram18_run0Rows.map Grid.ofRows
private theorem box12864_1_gram18_run0_eq : (box12864_1_gram6_right.bind (run row12864Orientation.signs 2 0x86956052)) = box12864_1_gram18_run0 := by decide +kernel

private theorem box12864_1_gram18_run : box12864_1_gram6_right.bind (run row12864Orientation.signs 2 0x86956052) = box12864_1_gram18_run0 :=
  box12864_1_gram18_run0_eq

private def box12864_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram18_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box12864_1_gram18_left : Option (Grid 12) := box12864_1_gram18_leftRows.map Grid.ofRows
private theorem box12864_1_gram18_left_eq : splitChild? row12864Orientation.signs box12864_1_gram18_run0 0 0 4 6 (-62142239410325) false = box12864_1_gram18_left := by decide +kernel

private def box12864_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram18_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box12864_1_gram18_right : Option (Grid 12) := box12864_1_gram18_rightRows.map Grid.ofRows
private theorem box12864_1_gram18_right_eq : splitChild? row12864Orientation.signs box12864_1_gram18_run0 0 0 4 6 (-62142239410325) true = box12864_1_gram18_right := by decide +kernel

private def box12864_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram18_left.bind (run row12864Orientation.signs 22 0x654353626352432121303210217643656194635491a2536272a12130321021a9426563b465a4a9645364a654))).map Grid.toRows)
private def box12864_1_gram19_run0 : Option (Grid 12) := box12864_1_gram19_run0Rows.map Grid.ofRows
private theorem box12864_1_gram19_run0_eq : (box12864_1_gram18_left.bind (run row12864Orientation.signs 22 0x654353626352432121303210217643656194635491a2536272a12130321021a9426563b465a4a9645364a654)) = box12864_1_gram19_run0 := by decide +kernel

private theorem box12864_1_gram19_run : box12864_1_gram18_left.bind (run row12864Orientation.signs 22 0x654353626352432121303210217643656194635491a2536272a12130321021a9426563b465a4a9645364a654) = box12864_1_gram19_run0 :=
  box12864_1_gram19_run0_eq

def box12864_1_gram19 : Tree 12 := .close 22 0x654353626352432121303210217643656194635491a2536272a12130321021a9426563b465a4a9645364a654
private theorem box12864_1_gram19_checked : box12864_1_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box12864_1_gram19_run (by decide +kernel)

private def box12864_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram18_right.bind (run row12864Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box12864_1_gram20_run0 : Option (Grid 12) := box12864_1_gram20_run0Rows.map Grid.ofRows
private theorem box12864_1_gram20_run0_eq : (box12864_1_gram18_right.bind (run row12864Orientation.signs 1 0x65a4)) = box12864_1_gram20_run0 := by decide +kernel

private theorem box12864_1_gram20_run : box12864_1_gram18_right.bind (run row12864Orientation.signs 1 0x65a4) = box12864_1_gram20_run0 :=
  box12864_1_gram20_run0_eq

private def box12864_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram20_run0 0 0 5 6 (141543404007839) false).map Grid.toRows)
private def box12864_1_gram20_left : Option (Grid 12) := box12864_1_gram20_leftRows.map Grid.ofRows
private theorem box12864_1_gram20_left_eq : splitChild? row12864Orientation.signs box12864_1_gram20_run0 0 0 5 6 (141543404007839) false = box12864_1_gram20_left := by decide +kernel

private def box12864_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram20_run0 0 0 5 6 (141543404007839) true).map Grid.toRows)
private def box12864_1_gram20_right : Option (Grid 12) := box12864_1_gram20_rightRows.map Grid.ofRows
private theorem box12864_1_gram20_right_eq : splitChild? row12864Orientation.signs box12864_1_gram20_run0 0 0 5 6 (141543404007839) true = box12864_1_gram20_right := by decide +kernel

private def box12864_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram20_left.bind (run row12864Orientation.signs 4 0xb1a285b682b6b265))).map Grid.toRows)
private def box12864_1_gram21_run0 : Option (Grid 12) := box12864_1_gram21_run0Rows.map Grid.ofRows
private theorem box12864_1_gram21_run0_eq : (box12864_1_gram20_left.bind (run row12864Orientation.signs 4 0xb1a285b682b6b265)) = box12864_1_gram21_run0 := by decide +kernel

private theorem box12864_1_gram21_run : box12864_1_gram20_left.bind (run row12864Orientation.signs 4 0xb1a285b682b6b265) = box12864_1_gram21_run0 :=
  box12864_1_gram21_run0_eq

private def box12864_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram21_run0 0 0 4 6 (-38411486819983) false).map Grid.toRows)
private def box12864_1_gram21_left : Option (Grid 12) := box12864_1_gram21_leftRows.map Grid.ofRows
private theorem box12864_1_gram21_left_eq : splitChild? row12864Orientation.signs box12864_1_gram21_run0 0 0 4 6 (-38411486819983) false = box12864_1_gram21_left := by decide +kernel

private def box12864_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_1_gram21_run0 0 0 4 6 (-38411486819983) true).map Grid.toRows)
private def box12864_1_gram21_right : Option (Grid 12) := box12864_1_gram21_rightRows.map Grid.ofRows
private theorem box12864_1_gram21_right_eq : splitChild? row12864Orientation.signs box12864_1_gram21_run0 0 0 4 6 (-38411486819983) true = box12864_1_gram21_right := by decide +kernel

private def box12864_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram21_left.bind (run row12864Orientation.signs 20 0x3162635261522130321051b721a66194b1a291a261a25362a67121303210217661b461945364a654))).map Grid.toRows)
private def box12864_1_gram22_run0 : Option (Grid 12) := box12864_1_gram22_run0Rows.map Grid.ofRows
private theorem box12864_1_gram22_run0_eq : (box12864_1_gram21_left.bind (run row12864Orientation.signs 20 0x3162635261522130321051b721a66194b1a291a261a25362a67121303210217661b461945364a654)) = box12864_1_gram22_run0 := by decide +kernel

private theorem box12864_1_gram22_run : box12864_1_gram21_left.bind (run row12864Orientation.signs 20 0x3162635261522130321051b721a66194b1a291a261a25362a67121303210217661b461945364a654) = box12864_1_gram22_run0 :=
  box12864_1_gram22_run0_eq

def box12864_1_gram22 : Tree 12 := .close 20 0x3162635261522130321051b721a66194b1a291a261a25362a67121303210217661b461945364a654
private theorem box12864_1_gram22_checked : box12864_1_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_1_gram22_run (by decide +kernel)

private def box12864_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram21_right.bind (run row12864Orientation.signs 32 0x30755073705353627062506275a1758063405120321085b686b58695218385738753604381a253627062506275a172a132418231403121402130432051b763956043b1a281a253623241403140212130432063958273756253623241403121304320639553623241403121304320426587b3a892324140314320a8b742b6a9645364))).map Grid.toRows)
private def box12864_1_gram23_run0 : Option (Grid 12) := box12864_1_gram23_run0Rows.map Grid.ofRows
private theorem box12864_1_gram23_run0_eq : (box12864_1_gram21_right.bind (run row12864Orientation.signs 32 0x30755073705353627062506275a1758063405120321085b686b58695218385738753604381a253627062506275a172a132418231403121402130432051b763956043b1a281a253623241403140212130432063958273756253623241403121304320639553623241403121304320426587b3a892324140314320a8b742b6a9645364)) = box12864_1_gram23_run0 := by decide +kernel

private def box12864_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram23_run0.bind (run row12864Orientation.signs 32 0x30755073705353627062506275a1758063405120321085b686b58695218385738753604381a253627062506275a172a132418231403121402130432051b763956043))).map Grid.toRows)
private def box12864_1_gram23_run32 : Option (Grid 12) := box12864_1_gram23_run32Rows.map Grid.ofRows
private theorem box12864_1_gram23_run32_eq : (box12864_1_gram23_run0.bind (run row12864Orientation.signs 32 0x30755073705353627062506275a1758063405120321085b686b58695218385738753604381a253627062506275a172a132418231403121402130432051b763956043)) = box12864_1_gram23_run32 := by decide +kernel

private def box12864_1_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram23_run32.bind (run row12864Orientation.signs 1 0x3075))).map Grid.toRows)
private def box12864_1_gram23_run64 : Option (Grid 12) := box12864_1_gram23_run64Rows.map Grid.ofRows
private theorem box12864_1_gram23_run64_eq : (box12864_1_gram23_run32.bind (run row12864Orientation.signs 1 0x3075)) = box12864_1_gram23_run64 := by decide +kernel

private theorem box12864_1_gram23_run : box12864_1_gram21_right.bind (run row12864Orientation.signs 65 0x30755073705353627062506275a1758063405120321085b686b58695218385738753604381a253627062506275a172a132418231403121402130432051b763956043b1a281a253623241403140212130432063958273756253623241403121304320639553623241403121304320426587b3a892324140314320a8b742b6a9645364) = box12864_1_gram23_run64 :=
  run_from_eq row12864Orientation.signs 32 33 0x30755073705353627062506275a1758063405120321085b686b58695218385738753604381a253627062506275a172a132418231403121402130432051b763956043b1a281a253623241403140212130432063958273756253623241403121304320639553623241403121304320426587b3a892324140314320a8b742b6a9645364 box12864_1_gram23_run0_eq (run_from_eq row12864Orientation.signs 32 1 0x30755073705353627062506275a1758063405120321085b686b58695218385738753604381a253627062506275a172a132418231403121402130432051b763956043 box12864_1_gram23_run32_eq (box12864_1_gram23_run64_eq))

def box12864_1_gram23 : Tree 12 := .close 65 0x30755073705353627062506275a1758063405120321085b686b58695218385738753604381a253627062506275a172a132418231403121402130432051b763956043b1a281a253623241403140212130432063958273756253623241403121304320639553623241403121304320426587b3a892324140314320a8b742b6a9645364
private theorem box12864_1_gram23_checked : box12864_1_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_1_gram23_run (by decide +kernel)

def box12864_1_gram21 : Tree 12 := .split 4 0xb1a285b682b6b265 4 6 (-38411486819983) box12864_1_gram22 box12864_1_gram23
private theorem box12864_1_gram21_checked : box12864_1_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box12864_1_gram21_run box12864_1_gram21_left_eq box12864_1_gram21_right_eq box12864_1_gram22_checked box12864_1_gram23_checked

private def box12864_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_1_gram20_right.bind (run row12864Orientation.signs 30 0x10b8b09881b7b187b18390838173b1a2b3929382b062906260528271823021303210b9872187508785b682b6879672b5b2a5869593759765b2657562))).map Grid.toRows)
private def box12864_1_gram24_run0 : Option (Grid 12) := box12864_1_gram24_run0Rows.map Grid.ofRows
private theorem box12864_1_gram24_run0_eq : (box12864_1_gram20_right.bind (run row12864Orientation.signs 30 0x10b8b09881b7b187b18390838173b1a2b3929382b062906260528271823021303210b9872187508785b682b6879672b5b2a5869593759765b2657562)) = box12864_1_gram24_run0 := by decide +kernel

private theorem box12864_1_gram24_run : box12864_1_gram20_right.bind (run row12864Orientation.signs 30 0x10b8b09881b7b187b18390838173b1a2b3929382b062906260528271823021303210b9872187508785b682b6879672b5b2a5869593759765b2657562) = box12864_1_gram24_run0 :=
  box12864_1_gram24_run0_eq

def box12864_1_gram24 : Tree 12 := .close 30 0x10b8b09881b7b187b18390838173b1a2b3929382b062906260528271823021303210b9872187508785b682b6879672b5b2a5869593759765b2657562
private theorem box12864_1_gram24_checked : box12864_1_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box12864_1_gram24_run (by decide +kernel)

def box12864_1_gram20 : Tree 12 := .split 1 0x65a4 5 6 (141543404007839) box12864_1_gram21 box12864_1_gram24
private theorem box12864_1_gram20_checked : box12864_1_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box12864_1_gram20_run box12864_1_gram20_left_eq box12864_1_gram20_right_eq box12864_1_gram21_checked box12864_1_gram24_checked

def box12864_1_gram18 : Tree 12 := .split 2 0x86956052 4 6 (-62142239410325) box12864_1_gram19 box12864_1_gram20
private theorem box12864_1_gram18_checked : box12864_1_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_1_gram18_run box12864_1_gram18_left_eq box12864_1_gram18_right_eq box12864_1_gram19_checked box12864_1_gram20_checked

def box12864_1_gram6 : Tree 12 := .split 0 0x0 5 6 (104140002608185) box12864_1_gram7 box12864_1_gram18
private theorem box12864_1_gram6_checked : box12864_1_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_1_gram6_run box12864_1_gram6_left_eq box12864_1_gram6_right_eq box12864_1_gram7_checked box12864_1_gram18_checked

def box12864_1_gram0 : Tree 12 := .split 17 0x42baba7591a272a12130321075ba40312130321085b743b7829563b4b17321303210 4 6 (-109603744591010) box12864_1_gram1 box12864_1_gram6
private theorem box12864_1_gram0_checked : box12864_1_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_1_start = true :=
  Tree.checkToFrom_split_eq box12864_1_gram0_run box12864_1_gram0_left_eq box12864_1_gram0_right_eq box12864_1_gram1_checked box12864_1_gram6_checked

def box12864_1 : CoherenceTree 12 := .box box12864_1_gram0

theorem box12864_1_checked : box12864_1.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12864_1_gram0)
    box12864_1_start_eq box12864_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
