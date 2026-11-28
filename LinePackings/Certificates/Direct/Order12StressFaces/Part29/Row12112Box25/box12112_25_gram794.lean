module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram793_left.bind (run row12112Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box12112_25_gram794_run0 : Option (Grid 12) := box12112_25_gram794_run0Rows.map Grid.ofRows
private theorem box12112_25_gram794_run0_eq : (box12112_25_gram793_left.bind (run row12112Orientation.signs 2 0x65828652)) = box12112_25_gram794_run0 := by decide +kernel

private theorem box12112_25_gram794_run : box12112_25_gram793_left.bind (run row12112Orientation.signs 2 0x65828652) = box12112_25_gram794_run0 :=
  box12112_25_gram794_run0_eq

private def box12112_25_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram794_run0 0 0 3 6 (90524212283026) false).map Grid.toRows)
private def box12112_25_gram794_left : Option (Grid 12) := box12112_25_gram794_leftRows.map Grid.ofRows
private theorem box12112_25_gram794_left_eq : splitChild? row12112Orientation.signs box12112_25_gram794_run0 0 0 3 6 (90524212283026) false = box12112_25_gram794_left := by decide +kernel

private def box12112_25_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram794_run0 0 0 3 6 (90524212283026) true).map Grid.toRows)
private def box12112_25_gram794_right : Option (Grid 12) := box12112_25_gram794_rightRows.map Grid.ofRows
private theorem box12112_25_gram794_right_eq : splitChild? row12112Orientation.signs box12112_25_gram794_run0 0 0 3 6 (90524212283026) true = box12112_25_gram794_right := by decide +kernel

private theorem box12112_25_gram795_run : box12112_25_gram794_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram794_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram794_left

private def box12112_25_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram794_left 0 0 2 8 (-185908604231445) false).map Grid.toRows)
private def box12112_25_gram795_left : Option (Grid 12) := box12112_25_gram795_leftRows.map Grid.ofRows
private theorem box12112_25_gram795_left_eq : splitChild? row12112Orientation.signs box12112_25_gram794_left 0 0 2 8 (-185908604231445) false = box12112_25_gram795_left := by decide +kernel

private def box12112_25_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram794_left 0 0 2 8 (-185908604231445) true).map Grid.toRows)
private def box12112_25_gram795_right : Option (Grid 12) := box12112_25_gram795_rightRows.map Grid.ofRows
private theorem box12112_25_gram795_right_eq : splitChild? row12112Orientation.signs box12112_25_gram794_left 0 0 2 8 (-185908604231445) true = box12112_25_gram795_right := by decide +kernel

private def box12112_25_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram795_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram796_run0 : Option (Grid 12) := box12112_25_gram796_run0Rows.map Grid.ofRows
private theorem box12112_25_gram796_run0_eq : (box12112_25_gram795_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram796_run0 := by decide +kernel

private theorem box12112_25_gram796_run : box12112_25_gram795_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram796_run0 :=
  box12112_25_gram796_run0_eq

def box12112_25_gram796 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram796_checked : box12112_25_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram795_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram796_run (by decide +kernel)

private theorem box12112_25_gram797_run : box12112_25_gram795_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram795_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram795_right

private def box12112_25_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram795_right 0 0 2 3 (47437684943638) false).map Grid.toRows)
private def box12112_25_gram797_left : Option (Grid 12) := box12112_25_gram797_leftRows.map Grid.ofRows
private theorem box12112_25_gram797_left_eq : splitChild? row12112Orientation.signs box12112_25_gram795_right 0 0 2 3 (47437684943638) false = box12112_25_gram797_left := by decide +kernel

private def box12112_25_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram795_right 0 0 2 3 (47437684943638) true).map Grid.toRows)
private def box12112_25_gram797_right : Option (Grid 12) := box12112_25_gram797_rightRows.map Grid.ofRows
private theorem box12112_25_gram797_right_eq : splitChild? row12112Orientation.signs box12112_25_gram795_right 0 0 2 3 (47437684943638) true = box12112_25_gram797_right := by decide +kernel

private def box12112_25_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram797_left.bind (run row12112Orientation.signs 7 0xb173a7b272835162653261322130))).map Grid.toRows)
private def box12112_25_gram798_run0 : Option (Grid 12) := box12112_25_gram798_run0Rows.map Grid.ofRows
private theorem box12112_25_gram798_run0_eq : (box12112_25_gram797_left.bind (run row12112Orientation.signs 7 0xb173a7b272835162653261322130)) = box12112_25_gram798_run0 := by decide +kernel

private theorem box12112_25_gram798_run : box12112_25_gram797_left.bind (run row12112Orientation.signs 7 0xb173a7b272835162653261322130) = box12112_25_gram798_run0 :=
  box12112_25_gram798_run0_eq

private def box12112_25_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram798_run0 0 0 3 6 (78717578518465) false).map Grid.toRows)
private def box12112_25_gram798_left : Option (Grid 12) := box12112_25_gram798_leftRows.map Grid.ofRows
private theorem box12112_25_gram798_left_eq : splitChild? row12112Orientation.signs box12112_25_gram798_run0 0 0 3 6 (78717578518465) false = box12112_25_gram798_left := by decide +kernel

private def box12112_25_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram798_run0 0 0 3 6 (78717578518465) true).map Grid.toRows)
private def box12112_25_gram798_right : Option (Grid 12) := box12112_25_gram798_rightRows.map Grid.ofRows
private theorem box12112_25_gram798_right_eq : splitChild? row12112Orientation.signs box12112_25_gram798_run0 0 0 3 6 (78717578518465) true = box12112_25_gram798_right := by decide +kernel

private theorem box12112_25_gram799_run : box12112_25_gram798_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram798_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram798_left

private def box12112_25_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram798_left 0 0 2 8 (-174567631382848) false).map Grid.toRows)
private def box12112_25_gram799_left : Option (Grid 12) := box12112_25_gram799_leftRows.map Grid.ofRows
private theorem box12112_25_gram799_left_eq : splitChild? row12112Orientation.signs box12112_25_gram798_left 0 0 2 8 (-174567631382848) false = box12112_25_gram799_left := by decide +kernel

private def box12112_25_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram798_left 0 0 2 8 (-174567631382848) true).map Grid.toRows)
private def box12112_25_gram799_right : Option (Grid 12) := box12112_25_gram799_rightRows.map Grid.ofRows
private theorem box12112_25_gram799_right_eq : splitChild? row12112Orientation.signs box12112_25_gram798_left 0 0 2 8 (-174567631382848) true = box12112_25_gram799_right := by decide +kernel

private def box12112_25_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram799_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram800_run0 : Option (Grid 12) := box12112_25_gram800_run0Rows.map Grid.ofRows
private theorem box12112_25_gram800_run0_eq : (box12112_25_gram799_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram800_run0 := by decide +kernel

private theorem box12112_25_gram800_run : box12112_25_gram799_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram800_run0 :=
  box12112_25_gram800_run0_eq

def box12112_25_gram800 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram800_checked : box12112_25_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram799_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram800_run (by decide +kernel)

private def box12112_25_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram799_right.bind (run row12112Orientation.signs 20 0x72857563b26376b2b372b362a3b772857563b26376b2b372b263b372b263b37272857563b2637632))).map Grid.toRows)
private def box12112_25_gram801_run0 : Option (Grid 12) := box12112_25_gram801_run0Rows.map Grid.ofRows
private theorem box12112_25_gram801_run0_eq : (box12112_25_gram799_right.bind (run row12112Orientation.signs 20 0x72857563b26376b2b372b362a3b772857563b26376b2b372b263b372b263b37272857563b2637632)) = box12112_25_gram801_run0 := by decide +kernel

private theorem box12112_25_gram801_run : box12112_25_gram799_right.bind (run row12112Orientation.signs 20 0x72857563b26376b2b372b362a3b772857563b26376b2b372b263b372b263b37272857563b2637632) = box12112_25_gram801_run0 :=
  box12112_25_gram801_run0_eq

private def box12112_25_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram801_run0 0 0 2 3 (37286334647358) false).map Grid.toRows)
private def box12112_25_gram801_left : Option (Grid 12) := box12112_25_gram801_leftRows.map Grid.ofRows
private theorem box12112_25_gram801_left_eq : splitChild? row12112Orientation.signs box12112_25_gram801_run0 0 0 2 3 (37286334647358) false = box12112_25_gram801_left := by decide +kernel

private def box12112_25_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram801_run0 0 0 2 3 (37286334647358) true).map Grid.toRows)
private def box12112_25_gram801_right : Option (Grid 12) := box12112_25_gram801_rightRows.map Grid.ofRows
private theorem box12112_25_gram801_right_eq : splitChild? row12112Orientation.signs box12112_25_gram801_run0 0 0 2 3 (37286334647358) true = box12112_25_gram801_right := by decide +kernel

private def box12112_25_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram801_left.bind (run row12112Orientation.signs 31 0x325151baa165a6b3b583b8735163b372b362a352a632b5326532b132a132a3b853b8a2b8a8b5a2857285b873b5637563b2635382b372b362653261322130))).map Grid.toRows)
private def box12112_25_gram802_run0 : Option (Grid 12) := box12112_25_gram802_run0Rows.map Grid.ofRows
private theorem box12112_25_gram802_run0_eq : (box12112_25_gram801_left.bind (run row12112Orientation.signs 31 0x325151baa165a6b3b583b8735163b372b362a352a632b5326532b132a132a3b853b8a2b8a8b5a2857285b873b5637563b2635382b372b362653261322130)) = box12112_25_gram802_run0 := by decide +kernel

private theorem box12112_25_gram802_run : box12112_25_gram801_left.bind (run row12112Orientation.signs 31 0x325151baa165a6b3b583b8735163b372b362a352a632b5326532b132a132a3b853b8a2b8a8b5a2857285b873b5637563b2635382b372b362653261322130) = box12112_25_gram802_run0 :=
  box12112_25_gram802_run0_eq

def box12112_25_gram802 : Tree 12 := .close 31 0x325151baa165a6b3b583b8735163b372b362a352a632b5326532b132a132a3b853b8a2b8a8b5a2857285b873b5637563b2635382b372b362653261322130
private theorem box12112_25_gram802_checked : box12112_25_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram801_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram802_run (by decide +kernel)

private def box12112_25_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram801_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram803_run0 : Option (Grid 12) := box12112_25_gram803_run0Rows.map Grid.ofRows
private theorem box12112_25_gram803_run0_eq : (box12112_25_gram801_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram803_run0 := by decide +kernel

private theorem box12112_25_gram803_run : box12112_25_gram801_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram803_run0 :=
  box12112_25_gram803_run0_eq

def box12112_25_gram803 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram803_checked : box12112_25_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram801_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram803_run (by decide +kernel)

def box12112_25_gram801 : Tree 12 := .split 20 0x72857563b26376b2b372b362a3b772857563b26376b2b372b263b372b263b37272857563b2637632 2 3 (37286334647358) box12112_25_gram802 box12112_25_gram803
private theorem box12112_25_gram801_checked : box12112_25_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram799_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram801_run box12112_25_gram801_left_eq box12112_25_gram801_right_eq box12112_25_gram802_checked box12112_25_gram803_checked

def box12112_25_gram799 : Tree 12 := .split 0 0x0 2 8 (-174567631382848) box12112_25_gram800 box12112_25_gram801
private theorem box12112_25_gram799_checked : box12112_25_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram798_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram799_run box12112_25_gram799_left_eq box12112_25_gram799_right_eq box12112_25_gram800_checked box12112_25_gram801_checked

private def box12112_25_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram798_right.bind (run row12112Orientation.signs 32 0x53b87285b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36272857563b26376b2b372b362653272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362a3b772857563b26376b2b372b36272857563b263b3727632))).map Grid.toRows)
private def box12112_25_gram804_run0 : Option (Grid 12) := box12112_25_gram804_run0Rows.map Grid.ofRows
private theorem box12112_25_gram804_run0_eq : (box12112_25_gram798_right.bind (run row12112Orientation.signs 32 0x53b87285b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36272857563b26376b2b372b362653272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362a3b772857563b26376b2b372b36272857563b263b3727632)) = box12112_25_gram804_run0 := by decide +kernel

private def box12112_25_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram804_run0.bind (run row12112Orientation.signs 24 0x53b87285b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36272857563b26376b2b372))).map Grid.toRows)
private def box12112_25_gram804_run32 : Option (Grid 12) := box12112_25_gram804_run32Rows.map Grid.ofRows
private theorem box12112_25_gram804_run32_eq : (box12112_25_gram804_run0.bind (run row12112Orientation.signs 24 0x53b87285b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36272857563b26376b2b372)) = box12112_25_gram804_run32 := by decide +kernel

private theorem box12112_25_gram804_run : box12112_25_gram798_right.bind (run row12112Orientation.signs 56 0x53b87285b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36272857563b26376b2b372b362653272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362a3b772857563b26376b2b372b36272857563b263b3727632) = box12112_25_gram804_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x53b87285b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36272857563b26376b2b372b362653272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362a3b772857563b26376b2b372b36272857563b263b3727632 box12112_25_gram804_run0_eq (box12112_25_gram804_run32_eq)

private def box12112_25_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram804_run32 0 0 2 8 (-174567631382848) false).map Grid.toRows)
private def box12112_25_gram804_left : Option (Grid 12) := box12112_25_gram804_leftRows.map Grid.ofRows
private theorem box12112_25_gram804_left_eq : splitChild? row12112Orientation.signs box12112_25_gram804_run32 0 0 2 8 (-174567631382848) false = box12112_25_gram804_left := by decide +kernel

private def box12112_25_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram804_run32 0 0 2 8 (-174567631382848) true).map Grid.toRows)
private def box12112_25_gram804_right : Option (Grid 12) := box12112_25_gram804_rightRows.map Grid.ofRows
private theorem box12112_25_gram804_right_eq : splitChild? row12112Orientation.signs box12112_25_gram804_run32 0 0 2 8 (-174567631382848) true = box12112_25_gram804_right := by decide +kernel

private def box12112_25_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram804_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram805_run0 : Option (Grid 12) := box12112_25_gram805_run0Rows.map Grid.ofRows
private theorem box12112_25_gram805_run0_eq : (box12112_25_gram804_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram805_run0 := by decide +kernel

private theorem box12112_25_gram805_run : box12112_25_gram804_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram805_run0 :=
  box12112_25_gram805_run0_eq

def box12112_25_gram805 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram805_checked : box12112_25_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram804_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram805_run (by decide +kernel)

private def box12112_25_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram804_right.bind (run row12112Orientation.signs 32 0x80323251213051ba32b6b5632153b372b3626532b132a1325132213051baa3b853b832b67285b873b5637563b2635163b372b362a8526532b132a1322130a3b853b8a2b832b6a8b5a285728576b3b583b873b5637563b263b372b362653253b8a8b5728576b3b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_25_gram806_run0 : Option (Grid 12) := box12112_25_gram806_run0Rows.map Grid.ofRows
private theorem box12112_25_gram806_run0_eq : (box12112_25_gram804_right.bind (run row12112Orientation.signs 32 0x80323251213051ba32b6b5632153b372b3626532b132a1325132213051baa3b853b832b67285b873b5637563b2635163b372b362a8526532b132a1322130a3b853b8a2b832b6a8b5a285728576b3b583b873b5637563b263b372b362653253b8a8b5728576b3b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b3626532)) = box12112_25_gram806_run0 := by decide +kernel

private def box12112_25_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram806_run0.bind (run row12112Orientation.signs 32 0x80323251213051ba32b6b5632153b372b3626532b132a1325132213051baa3b853b832b67285b873b5637563b2635163b372b362a8526532b132a1322130a3b853b8a2b832b6a8b5a285))).map Grid.toRows)
private def box12112_25_gram806_run32 : Option (Grid 12) := box12112_25_gram806_run32Rows.map Grid.ofRows
private theorem box12112_25_gram806_run32_eq : (box12112_25_gram806_run0.bind (run row12112Orientation.signs 32 0x80323251213051ba32b6b5632153b372b3626532b132a1325132213051baa3b853b832b67285b873b5637563b2635163b372b362a8526532b132a1322130a3b853b8a2b832b6a8b5a285)) = box12112_25_gram806_run32 := by decide +kernel

private def box12112_25_gram806_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram806_run32.bind (run row12112Orientation.signs 5 0x80323251213051ba32b6))).map Grid.toRows)
private def box12112_25_gram806_run64 : Option (Grid 12) := box12112_25_gram806_run64Rows.map Grid.ofRows
private theorem box12112_25_gram806_run64_eq : (box12112_25_gram806_run32.bind (run row12112Orientation.signs 5 0x80323251213051ba32b6)) = box12112_25_gram806_run64 := by decide +kernel

private theorem box12112_25_gram806_run : box12112_25_gram804_right.bind (run row12112Orientation.signs 69 0x80323251213051ba32b6b5632153b372b3626532b132a1325132213051baa3b853b832b67285b873b5637563b2635163b372b362a8526532b132a1322130a3b853b8a2b832b6a8b5a285728576b3b583b873b5637563b263b372b362653253b8a8b5728576b3b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b3626532) = box12112_25_gram806_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x80323251213051ba32b6b5632153b372b3626532b132a1325132213051baa3b853b832b67285b873b5637563b2635163b372b362a8526532b132a1322130a3b853b8a2b832b6a8b5a285728576b3b583b873b5637563b263b372b362653253b8a8b5728576b3b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b3626532 box12112_25_gram806_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x80323251213051ba32b6b5632153b372b3626532b132a1325132213051baa3b853b832b67285b873b5637563b2635163b372b362a8526532b132a1322130a3b853b8a2b832b6a8b5a285 box12112_25_gram806_run32_eq (box12112_25_gram806_run64_eq))

def box12112_25_gram806 : Tree 12 := .close 69 0x80323251213051ba32b6b5632153b372b3626532b132a1325132213051baa3b853b832b67285b873b5637563b2635163b372b362a8526532b132a1322130a3b853b8a2b832b6a8b5a285728576b3b583b873b5637563b263b372b362653253b8a8b5728576b3b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b3626532
private theorem box12112_25_gram806_checked : box12112_25_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram804_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram806_run (by decide +kernel)

def box12112_25_gram804 : Tree 12 := .split 56 0x53b87285b873b5637563b26376b2b372b362653253b87285b873b5637563b26376b2b372b36272857563b26376b2b372b362653272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362a3b772857563b26376b2b372b36272857563b263b3727632 2 8 (-174567631382848) box12112_25_gram805 box12112_25_gram806
private theorem box12112_25_gram804_checked : box12112_25_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram798_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram804_run box12112_25_gram804_left_eq box12112_25_gram804_right_eq box12112_25_gram805_checked box12112_25_gram806_checked

def box12112_25_gram798 : Tree 12 := .split 7 0xb173a7b272835162653261322130 3 6 (78717578518465) box12112_25_gram799 box12112_25_gram804
private theorem box12112_25_gram798_checked : box12112_25_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram797_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram798_run box12112_25_gram798_left_eq box12112_25_gram798_right_eq box12112_25_gram799_checked box12112_25_gram804_checked

private def box12112_25_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram797_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram807_run0 : Option (Grid 12) := box12112_25_gram807_run0Rows.map Grid.ofRows
private theorem box12112_25_gram807_run0_eq : (box12112_25_gram797_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram807_run0 := by decide +kernel

private theorem box12112_25_gram807_run : box12112_25_gram797_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram807_run0 :=
  box12112_25_gram807_run0_eq

def box12112_25_gram807 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram807_checked : box12112_25_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram797_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram807_run (by decide +kernel)

def box12112_25_gram797 : Tree 12 := .split 0 0x0 2 3 (47437684943638) box12112_25_gram798 box12112_25_gram807
private theorem box12112_25_gram797_checked : box12112_25_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram795_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram797_run box12112_25_gram797_left_eq box12112_25_gram797_right_eq box12112_25_gram798_checked box12112_25_gram807_checked

def box12112_25_gram795 : Tree 12 := .split 0 0x0 2 8 (-185908604231445) box12112_25_gram796 box12112_25_gram797
private theorem box12112_25_gram795_checked : box12112_25_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram794_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram795_run box12112_25_gram795_left_eq box12112_25_gram795_right_eq box12112_25_gram796_checked box12112_25_gram797_checked

private theorem box12112_25_gram808_run : box12112_25_gram794_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram794_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram794_right

private def box12112_25_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram794_right 0 0 2 8 (-185908604231445) false).map Grid.toRows)
private def box12112_25_gram808_left : Option (Grid 12) := box12112_25_gram808_leftRows.map Grid.ofRows
private theorem box12112_25_gram808_left_eq : splitChild? row12112Orientation.signs box12112_25_gram794_right 0 0 2 8 (-185908604231445) false = box12112_25_gram808_left := by decide +kernel

private def box12112_25_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram794_right 0 0 2 8 (-185908604231445) true).map Grid.toRows)
private def box12112_25_gram808_right : Option (Grid 12) := box12112_25_gram808_rightRows.map Grid.ofRows
private theorem box12112_25_gram808_right_eq : splitChild? row12112Orientation.signs box12112_25_gram794_right 0 0 2 8 (-185908604231445) true = box12112_25_gram808_right := by decide +kernel

private def box12112_25_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram808_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram809_run0 : Option (Grid 12) := box12112_25_gram809_run0Rows.map Grid.ofRows
private theorem box12112_25_gram809_run0_eq : (box12112_25_gram808_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram809_run0 := by decide +kernel

private theorem box12112_25_gram809_run : box12112_25_gram808_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram809_run0 :=
  box12112_25_gram809_run0_eq

def box12112_25_gram809 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram809_checked : box12112_25_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram808_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram809_run (by decide +kernel)

private def box12112_25_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram808_right.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_25_gram810_run0 : Option (Grid 12) := box12112_25_gram810_run0Rows.map Grid.ofRows
private theorem box12112_25_gram810_run0_eq : (box12112_25_gram808_right.bind (run row12112Orientation.signs 1 0xb263)) = box12112_25_gram810_run0 := by decide +kernel

private theorem box12112_25_gram810_run : box12112_25_gram808_right.bind (run row12112Orientation.signs 1 0xb263) = box12112_25_gram810_run0 :=
  box12112_25_gram810_run0_eq

private def box12112_25_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram810_run0 0 0 2 3 (47437684943638) false).map Grid.toRows)
private def box12112_25_gram810_left : Option (Grid 12) := box12112_25_gram810_leftRows.map Grid.ofRows
private theorem box12112_25_gram810_left_eq : splitChild? row12112Orientation.signs box12112_25_gram810_run0 0 0 2 3 (47437684943638) false = box12112_25_gram810_left := by decide +kernel

private def box12112_25_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram810_run0 0 0 2 3 (47437684943638) true).map Grid.toRows)
private def box12112_25_gram810_right : Option (Grid 12) := box12112_25_gram810_rightRows.map Grid.ofRows
private theorem box12112_25_gram810_right_eq : splitChild? row12112Orientation.signs box12112_25_gram810_run0 0 0 2 3 (47437684943638) true = box12112_25_gram810_right := by decide +kernel

private def box12112_25_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram810_left.bind (run row12112Orientation.signs 32 0x53b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b362b532653253b8b38776b3b873b263b362b53253b8b387b873b263b362b532b387b873b263b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_25_gram811_run0 : Option (Grid 12) := box12112_25_gram811_run0Rows.map Grid.ofRows
private theorem box12112_25_gram811_run0_eq : (box12112_25_gram810_left.bind (run row12112Orientation.signs 32 0x53b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b362b532653253b8b38776b3b873b263b362b53253b8b387b873b263b362b532b387b873b263b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362)) = box12112_25_gram811_run0 := by decide +kernel

private def box12112_25_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram811_run0.bind (run row12112Orientation.signs 32 0x53b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b362b532))).map Grid.toRows)
private def box12112_25_gram811_run32 : Option (Grid 12) := box12112_25_gram811_run32Rows.map Grid.ofRows
private theorem box12112_25_gram811_run32_eq : (box12112_25_gram811_run0.bind (run row12112Orientation.signs 32 0x53b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b362b532)) = box12112_25_gram811_run32 := by decide +kernel

private def box12112_25_gram811_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram811_run32.bind (run row12112Orientation.signs 15 0x53b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563))).map Grid.toRows)
private def box12112_25_gram811_run64 : Option (Grid 12) := box12112_25_gram811_run64Rows.map Grid.ofRows
private theorem box12112_25_gram811_run64_eq : (box12112_25_gram811_run32.bind (run row12112Orientation.signs 15 0x53b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563)) = box12112_25_gram811_run64 := by decide +kernel

private theorem box12112_25_gram811_run : box12112_25_gram810_left.bind (run row12112Orientation.signs 79 0x53b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b362b532653253b8b38776b3b873b263b362b53253b8b387b873b263b362b532b387b873b263b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362) = box12112_25_gram811_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0x53b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b362b532653253b8b38776b3b873b263b362b53253b8b387b873b263b362b532b387b873b263b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362 box12112_25_gram811_run0_eq (run_from_eq row12112Orientation.signs 32 15 0x53b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b362b532 box12112_25_gram811_run32_eq (box12112_25_gram811_run64_eq))

private def box12112_25_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram811_run64 0 0 3 6 (102330846047587) false).map Grid.toRows)
private def box12112_25_gram811_left : Option (Grid 12) := box12112_25_gram811_leftRows.map Grid.ofRows
private theorem box12112_25_gram811_left_eq : splitChild? row12112Orientation.signs box12112_25_gram811_run64 0 0 3 6 (102330846047587) false = box12112_25_gram811_left := by decide +kernel

private def box12112_25_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram811_run64 0 0 3 6 (102330846047587) true).map Grid.toRows)
private def box12112_25_gram811_right : Option (Grid 12) := box12112_25_gram811_rightRows.map Grid.ofRows
private theorem box12112_25_gram811_right_eq : splitChild? row12112Orientation.signs box12112_25_gram811_run64 0 0 3 6 (102330846047587) true = box12112_25_gram811_right := by decide +kernel

private def box12112_25_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram811_left.bind (run row12112Orientation.signs 19 0x803232b6b37272857563b263b372b362653253b8728576b3b873b5637563b263b372b3626532))).map Grid.toRows)
private def box12112_25_gram812_run0 : Option (Grid 12) := box12112_25_gram812_run0Rows.map Grid.ofRows
private theorem box12112_25_gram812_run0_eq : (box12112_25_gram811_left.bind (run row12112Orientation.signs 19 0x803232b6b37272857563b263b372b362653253b8728576b3b873b5637563b263b372b3626532)) = box12112_25_gram812_run0 := by decide +kernel

private theorem box12112_25_gram812_run : box12112_25_gram811_left.bind (run row12112Orientation.signs 19 0x803232b6b37272857563b263b372b362653253b8728576b3b873b5637563b263b372b3626532) = box12112_25_gram812_run0 :=
  box12112_25_gram812_run0_eq

def box12112_25_gram812 : Tree 12 := .close 19 0x803232b6b37272857563b263b372b362653253b8728576b3b873b5637563b263b372b3626532
private theorem box12112_25_gram812_checked : box12112_25_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram811_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram812_run (by decide +kernel)

private def box12112_25_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram811_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_25_gram813_run0 : Option (Grid 12) := box12112_25_gram813_run0Rows.map Grid.ofRows
private theorem box12112_25_gram813_run0_eq : (box12112_25_gram811_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_25_gram813_run0 := by decide +kernel

private theorem box12112_25_gram813_run : box12112_25_gram811_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_25_gram813_run0 :=
  box12112_25_gram813_run0_eq

def box12112_25_gram813 : Tree 12 := .close 2 0x803232b6
private theorem box12112_25_gram813_checked : box12112_25_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram811_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram813_run (by decide +kernel)

def box12112_25_gram811 : Tree 12 := .split 79 0x53b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b53253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b362b532653253b8b38776b3b873b263b362b53253b8b387b873b263b362b532b387b873b263b362b387b873b263b387b873b362b387b873b263b362b387b873b263b362 3 6 (102330846047587) box12112_25_gram812 box12112_25_gram813
private theorem box12112_25_gram811_checked : box12112_25_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram810_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram811_run box12112_25_gram811_left_eq box12112_25_gram811_right_eq box12112_25_gram812_checked box12112_25_gram813_checked

private def box12112_25_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram810_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram814_run0 : Option (Grid 12) := box12112_25_gram814_run0Rows.map Grid.ofRows
private theorem box12112_25_gram814_run0_eq : (box12112_25_gram810_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram814_run0 := by decide +kernel

private theorem box12112_25_gram814_run : box12112_25_gram810_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram814_run0 :=
  box12112_25_gram814_run0_eq

def box12112_25_gram814 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram814_checked : box12112_25_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram810_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram814_run (by decide +kernel)

def box12112_25_gram810 : Tree 12 := .split 1 0xb263 2 3 (47437684943638) box12112_25_gram811 box12112_25_gram814
private theorem box12112_25_gram810_checked : box12112_25_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram808_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram810_run box12112_25_gram810_left_eq box12112_25_gram810_right_eq box12112_25_gram811_checked box12112_25_gram814_checked

def box12112_25_gram808 : Tree 12 := .split 0 0x0 2 8 (-185908604231445) box12112_25_gram809 box12112_25_gram810
private theorem box12112_25_gram808_checked : box12112_25_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram794_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram808_run box12112_25_gram808_left_eq box12112_25_gram808_right_eq box12112_25_gram809_checked box12112_25_gram810_checked

def box12112_25_gram794 : Tree 12 := .split 2 0x65828652 3 6 (90524212283026) box12112_25_gram795 box12112_25_gram808
theorem box12112_25_gram794_checked : box12112_25_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram793_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram794_run box12112_25_gram794_left_eq box12112_25_gram794_right_eq box12112_25_gram795_checked box12112_25_gram808_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
