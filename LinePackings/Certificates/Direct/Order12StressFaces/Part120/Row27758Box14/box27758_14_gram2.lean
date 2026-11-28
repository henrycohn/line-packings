module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box14.Bounds

/-! # Gram checks for row 27758 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram1_left.bind (run row27758Orientation.signs 5 0x95409053954090535091))).map Grid.toRows)
private def box27758_14_gram2_run0 : Option (Grid 12) := box27758_14_gram2_run0Rows.map Grid.ofRows
private theorem box27758_14_gram2_run0_eq : (box27758_14_gram1_left.bind (run row27758Orientation.signs 5 0x95409053954090535091)) = box27758_14_gram2_run0 := by decide +kernel

private theorem box27758_14_gram2_run : box27758_14_gram1_left.bind (run row27758Orientation.signs 5 0x95409053954090535091) = box27758_14_gram2_run0 :=
  box27758_14_gram2_run0_eq

private def box27758_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram2_run0 0 0 4 6 (-165176446014548) false).map Grid.toRows)
private def box27758_14_gram2_left : Option (Grid 12) := box27758_14_gram2_leftRows.map Grid.ofRows
private theorem box27758_14_gram2_left_eq : splitChild? row27758Orientation.signs box27758_14_gram2_run0 0 0 4 6 (-165176446014548) false = box27758_14_gram2_left := by decide +kernel

private def box27758_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram2_run0 0 0 4 6 (-165176446014548) true).map Grid.toRows)
private def box27758_14_gram2_right : Option (Grid 12) := box27758_14_gram2_rightRows.map Grid.ofRows
private theorem box27758_14_gram2_right_eq : splitChild? row27758Orientation.signs box27758_14_gram2_run0 0 0 4 6 (-165176446014548) true = box27758_14_gram2_right := by decide +kernel

private def box27758_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram2_left.bind (run row27758Orientation.signs 1 0x9654))).map Grid.toRows)
private def box27758_14_gram3_run0 : Option (Grid 12) := box27758_14_gram3_run0Rows.map Grid.ofRows
private theorem box27758_14_gram3_run0_eq : (box27758_14_gram2_left.bind (run row27758Orientation.signs 1 0x9654)) = box27758_14_gram3_run0 := by decide +kernel

private theorem box27758_14_gram3_run : box27758_14_gram2_left.bind (run row27758Orientation.signs 1 0x9654) = box27758_14_gram3_run0 :=
  box27758_14_gram3_run0_eq

def box27758_14_gram3 : Tree 12 := .close 1 0x9654
private theorem box27758_14_gram3_checked : box27758_14_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram3_run (by decide +kernel)

private theorem box27758_14_gram4_run : box27758_14_gram2_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram2_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram2_right

private def box27758_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram2_right 0 0 1 9 (95138355226631) false).map Grid.toRows)
private def box27758_14_gram4_left : Option (Grid 12) := box27758_14_gram4_leftRows.map Grid.ofRows
private theorem box27758_14_gram4_left_eq : splitChild? row27758Orientation.signs box27758_14_gram2_right 0 0 1 9 (95138355226631) false = box27758_14_gram4_left := by decide +kernel

private def box27758_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram2_right 0 0 1 9 (95138355226631) true).map Grid.toRows)
private def box27758_14_gram4_right : Option (Grid 12) := box27758_14_gram4_rightRows.map Grid.ofRows
private theorem box27758_14_gram4_right_eq : splitChild? row27758Orientation.signs box27758_14_gram2_right 0 0 1 9 (95138355226631) true = box27758_14_gram4_right := by decide +kernel

private def box27758_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram4_left.bind (run row27758Orientation.signs 7 0x7062769460947054759150919741))).map Grid.toRows)
private def box27758_14_gram5_run0 : Option (Grid 12) := box27758_14_gram5_run0Rows.map Grid.ofRows
private theorem box27758_14_gram5_run0_eq : (box27758_14_gram4_left.bind (run row27758Orientation.signs 7 0x7062769460947054759150919741)) = box27758_14_gram5_run0 := by decide +kernel

private theorem box27758_14_gram5_run : box27758_14_gram4_left.bind (run row27758Orientation.signs 7 0x7062769460947054759150919741) = box27758_14_gram5_run0 :=
  box27758_14_gram5_run0_eq

def box27758_14_gram5 : Tree 12 := .close 7 0x7062769460947054759150919741
private theorem box27758_14_gram5_checked : box27758_14_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram5_run (by decide +kernel)

private def box27758_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram4_right.bind (run row27758Orientation.signs 8 0x90535341403176944391509197419541))).map Grid.toRows)
private def box27758_14_gram6_run0 : Option (Grid 12) := box27758_14_gram6_run0Rows.map Grid.ofRows
private theorem box27758_14_gram6_run0_eq : (box27758_14_gram4_right.bind (run row27758Orientation.signs 8 0x90535341403176944391509197419541)) = box27758_14_gram6_run0 := by decide +kernel

private theorem box27758_14_gram6_run : box27758_14_gram4_right.bind (run row27758Orientation.signs 8 0x90535341403176944391509197419541) = box27758_14_gram6_run0 :=
  box27758_14_gram6_run0_eq

private def box27758_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram6_run0 0 0 4 6 (-143099958150569) false).map Grid.toRows)
private def box27758_14_gram6_left : Option (Grid 12) := box27758_14_gram6_leftRows.map Grid.ofRows
private theorem box27758_14_gram6_left_eq : splitChild? row27758Orientation.signs box27758_14_gram6_run0 0 0 4 6 (-143099958150569) false = box27758_14_gram6_left := by decide +kernel

private def box27758_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram6_run0 0 0 4 6 (-143099958150569) true).map Grid.toRows)
private def box27758_14_gram6_right : Option (Grid 12) := box27758_14_gram6_rightRows.map Grid.ofRows
private theorem box27758_14_gram6_right_eq : splitChild? row27758Orientation.signs box27758_14_gram6_run0 0 0 4 6 (-143099958150569) true = box27758_14_gram6_right := by decide +kernel

private def box27758_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram6_left.bind (run row27758Orientation.signs 13 0x7620761070546072706275917091974176947194619460949764))).map Grid.toRows)
private def box27758_14_gram7_run0 : Option (Grid 12) := box27758_14_gram7_run0Rows.map Grid.ofRows
private theorem box27758_14_gram7_run0_eq : (box27758_14_gram6_left.bind (run row27758Orientation.signs 13 0x7620761070546072706275917091974176947194619460949764)) = box27758_14_gram7_run0 := by decide +kernel

private theorem box27758_14_gram7_run : box27758_14_gram6_left.bind (run row27758Orientation.signs 13 0x7620761070546072706275917091974176947194619460949764) = box27758_14_gram7_run0 :=
  box27758_14_gram7_run0_eq

def box27758_14_gram7 : Tree 12 := .close 13 0x7620761070546072706275917091974176947194619460949764
private theorem box27758_14_gram7_checked : box27758_14_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram7_run (by decide +kernel)

private def box27758_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram6_right.bind (run row27758Orientation.signs 32 0x719497647620607270627694974171949764762060727062769497417194976470547591762097647054607275917620976470547591762097646072762070547062759160949764))).map Grid.toRows)
private def box27758_14_gram8_run0 : Option (Grid 12) := box27758_14_gram8_run0Rows.map Grid.ofRows
private theorem box27758_14_gram8_run0_eq : (box27758_14_gram6_right.bind (run row27758Orientation.signs 32 0x719497647620607270627694974171949764762060727062769497417194976470547591762097647054607275917620976470547591762097646072762070547062759160949764)) = box27758_14_gram8_run0 := by decide +kernel

private def box27758_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram8_run0.bind (run row27758Orientation.signs 4 0x7194976476206072))).map Grid.toRows)
private def box27758_14_gram8_run32 : Option (Grid 12) := box27758_14_gram8_run32Rows.map Grid.ofRows
private theorem box27758_14_gram8_run32_eq : (box27758_14_gram8_run0.bind (run row27758Orientation.signs 4 0x7194976476206072)) = box27758_14_gram8_run32 := by decide +kernel

private theorem box27758_14_gram8_run : box27758_14_gram6_right.bind (run row27758Orientation.signs 36 0x719497647620607270627694974171949764762060727062769497417194976470547591762097647054607275917620976470547591762097646072762070547062759160949764) = box27758_14_gram8_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x719497647620607270627694974171949764762060727062769497417194976470547591762097647054607275917620976470547591762097646072762070547062759160949764 box27758_14_gram8_run0_eq (box27758_14_gram8_run32_eq)

private def box27758_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram8_run32 0 0 1 9 (114170199645943) false).map Grid.toRows)
private def box27758_14_gram8_left : Option (Grid 12) := box27758_14_gram8_leftRows.map Grid.ofRows
private theorem box27758_14_gram8_left_eq : splitChild? row27758Orientation.signs box27758_14_gram8_run32 0 0 1 9 (114170199645943) false = box27758_14_gram8_left := by decide +kernel

private def box27758_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram8_run32 0 0 1 9 (114170199645943) true).map Grid.toRows)
private def box27758_14_gram8_right : Option (Grid 12) := box27758_14_gram8_rightRows.map Grid.ofRows
private theorem box27758_14_gram8_right_eq : splitChild? row27758Orientation.signs box27758_14_gram8_run32 0 0 1 9 (114170199645943) true = box27758_14_gram8_right := by decide +kernel

private def box27758_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram8_left.bind (run row27758Orientation.signs 4 0x7062709176949741))).map Grid.toRows)
private def box27758_14_gram9_run0 : Option (Grid 12) := box27758_14_gram9_run0Rows.map Grid.ofRows
private theorem box27758_14_gram9_run0_eq : (box27758_14_gram8_left.bind (run row27758Orientation.signs 4 0x7062709176949741)) = box27758_14_gram9_run0 := by decide +kernel

private theorem box27758_14_gram9_run : box27758_14_gram8_left.bind (run row27758Orientation.signs 4 0x7062709176949741) = box27758_14_gram9_run0 :=
  box27758_14_gram9_run0_eq

def box27758_14_gram9 : Tree 12 := .close 4 0x7062709176949741
private theorem box27758_14_gram9_checked : box27758_14_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27758_14_gram9_run (by decide +kernel)

private def box27758_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_gram8_right.bind (run row27758Orientation.signs 11 0x97107054706240317694609443915091409197419031))).map Grid.toRows)
private def box27758_14_gram10_run0 : Option (Grid 12) := box27758_14_gram10_run0Rows.map Grid.ofRows
private theorem box27758_14_gram10_run0_eq : (box27758_14_gram8_right.bind (run row27758Orientation.signs 11 0x97107054706240317694609443915091409197419031)) = box27758_14_gram10_run0 := by decide +kernel

private theorem box27758_14_gram10_run : box27758_14_gram8_right.bind (run row27758Orientation.signs 11 0x97107054706240317694609443915091409197419031) = box27758_14_gram10_run0 :=
  box27758_14_gram10_run0_eq

def box27758_14_gram10 : Tree 12 := .close 11 0x97107054706240317694609443915091409197419031
private theorem box27758_14_gram10_checked : box27758_14_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27758_14_gram10_run (by decide +kernel)

def box27758_14_gram8 : Tree 12 := .split 36 0x719497647620607270627694974171949764762060727062769497417194976470547591762097647054607275917620976470547591762097646072762070547062759160949764 1 9 (114170199645943) box27758_14_gram9 box27758_14_gram10
private theorem box27758_14_gram8_checked : box27758_14_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram8_run box27758_14_gram8_left_eq box27758_14_gram8_right_eq box27758_14_gram9_checked box27758_14_gram10_checked

def box27758_14_gram6 : Tree 12 := .split 8 0x90535341403176944391509197419541 4 6 (-143099958150569) box27758_14_gram7 box27758_14_gram8
private theorem box27758_14_gram6_checked : box27758_14_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram6_run box27758_14_gram6_left_eq box27758_14_gram6_right_eq box27758_14_gram7_checked box27758_14_gram8_checked

def box27758_14_gram4 : Tree 12 := .split 0 0x0 1 9 (95138355226631) box27758_14_gram5 box27758_14_gram6
private theorem box27758_14_gram4_checked : box27758_14_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27758_14_gram4_run box27758_14_gram4_left_eq box27758_14_gram4_right_eq box27758_14_gram5_checked box27758_14_gram6_checked

def box27758_14_gram2 : Tree 12 := .split 5 0x95409053954090535091 4 6 (-165176446014548) box27758_14_gram3 box27758_14_gram4
theorem box27758_14_gram2_checked : box27758_14_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_14_gram2_run box27758_14_gram2_left_eq box27758_14_gram2_right_eq box27758_14_gram3_checked box27758_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
