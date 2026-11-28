module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12107_12_start : Option (Grid 12) := box12107_12_startRows.map Grid.ofRows
private theorem box12107_12_start_eq : (some (angleStart row12107Pattern row12107Cuts (208221114021707, 208590549928640))) = box12107_12_start := by decide +kernel

private def box12107_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_start.bind (run row12107Orientation.signs 30 0xb3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b792b621303210b296439193712130a2b582b5b1949174b083))).map Grid.toRows)
private def box12107_12_gram0_run0 : Option (Grid 12) := box12107_12_gram0_run0Rows.map Grid.ofRows
private theorem box12107_12_gram0_run0_eq : (box12107_12_start.bind (run row12107Orientation.signs 30 0xb3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b792b621303210b296439193712130a2b582b5b1949174b083)) = box12107_12_gram0_run0 := by decide +kernel

private theorem box12107_12_gram0_run : box12107_12_start.bind (run row12107Orientation.signs 30 0xb3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b792b621303210b296439193712130a2b582b5b1949174b083) = box12107_12_gram0_run0 :=
  box12107_12_gram0_run0_eq

private def box12107_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram0_run0 0 0 4 8 (119621583717204) false).map Grid.toRows)
private def box12107_12_gram0_left : Option (Grid 12) := box12107_12_gram0_leftRows.map Grid.ofRows
private theorem box12107_12_gram0_left_eq : splitChild? row12107Orientation.signs box12107_12_gram0_run0 0 0 4 8 (119621583717204) false = box12107_12_gram0_left := by decide +kernel

private def box12107_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram0_run0 0 0 4 8 (119621583717204) true).map Grid.toRows)
private def box12107_12_gram0_right : Option (Grid 12) := box12107_12_gram0_rightRows.map Grid.ofRows
private theorem box12107_12_gram0_right_eq : splitChild? row12107Orientation.signs box12107_12_gram0_run0 0 0 4 8 (119621583717204) true = box12107_12_gram0_right := by decide +kernel

private def box12107_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram0_left.bind (run row12107Orientation.signs 9 0x9580904172307081408187414031b4988194))).map Grid.toRows)
private def box12107_12_gram1_run0 : Option (Grid 12) := box12107_12_gram1_run0Rows.map Grid.ofRows
private theorem box12107_12_gram1_run0_eq : (box12107_12_gram0_left.bind (run row12107Orientation.signs 9 0x9580904172307081408187414031b4988194)) = box12107_12_gram1_run0 := by decide +kernel

private theorem box12107_12_gram1_run : box12107_12_gram0_left.bind (run row12107Orientation.signs 9 0x9580904172307081408187414031b4988194) = box12107_12_gram1_run0 :=
  box12107_12_gram1_run0_eq

private def box12107_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram1_run0 0 0 4 11 (-130250267527272) false).map Grid.toRows)
private def box12107_12_gram1_left : Option (Grid 12) := box12107_12_gram1_leftRows.map Grid.ofRows
private theorem box12107_12_gram1_left_eq : splitChild? row12107Orientation.signs box12107_12_gram1_run0 0 0 4 11 (-130250267527272) false = box12107_12_gram1_left := by decide +kernel

private def box12107_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram1_run0 0 0 4 11 (-130250267527272) true).map Grid.toRows)
private def box12107_12_gram1_right : Option (Grid 12) := box12107_12_gram1_rightRows.map Grid.ofRows
private theorem box12107_12_gram1_right_eq : splitChild? row12107Orientation.signs box12107_12_gram1_run0 0 0 4 11 (-130250267527272) true = box12107_12_gram1_right := by decide +kernel

private def box12107_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram1_left.bind (run row12107Orientation.signs 1 0x6194))).map Grid.toRows)
private def box12107_12_gram2_run0 : Option (Grid 12) := box12107_12_gram2_run0Rows.map Grid.ofRows
private theorem box12107_12_gram2_run0_eq : (box12107_12_gram1_left.bind (run row12107Orientation.signs 1 0x6194)) = box12107_12_gram2_run0 := by decide +kernel

private theorem box12107_12_gram2_run : box12107_12_gram1_left.bind (run row12107Orientation.signs 1 0x6194) = box12107_12_gram2_run0 :=
  box12107_12_gram2_run0_eq

private def box12107_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram2_run0 0 0 4 8 (75709149033841) false).map Grid.toRows)
private def box12107_12_gram2_left : Option (Grid 12) := box12107_12_gram2_leftRows.map Grid.ofRows
private theorem box12107_12_gram2_left_eq : splitChild? row12107Orientation.signs box12107_12_gram2_run0 0 0 4 8 (75709149033841) false = box12107_12_gram2_left := by decide +kernel

private def box12107_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram2_run0 0 0 4 8 (75709149033841) true).map Grid.toRows)
private def box12107_12_gram2_right : Option (Grid 12) := box12107_12_gram2_rightRows.map Grid.ofRows
private theorem box12107_12_gram2_right_eq : splitChild? row12107Orientation.signs box12107_12_gram2_run0 0 0 4 8 (75709149033841) true = box12107_12_gram2_right := by decide +kernel

private def box12107_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram2_left.bind (run row12107Orientation.signs 18 0x704343814081804184907430431081947094908491749074748140818041873187948194))).map Grid.toRows)
private def box12107_12_gram3_run0 : Option (Grid 12) := box12107_12_gram3_run0Rows.map Grid.ofRows
private theorem box12107_12_gram3_run0_eq : (box12107_12_gram2_left.bind (run row12107Orientation.signs 18 0x704343814081804184907430431081947094908491749074748140818041873187948194)) = box12107_12_gram3_run0 := by decide +kernel

private theorem box12107_12_gram3_run : box12107_12_gram2_left.bind (run row12107Orientation.signs 18 0x704343814081804184907430431081947094908491749074748140818041873187948194) = box12107_12_gram3_run0 :=
  box12107_12_gram3_run0_eq

def box12107_12_gram3 : Tree 12 := .close 18 0x704343814081804184907430431081947094908491749074748140818041873187948194
private theorem box12107_12_gram3_checked : box12107_12_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box12107_12_gram3_run (by decide +kernel)

private theorem box12107_12_gram4_run : box12107_12_gram2_right.bind (run row12107Orientation.signs 0 0x0) = box12107_12_gram2_right :=
  run_from_zero row12107Orientation.signs 0 box12107_12_gram2_right

private def box12107_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram2_right 0 0 4 11 (-169420408727956) false).map Grid.toRows)
private def box12107_12_gram4_left : Option (Grid 12) := box12107_12_gram4_leftRows.map Grid.ofRows
private theorem box12107_12_gram4_left_eq : splitChild? row12107Orientation.signs box12107_12_gram2_right 0 0 4 11 (-169420408727956) false = box12107_12_gram4_left := by decide +kernel

private def box12107_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram2_right 0 0 4 11 (-169420408727956) true).map Grid.toRows)
private def box12107_12_gram4_right : Option (Grid 12) := box12107_12_gram4_rightRows.map Grid.ofRows
private theorem box12107_12_gram4_right_eq : splitChild? row12107Orientation.signs box12107_12_gram2_right 0 0 4 11 (-169420408727956) true = box12107_12_gram4_right := by decide +kernel

private def box12107_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram4_left.bind (run row12107Orientation.signs 4 0x51a49174a96474ba))).map Grid.toRows)
private def box12107_12_gram5_run0 : Option (Grid 12) := box12107_12_gram5_run0Rows.map Grid.ofRows
private theorem box12107_12_gram5_run0_eq : (box12107_12_gram4_left.bind (run row12107Orientation.signs 4 0x51a49174a96474ba)) = box12107_12_gram5_run0 := by decide +kernel

private theorem box12107_12_gram5_run : box12107_12_gram4_left.bind (run row12107Orientation.signs 4 0x51a49174a96474ba) = box12107_12_gram5_run0 :=
  box12107_12_gram5_run0_eq

private def box12107_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram5_run0 0 0 4 8 (97665366375522) false).map Grid.toRows)
private def box12107_12_gram5_left : Option (Grid 12) := box12107_12_gram5_leftRows.map Grid.ofRows
private theorem box12107_12_gram5_left_eq : splitChild? row12107Orientation.signs box12107_12_gram5_run0 0 0 4 8 (97665366375522) false = box12107_12_gram5_left := by decide +kernel

private def box12107_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram5_run0 0 0 4 8 (97665366375522) true).map Grid.toRows)
private def box12107_12_gram5_right : Option (Grid 12) := box12107_12_gram5_rightRows.map Grid.ofRows
private theorem box12107_12_gram5_right_eq : splitChild? row12107Orientation.signs box12107_12_gram5_run0 0 0 4 8 (97665366375522) true = box12107_12_gram5_right := by decide +kernel

private def box12107_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram5_left.bind (run row12107Orientation.signs 17 0x6384a041904180418640723061204310a1b7b1849084708443814081804187948194))).map Grid.toRows)
private def box12107_12_gram6_run0 : Option (Grid 12) := box12107_12_gram6_run0Rows.map Grid.ofRows
private theorem box12107_12_gram6_run0_eq : (box12107_12_gram5_left.bind (run row12107Orientation.signs 17 0x6384a041904180418640723061204310a1b7b1849084708443814081804187948194)) = box12107_12_gram6_run0 := by decide +kernel

private theorem box12107_12_gram6_run : box12107_12_gram5_left.bind (run row12107Orientation.signs 17 0x6384a041904180418640723061204310a1b7b1849084708443814081804187948194) = box12107_12_gram6_run0 :=
  box12107_12_gram6_run0_eq

private def box12107_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram6_run0 0 0 4 11 (-189005479328298) false).map Grid.toRows)
private def box12107_12_gram6_left : Option (Grid 12) := box12107_12_gram6_leftRows.map Grid.ofRows
private theorem box12107_12_gram6_left_eq : splitChild? row12107Orientation.signs box12107_12_gram6_run0 0 0 4 11 (-189005479328298) false = box12107_12_gram6_left := by decide +kernel

private def box12107_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram6_run0 0 0 4 11 (-189005479328298) true).map Grid.toRows)
private def box12107_12_gram6_right : Option (Grid 12) := box12107_12_gram6_rightRows.map Grid.ofRows
private theorem box12107_12_gram6_right_eq : splitChild? row12107Orientation.signs box12107_12_gram6_run0 0 0 4 11 (-189005479328298) true = box12107_12_gram6_right := by decide +kernel

private def box12107_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram6_left.bind (run row12107Orientation.signs 32 0xb2919271b26121a02160b23072306130631070a960a9b3a7a09790a6b1a461a4b084a1749174a964a364a064a04163406130631074ba64b961b960a9a0b8a3b7a1b7a9b4b894b384b184b084))).map Grid.toRows)
private def box12107_12_gram7_run0 : Option (Grid 12) := box12107_12_gram7_run0Rows.map Grid.ofRows
private theorem box12107_12_gram7_run0_eq : (box12107_12_gram6_left.bind (run row12107Orientation.signs 32 0xb2919271b26121a02160b23072306130631070a960a9b3a7a09790a6b1a461a4b084a1749174a964a364a064a04163406130631074ba64b961b960a9a0b8a3b7a1b7a9b4b894b384b184b084)) = box12107_12_gram7_run0 := by decide +kernel

private def box12107_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram7_run0.bind (run row12107Orientation.signs 6 0xb2919271b26121a02160b230))).map Grid.toRows)
private def box12107_12_gram7_run32 : Option (Grid 12) := box12107_12_gram7_run32Rows.map Grid.ofRows
private theorem box12107_12_gram7_run32_eq : (box12107_12_gram7_run0.bind (run row12107Orientation.signs 6 0xb2919271b26121a02160b230)) = box12107_12_gram7_run32 := by decide +kernel

private theorem box12107_12_gram7_run : box12107_12_gram6_left.bind (run row12107Orientation.signs 38 0xb2919271b26121a02160b23072306130631070a960a9b3a7a09790a6b1a461a4b084a1749174a964a364a064a04163406130631074ba64b961b960a9a0b8a3b7a1b7a9b4b894b384b184b084) = box12107_12_gram7_run32 :=
  run_from_eq row12107Orientation.signs 32 6 0xb2919271b26121a02160b23072306130631070a960a9b3a7a09790a6b1a461a4b084a1749174a964a364a064a04163406130631074ba64b961b960a9a0b8a3b7a1b7a9b4b894b384b184b084 box12107_12_gram7_run0_eq (box12107_12_gram7_run32_eq)

def box12107_12_gram7 : Tree 12 := .close 38 0xb2919271b26121a02160b23072306130631070a960a9b3a7a09790a6b1a461a4b084a1749174a964a364a064a04163406130631074ba64b961b960a9a0b8a3b7a1b7a9b4b894b384b184b084
private theorem box12107_12_gram7_checked : box12107_12_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box12107_12_gram7_run (by decide +kernel)

private def box12107_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram6_right.bind (run row12107Orientation.signs 9 0x21b992b6b296927172b0b230b384b184b084))).map Grid.toRows)
private def box12107_12_gram8_run0 : Option (Grid 12) := box12107_12_gram8_run0Rows.map Grid.ofRows
private theorem box12107_12_gram8_run0_eq : (box12107_12_gram6_right.bind (run row12107Orientation.signs 9 0x21b992b6b296927172b0b230b384b184b084)) = box12107_12_gram8_run0 := by decide +kernel

private theorem box12107_12_gram8_run : box12107_12_gram6_right.bind (run row12107Orientation.signs 9 0x21b992b6b296927172b0b230b384b184b084) = box12107_12_gram8_run0 :=
  box12107_12_gram8_run0_eq

def box12107_12_gram8 : Tree 12 := .close 9 0x21b992b6b296927172b0b230b384b184b084
private theorem box12107_12_gram8_checked : box12107_12_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box12107_12_gram8_run (by decide +kernel)

def box12107_12_gram6 : Tree 12 := .split 17 0x6384a041904180418640723061204310a1b7b1849084708443814081804187948194 4 11 (-189005479328298) box12107_12_gram7 box12107_12_gram8
private theorem box12107_12_gram6_checked : box12107_12_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box12107_12_gram6_run box12107_12_gram6_left_eq box12107_12_gram6_right_eq box12107_12_gram7_checked box12107_12_gram8_checked

private theorem box12107_12_gram9_run : box12107_12_gram5_right.bind (run row12107Orientation.signs 0 0x0) = box12107_12_gram5_right :=
  run_from_zero row12107Orientation.signs 0 box12107_12_gram5_right

private def box12107_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram5_right 0 0 4 11 (-189005479328298) false).map Grid.toRows)
private def box12107_12_gram9_left : Option (Grid 12) := box12107_12_gram9_leftRows.map Grid.ofRows
private theorem box12107_12_gram9_left_eq : splitChild? row12107Orientation.signs box12107_12_gram5_right 0 0 4 11 (-189005479328298) false = box12107_12_gram9_left := by decide +kernel

private def box12107_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram5_right 0 0 4 11 (-189005479328298) true).map Grid.toRows)
private def box12107_12_gram9_right : Option (Grid 12) := box12107_12_gram9_rightRows.map Grid.ofRows
private theorem box12107_12_gram9_right_eq : splitChild? row12107Orientation.signs box12107_12_gram5_right 0 0 4 11 (-189005479328298) true = box12107_12_gram9_right := by decide +kernel

private def box12107_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram9_left.bind (run row12107Orientation.signs 24 0x621021b992b6b296603292716031216061306320631072b661a47694638460849174b1a48694a17474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_12_gram10_run0 : Option (Grid 12) := box12107_12_gram10_run0Rows.map Grid.ofRows
private theorem box12107_12_gram10_run0_eq : (box12107_12_gram9_left.bind (run row12107Orientation.signs 24 0x621021b992b6b296603292716031216061306320631072b661a47694638460849174b1a48694a17474ba64b9a197a9b4)) = box12107_12_gram10_run0 := by decide +kernel

private theorem box12107_12_gram10_run : box12107_12_gram9_left.bind (run row12107Orientation.signs 24 0x621021b992b6b296603292716031216061306320631072b661a47694638460849174b1a48694a17474ba64b9a197a9b4) = box12107_12_gram10_run0 :=
  box12107_12_gram10_run0_eq

def box12107_12_gram10 : Tree 12 := .close 24 0x621021b992b6b296603292716031216061306320631072b661a47694638460849174b1a48694a17474ba64b9a197a9b4
private theorem box12107_12_gram10_checked : box12107_12_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box12107_12_gram10_run (by decide +kernel)

private def box12107_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram9_right.bind (run row12107Orientation.signs 25 0x705275b17291216072306130631051b861a46384b184608470814081804197b4a6b487948694a1948194917474ba64b9a9b4))).map Grid.toRows)
private def box12107_12_gram11_run0 : Option (Grid 12) := box12107_12_gram11_run0Rows.map Grid.ofRows
private theorem box12107_12_gram11_run0_eq : (box12107_12_gram9_right.bind (run row12107Orientation.signs 25 0x705275b17291216072306130631051b861a46384b184608470814081804197b4a6b487948694a1948194917474ba64b9a9b4)) = box12107_12_gram11_run0 := by decide +kernel

private theorem box12107_12_gram11_run : box12107_12_gram9_right.bind (run row12107Orientation.signs 25 0x705275b17291216072306130631051b861a46384b184608470814081804197b4a6b487948694a1948194917474ba64b9a9b4) = box12107_12_gram11_run0 :=
  box12107_12_gram11_run0_eq

def box12107_12_gram11 : Tree 12 := .close 25 0x705275b17291216072306130631051b861a46384b184608470814081804197b4a6b487948694a1948194917474ba64b9a9b4
private theorem box12107_12_gram11_checked : box12107_12_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box12107_12_gram11_run (by decide +kernel)

def box12107_12_gram9 : Tree 12 := .split 0 0x0 4 11 (-189005479328298) box12107_12_gram10 box12107_12_gram11
private theorem box12107_12_gram9_checked : box12107_12_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box12107_12_gram9_run box12107_12_gram9_left_eq box12107_12_gram9_right_eq box12107_12_gram10_checked box12107_12_gram11_checked

def box12107_12_gram5 : Tree 12 := .split 4 0x51a49174a96474ba 4 8 (97665366375522) box12107_12_gram6 box12107_12_gram9
private theorem box12107_12_gram5_checked : box12107_12_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box12107_12_gram5_run box12107_12_gram5_left_eq box12107_12_gram5_right_eq box12107_12_gram6_checked box12107_12_gram9_checked

private def box12107_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram4_right.bind (run row12107Orientation.signs 32 0x21b992b6b29691747483927172b0b180b23072304310b3a7b08470648073a391439193817081408187418041a1b776b4879476948194b1846084b17491748174a964874174ba64b9a9b4))).map Grid.toRows)
private def box12107_12_gram12_run0 : Option (Grid 12) := box12107_12_gram12_run0Rows.map Grid.ofRows
private theorem box12107_12_gram12_run0_eq : (box12107_12_gram4_right.bind (run row12107Orientation.signs 32 0x21b992b6b29691747483927172b0b180b23072304310b3a7b08470648073a391439193817081408187418041a1b776b4879476948194b1846084b17491748174a964874174ba64b9a9b4)) = box12107_12_gram12_run0 := by decide +kernel

private def box12107_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram12_run0.bind (run row12107Orientation.signs 5 0x21b992b6b29691747483))).map Grid.toRows)
private def box12107_12_gram12_run32 : Option (Grid 12) := box12107_12_gram12_run32Rows.map Grid.ofRows
private theorem box12107_12_gram12_run32_eq : (box12107_12_gram12_run0.bind (run row12107Orientation.signs 5 0x21b992b6b29691747483)) = box12107_12_gram12_run32 := by decide +kernel

private theorem box12107_12_gram12_run : box12107_12_gram4_right.bind (run row12107Orientation.signs 37 0x21b992b6b29691747483927172b0b180b23072304310b3a7b08470648073a391439193817081408187418041a1b776b4879476948194b1846084b17491748174a964874174ba64b9a9b4) = box12107_12_gram12_run32 :=
  run_from_eq row12107Orientation.signs 32 5 0x21b992b6b29691747483927172b0b180b23072304310b3a7b08470648073a391439193817081408187418041a1b776b4879476948194b1846084b17491748174a964874174ba64b9a9b4 box12107_12_gram12_run0_eq (box12107_12_gram12_run32_eq)

def box12107_12_gram12 : Tree 12 := .close 37 0x21b992b6b29691747483927172b0b180b23072304310b3a7b08470648073a391439193817081408187418041a1b776b4879476948194b1846084b17491748174a964874174ba64b9a9b4
private theorem box12107_12_gram12_checked : box12107_12_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_12_gram12_run (by decide +kernel)

def box12107_12_gram4 : Tree 12 := .split 0 0x0 4 11 (-169420408727956) box12107_12_gram5 box12107_12_gram12
private theorem box12107_12_gram4_checked : box12107_12_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_12_gram4_run box12107_12_gram4_left_eq box12107_12_gram4_right_eq box12107_12_gram5_checked box12107_12_gram12_checked

def box12107_12_gram2 : Tree 12 := .split 1 0x6194 4 8 (75709149033841) box12107_12_gram3 box12107_12_gram4
private theorem box12107_12_gram2_checked : box12107_12_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_12_gram2_run box12107_12_gram2_left_eq box12107_12_gram2_right_eq box12107_12_gram3_checked box12107_12_gram4_checked

private def box12107_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram1_right.bind (run row12107Orientation.signs 16 0x9231932121303210219792b672a676b49174b23074ba64b9b495b08454ba84b9))).map Grid.toRows)
private def box12107_12_gram13_run0 : Option (Grid 12) := box12107_12_gram13_run0Rows.map Grid.ofRows
private theorem box12107_12_gram13_run0_eq : (box12107_12_gram1_right.bind (run row12107Orientation.signs 16 0x9231932121303210219792b672a676b49174b23074ba64b9b495b08454ba84b9)) = box12107_12_gram13_run0 := by decide +kernel

private theorem box12107_12_gram13_run : box12107_12_gram1_right.bind (run row12107Orientation.signs 16 0x9231932121303210219792b672a676b49174b23074ba64b9b495b08454ba84b9) = box12107_12_gram13_run0 :=
  box12107_12_gram13_run0_eq

def box12107_12_gram13 : Tree 12 := .close 16 0x9231932121303210219792b672a676b49174b23074ba64b9b495b08454ba84b9
private theorem box12107_12_gram13_checked : box12107_12_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_12_gram13_run (by decide +kernel)

def box12107_12_gram1 : Tree 12 := .split 9 0x9580904172307081408187414031b4988194 4 11 (-130250267527272) box12107_12_gram2 box12107_12_gram13
private theorem box12107_12_gram1_checked : box12107_12_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_12_gram1_run box12107_12_gram1_left_eq box12107_12_gram1_right_eq box12107_12_gram2_checked box12107_12_gram13_checked

private def box12107_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram0_right.bind (run row12107Orientation.signs 3 0x4310b4a84031))).map Grid.toRows)
private def box12107_12_gram14_run0 : Option (Grid 12) := box12107_12_gram14_run0Rows.map Grid.ofRows
private theorem box12107_12_gram14_run0_eq : (box12107_12_gram0_right.bind (run row12107Orientation.signs 3 0x4310b4a84031)) = box12107_12_gram14_run0 := by decide +kernel

private theorem box12107_12_gram14_run : box12107_12_gram0_right.bind (run row12107Orientation.signs 3 0x4310b4a84031) = box12107_12_gram14_run0 :=
  box12107_12_gram14_run0_eq

private def box12107_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram14_run0 0 0 4 11 (-151223596320850) false).map Grid.toRows)
private def box12107_12_gram14_left : Option (Grid 12) := box12107_12_gram14_leftRows.map Grid.ofRows
private theorem box12107_12_gram14_left_eq : splitChild? row12107Orientation.signs box12107_12_gram14_run0 0 0 4 11 (-151223596320850) false = box12107_12_gram14_left := by decide +kernel

private def box12107_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram14_run0 0 0 4 11 (-151223596320850) true).map Grid.toRows)
private def box12107_12_gram14_right : Option (Grid 12) := box12107_12_gram14_rightRows.map Grid.ofRows
private theorem box12107_12_gram14_right_eq : splitChild? row12107Orientation.signs box12107_12_gram14_run0 0 0 4 11 (-151223596320850) true = box12107_12_gram14_right := by decide +kernel

private def box12107_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram14_left.bind (run row12107Orientation.signs 12 0x403143104031431040314310403143916194917474ba64b9))).map Grid.toRows)
private def box12107_12_gram15_run0 : Option (Grid 12) := box12107_12_gram15_run0Rows.map Grid.ofRows
private theorem box12107_12_gram15_run0_eq : (box12107_12_gram14_left.bind (run row12107Orientation.signs 12 0x403143104031431040314310403143916194917474ba64b9)) = box12107_12_gram15_run0 := by decide +kernel

private theorem box12107_12_gram15_run : box12107_12_gram14_left.bind (run row12107Orientation.signs 12 0x403143104031431040314310403143916194917474ba64b9) = box12107_12_gram15_run0 :=
  box12107_12_gram15_run0_eq

private def box12107_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram15_run0 0 0 4 8 (164106066822922) false).map Grid.toRows)
private def box12107_12_gram15_left : Option (Grid 12) := box12107_12_gram15_leftRows.map Grid.ofRows
private theorem box12107_12_gram15_left_eq : splitChild? row12107Orientation.signs box12107_12_gram15_run0 0 0 4 8 (164106066822922) false = box12107_12_gram15_left := by decide +kernel

private def box12107_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram15_run0 0 0 4 8 (164106066822922) true).map Grid.toRows)
private def box12107_12_gram15_right : Option (Grid 12) := box12107_12_gram15_rightRows.map Grid.ofRows
private theorem box12107_12_gram15_right_eq : splitChild? row12107Orientation.signs box12107_12_gram15_run0 0 0 4 8 (164106066822922) true = box12107_12_gram15_right := by decide +kernel

private theorem box12107_12_gram16_run : box12107_12_gram15_left.bind (run row12107Orientation.signs 0 0x0) = box12107_12_gram15_left :=
  run_from_zero row12107Orientation.signs 0 box12107_12_gram15_left

private def box12107_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram15_left 0 0 4 11 (-179907073124745) false).map Grid.toRows)
private def box12107_12_gram16_left : Option (Grid 12) := box12107_12_gram16_leftRows.map Grid.ofRows
private theorem box12107_12_gram16_left_eq : splitChild? row12107Orientation.signs box12107_12_gram15_left 0 0 4 11 (-179907073124745) false = box12107_12_gram16_left := by decide +kernel

private def box12107_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram15_left 0 0 4 11 (-179907073124745) true).map Grid.toRows)
private def box12107_12_gram16_right : Option (Grid 12) := box12107_12_gram16_rightRows.map Grid.ofRows
private theorem box12107_12_gram16_right_eq : splitChild? row12107Orientation.signs box12107_12_gram15_left 0 0 4 11 (-179907073124745) true = box12107_12_gram16_right := by decide +kernel

private def box12107_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram16_left.bind (run row12107Orientation.signs 5 0x43919174a96474ba64b9))).map Grid.toRows)
private def box12107_12_gram17_run0 : Option (Grid 12) := box12107_12_gram17_run0Rows.map Grid.ofRows
private theorem box12107_12_gram17_run0_eq : (box12107_12_gram16_left.bind (run row12107Orientation.signs 5 0x43919174a96474ba64b9)) = box12107_12_gram17_run0 := by decide +kernel

private theorem box12107_12_gram17_run : box12107_12_gram16_left.bind (run row12107Orientation.signs 5 0x43919174a96474ba64b9) = box12107_12_gram17_run0 :=
  box12107_12_gram17_run0_eq

private def box12107_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram17_run0 0 0 4 8 (141863825270063) false).map Grid.toRows)
private def box12107_12_gram17_left : Option (Grid 12) := box12107_12_gram17_leftRows.map Grid.ofRows
private theorem box12107_12_gram17_left_eq : splitChild? row12107Orientation.signs box12107_12_gram17_run0 0 0 4 8 (141863825270063) false = box12107_12_gram17_left := by decide +kernel

private def box12107_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram17_run0 0 0 4 8 (141863825270063) true).map Grid.toRows)
private def box12107_12_gram17_right : Option (Grid 12) := box12107_12_gram17_rightRows.map Grid.ofRows
private theorem box12107_12_gram17_right_eq : splitChild? row12107Orientation.signs box12107_12_gram17_run0 0 0 4 8 (141863825270063) true = box12107_12_gram17_right := by decide +kernel

private def box12107_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram17_left.bind (run row12107Orientation.signs 10 0x4031431040314310608440316120431086944031))).map Grid.toRows)
private def box12107_12_gram18_run0 : Option (Grid 12) := box12107_12_gram18_run0Rows.map Grid.ofRows
private theorem box12107_12_gram18_run0_eq : (box12107_12_gram17_left.bind (run row12107Orientation.signs 10 0x4031431040314310608440316120431086944031)) = box12107_12_gram18_run0 := by decide +kernel

private theorem box12107_12_gram18_run : box12107_12_gram17_left.bind (run row12107Orientation.signs 10 0x4031431040314310608440316120431086944031) = box12107_12_gram18_run0 :=
  box12107_12_gram18_run0_eq

private def box12107_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram18_run0 0 0 4 11 (-194248811526693) false).map Grid.toRows)
private def box12107_12_gram18_left : Option (Grid 12) := box12107_12_gram18_leftRows.map Grid.ofRows
private theorem box12107_12_gram18_left_eq : splitChild? row12107Orientation.signs box12107_12_gram18_run0 0 0 4 11 (-194248811526693) false = box12107_12_gram18_left := by decide +kernel

private def box12107_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram18_run0 0 0 4 11 (-194248811526693) true).map Grid.toRows)
private def box12107_12_gram18_right : Option (Grid 12) := box12107_12_gram18_rightRows.map Grid.ofRows
private theorem box12107_12_gram18_right_eq : splitChild? row12107Orientation.signs box12107_12_gram18_run0 0 0 4 11 (-194248811526693) true = box12107_12_gram18_right := by decide +kernel

private def box12107_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram18_left.bind (run row12107Orientation.signs 17 0x64838463637143616130631061a48694769463846084a17474baa6b964b9a197a9b4))).map Grid.toRows)
private def box12107_12_gram19_run0 : Option (Grid 12) := box12107_12_gram19_run0Rows.map Grid.ofRows
private theorem box12107_12_gram19_run0_eq : (box12107_12_gram18_left.bind (run row12107Orientation.signs 17 0x64838463637143616130631061a48694769463846084a17474baa6b964b9a197a9b4)) = box12107_12_gram19_run0 := by decide +kernel

private theorem box12107_12_gram19_run : box12107_12_gram18_left.bind (run row12107Orientation.signs 17 0x64838463637143616130631061a48694769463846084a17474baa6b964b9a197a9b4) = box12107_12_gram19_run0 :=
  box12107_12_gram19_run0_eq

def box12107_12_gram19 : Tree 12 := .close 17 0x64838463637143616130631061a48694769463846084a17474baa6b964b9a197a9b4
private theorem box12107_12_gram19_checked : box12107_12_gram19.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box12107_12_gram19_run (by decide +kernel)

private def box12107_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram18_right.bind (run row12107Orientation.signs 25 0xa164615221606130631065b851b8a6b4b1a461a451a48694819463846084a1749174864074ba64b9a197a9b497b4a6b4b894))).map Grid.toRows)
private def box12107_12_gram20_run0 : Option (Grid 12) := box12107_12_gram20_run0Rows.map Grid.ofRows
private theorem box12107_12_gram20_run0_eq : (box12107_12_gram18_right.bind (run row12107Orientation.signs 25 0xa164615221606130631065b851b8a6b4b1a461a451a48694819463846084a1749174864074ba64b9a197a9b497b4a6b4b894)) = box12107_12_gram20_run0 := by decide +kernel

private theorem box12107_12_gram20_run : box12107_12_gram18_right.bind (run row12107Orientation.signs 25 0xa164615221606130631065b851b8a6b4b1a461a451a48694819463846084a1749174864074ba64b9a197a9b497b4a6b4b894) = box12107_12_gram20_run0 :=
  box12107_12_gram20_run0_eq

def box12107_12_gram20 : Tree 12 := .close 25 0xa164615221606130631065b851b8a6b4b1a461a451a48694819463846084a1749174864074ba64b9a197a9b497b4a6b4b894
private theorem box12107_12_gram20_checked : box12107_12_gram20.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box12107_12_gram20_run (by decide +kernel)

def box12107_12_gram18 : Tree 12 := .split 10 0x4031431040314310608440316120431086944031 4 11 (-194248811526693) box12107_12_gram19 box12107_12_gram20
private theorem box12107_12_gram18_checked : box12107_12_gram18.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box12107_12_gram18_run box12107_12_gram18_left_eq box12107_12_gram18_right_eq box12107_12_gram19_checked box12107_12_gram20_checked

private theorem box12107_12_gram21_run : box12107_12_gram17_right.bind (run row12107Orientation.signs 0 0x0) = box12107_12_gram17_right :=
  run_from_zero row12107Orientation.signs 0 box12107_12_gram17_right

private def box12107_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram17_right 0 0 4 11 (-194248811526693) false).map Grid.toRows)
private def box12107_12_gram21_left : Option (Grid 12) := box12107_12_gram21_leftRows.map Grid.ofRows
private theorem box12107_12_gram21_left_eq : splitChild? row12107Orientation.signs box12107_12_gram17_right 0 0 4 11 (-194248811526693) false = box12107_12_gram21_left := by decide +kernel

private def box12107_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_12_gram17_right 0 0 4 11 (-194248811526693) true).map Grid.toRows)
private def box12107_12_gram21_right : Option (Grid 12) := box12107_12_gram21_rightRows.map Grid.ofRows
private theorem box12107_12_gram21_right_eq : splitChild? row12107Orientation.signs box12107_12_gram17_right 0 0 4 11 (-194248811526693) true = box12107_12_gram21_right := by decide +kernel

private def box12107_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram21_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_12_gram22_run0 : Option (Grid 12) := box12107_12_gram22_run0Rows.map Grid.ofRows
private theorem box12107_12_gram22_run0_eq : (box12107_12_gram21_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4)) = box12107_12_gram22_run0 := by decide +kernel

private theorem box12107_12_gram22_run : box12107_12_gram21_left.bind (run row12107Orientation.signs 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4) = box12107_12_gram22_run0 :=
  box12107_12_gram22_run0_eq

def box12107_12_gram22 : Tree 12 := .close 12 0x312021b992b6b2969286b1a48694a17474ba64b9a197a9b4
private theorem box12107_12_gram22_checked : box12107_12_gram22.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box12107_12_gram22_run (by decide +kernel)

private def box12107_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram21_right.bind (run row12107Orientation.signs 32 0x703272919761726170617641603121306120321063a82197a38772b672a597b4a6b476b475a461a48794869476946084a1749174a864637174ba64b976a954b8a197a9b497b4a6b486b4b894))).map Grid.toRows)
private def box12107_12_gram23_run0 : Option (Grid 12) := box12107_12_gram23_run0Rows.map Grid.ofRows
private theorem box12107_12_gram23_run0_eq : (box12107_12_gram21_right.bind (run row12107Orientation.signs 32 0x703272919761726170617641603121306120321063a82197a38772b672a597b4a6b476b475a461a48794869476946084a1749174a864637174ba64b976a954b8a197a9b497b4a6b486b4b894)) = box12107_12_gram23_run0 := by decide +kernel

private def box12107_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram23_run0.bind (run row12107Orientation.signs 6 0x703272919761726170617641))).map Grid.toRows)
private def box12107_12_gram23_run32 : Option (Grid 12) := box12107_12_gram23_run32Rows.map Grid.ofRows
private theorem box12107_12_gram23_run32_eq : (box12107_12_gram23_run0.bind (run row12107Orientation.signs 6 0x703272919761726170617641)) = box12107_12_gram23_run32 := by decide +kernel

private theorem box12107_12_gram23_run : box12107_12_gram21_right.bind (run row12107Orientation.signs 38 0x703272919761726170617641603121306120321063a82197a38772b672a597b4a6b476b475a461a48794869476946084a1749174a864637174ba64b976a954b8a197a9b497b4a6b486b4b894) = box12107_12_gram23_run32 :=
  run_from_eq row12107Orientation.signs 32 6 0x703272919761726170617641603121306120321063a82197a38772b672a597b4a6b476b475a461a48794869476946084a1749174a864637174ba64b976a954b8a197a9b497b4a6b486b4b894 box12107_12_gram23_run0_eq (box12107_12_gram23_run32_eq)

def box12107_12_gram23 : Tree 12 := .close 38 0x703272919761726170617641603121306120321063a82197a38772b672a597b4a6b476b475a461a48794869476946084a1749174a864637174ba64b976a954b8a197a9b497b4a6b486b4b894
private theorem box12107_12_gram23_checked : box12107_12_gram23.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box12107_12_gram23_run (by decide +kernel)

def box12107_12_gram21 : Tree 12 := .split 0 0x0 4 11 (-194248811526693) box12107_12_gram22 box12107_12_gram23
private theorem box12107_12_gram21_checked : box12107_12_gram21.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box12107_12_gram21_run box12107_12_gram21_left_eq box12107_12_gram21_right_eq box12107_12_gram22_checked box12107_12_gram23_checked

def box12107_12_gram17 : Tree 12 := .split 5 0x43919174a96474ba64b9 4 8 (141863825270063) box12107_12_gram18 box12107_12_gram21
private theorem box12107_12_gram17_checked : box12107_12_gram17.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box12107_12_gram17_run box12107_12_gram17_left_eq box12107_12_gram17_right_eq box12107_12_gram18_checked box12107_12_gram21_checked

private def box12107_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram16_right.bind (run row12107Orientation.signs 32 0x72919271972172b021a02160b2307230612060b990a6b09690a4b0846074a0647064904140314310b3a76174a07460747064a0414031a391439176b47694a194917474ba64b9a9b4))).map Grid.toRows)
private def box12107_12_gram24_run0 : Option (Grid 12) := box12107_12_gram24_run0Rows.map Grid.ofRows
private theorem box12107_12_gram24_run0_eq : (box12107_12_gram16_right.bind (run row12107Orientation.signs 32 0x72919271972172b021a02160b2307230612060b990a6b09690a4b0846074a0647064904140314310b3a76174a07460747064a0414031a391439176b47694a194917474ba64b9a9b4)) = box12107_12_gram24_run0 := by decide +kernel

private def box12107_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram24_run0.bind (run row12107Orientation.signs 4 0x72919271972172b0))).map Grid.toRows)
private def box12107_12_gram24_run32 : Option (Grid 12) := box12107_12_gram24_run32Rows.map Grid.ofRows
private theorem box12107_12_gram24_run32_eq : (box12107_12_gram24_run0.bind (run row12107Orientation.signs 4 0x72919271972172b0)) = box12107_12_gram24_run32 := by decide +kernel

private theorem box12107_12_gram24_run : box12107_12_gram16_right.bind (run row12107Orientation.signs 36 0x72919271972172b021a02160b2307230612060b990a6b09690a4b0846074a0647064904140314310b3a76174a07460747064a0414031a391439176b47694a194917474ba64b9a9b4) = box12107_12_gram24_run32 :=
  run_from_eq row12107Orientation.signs 32 4 0x72919271972172b021a02160b2307230612060b990a6b09690a4b0846074a0647064904140314310b3a76174a07460747064a0414031a391439176b47694a194917474ba64b9a9b4 box12107_12_gram24_run0_eq (box12107_12_gram24_run32_eq)

def box12107_12_gram24 : Tree 12 := .close 36 0x72919271972172b021a02160b2307230612060b990a6b09690a4b0846074a0647064904140314310b3a76174a07460747064a0414031a391439176b47694a194917474ba64b9a9b4
private theorem box12107_12_gram24_checked : box12107_12_gram24.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box12107_12_gram24_run (by decide +kernel)

def box12107_12_gram16 : Tree 12 := .split 0 0x0 4 11 (-179907073124745) box12107_12_gram17 box12107_12_gram24
private theorem box12107_12_gram16_checked : box12107_12_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box12107_12_gram16_run box12107_12_gram16_left_eq box12107_12_gram16_right_eq box12107_12_gram17_checked box12107_12_gram24_checked

private def box12107_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram15_right.bind (run row12107Orientation.signs 32 0x70949074704390627032439172919231403172302130431032a553749174725470547583718381435062439193414031654053404310421087ba54a8538450849174a8646054819371838143439193414031431087ba54a8a38786a465a4879450849174a8644031431074ba64b9b4a854a84285408587a486a4a864548340314310))).map Grid.toRows)
private def box12107_12_gram25_run0 : Option (Grid 12) := box12107_12_gram25_run0Rows.map Grid.ofRows
private theorem box12107_12_gram25_run0_eq : (box12107_12_gram15_right.bind (run row12107Orientation.signs 32 0x70949074704390627032439172919231403172302130431032a553749174725470547583718381435062439193414031654053404310421087ba54a8538450849174a8646054819371838143439193414031431087ba54a8a38786a465a4879450849174a8644031431074ba64b9b4a854a84285408587a486a4a864548340314310)) = box12107_12_gram25_run0 := by decide +kernel

private def box12107_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram25_run0.bind (run row12107Orientation.signs 32 0x70949074704390627032439172919231403172302130431032a553749174725470547583718381435062439193414031654053404310421087ba54a8538450849174))).map Grid.toRows)
private def box12107_12_gram25_run32 : Option (Grid 12) := box12107_12_gram25_run32Rows.map Grid.ofRows
private theorem box12107_12_gram25_run32_eq : (box12107_12_gram25_run0.bind (run row12107Orientation.signs 32 0x70949074704390627032439172919231403172302130431032a553749174725470547583718381435062439193414031654053404310421087ba54a8538450849174)) = box12107_12_gram25_run32 := by decide +kernel

private def box12107_12_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram25_run32.bind (run row12107Orientation.signs 1 0x7094))).map Grid.toRows)
private def box12107_12_gram25_run64 : Option (Grid 12) := box12107_12_gram25_run64Rows.map Grid.ofRows
private theorem box12107_12_gram25_run64_eq : (box12107_12_gram25_run32.bind (run row12107Orientation.signs 1 0x7094)) = box12107_12_gram25_run64 := by decide +kernel

private theorem box12107_12_gram25_run : box12107_12_gram15_right.bind (run row12107Orientation.signs 65 0x70949074704390627032439172919231403172302130431032a553749174725470547583718381435062439193414031654053404310421087ba54a8538450849174a8646054819371838143439193414031431087ba54a8a38786a465a4879450849174a8644031431074ba64b9b4a854a84285408587a486a4a864548340314310) = box12107_12_gram25_run64 :=
  run_from_eq row12107Orientation.signs 32 33 0x70949074704390627032439172919231403172302130431032a553749174725470547583718381435062439193414031654053404310421087ba54a8538450849174a8646054819371838143439193414031431087ba54a8a38786a465a4879450849174a8644031431074ba64b9b4a854a84285408587a486a4a864548340314310 box12107_12_gram25_run0_eq (run_from_eq row12107Orientation.signs 32 1 0x70949074704390627032439172919231403172302130431032a553749174725470547583718381435062439193414031654053404310421087ba54a8538450849174 box12107_12_gram25_run32_eq (box12107_12_gram25_run64_eq))

def box12107_12_gram25 : Tree 12 := .close 65 0x70949074704390627032439172919231403172302130431032a553749174725470547583718381435062439193414031654053404310421087ba54a8538450849174a8646054819371838143439193414031431087ba54a8a38786a465a4879450849174a8644031431074ba64b9b4a854a84285408587a486a4a864548340314310
private theorem box12107_12_gram25_checked : box12107_12_gram25.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box12107_12_gram25_run (by decide +kernel)

def box12107_12_gram15 : Tree 12 := .split 12 0x403143104031431040314310403143916194917474ba64b9 4 8 (164106066822922) box12107_12_gram16 box12107_12_gram25
private theorem box12107_12_gram15_checked : box12107_12_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box12107_12_gram15_run box12107_12_gram15_left_eq box12107_12_gram15_right_eq box12107_12_gram16_checked box12107_12_gram25_checked

private def box12107_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_12_gram14_right.bind (run row12107Orientation.signs 26 0x432042b9b4a892b6b29642a0a850b23092b6b084a0644031b2304310a0b8a085b08440314310403143919174a86484ba74ba64b9))).map Grid.toRows)
private def box12107_12_gram26_run0 : Option (Grid 12) := box12107_12_gram26_run0Rows.map Grid.ofRows
private theorem box12107_12_gram26_run0_eq : (box12107_12_gram14_right.bind (run row12107Orientation.signs 26 0x432042b9b4a892b6b29642a0a850b23092b6b084a0644031b2304310a0b8a085b08440314310403143919174a86484ba74ba64b9)) = box12107_12_gram26_run0 := by decide +kernel

private theorem box12107_12_gram26_run : box12107_12_gram14_right.bind (run row12107Orientation.signs 26 0x432042b9b4a892b6b29642a0a850b23092b6b084a0644031b2304310a0b8a085b08440314310403143919174a86484ba74ba64b9) = box12107_12_gram26_run0 :=
  box12107_12_gram26_run0_eq

def box12107_12_gram26 : Tree 12 := .close 26 0x432042b9b4a892b6b29642a0a850b23092b6b084a0644031b2304310a0b8a085b08440314310403143919174a86484ba74ba64b9
private theorem box12107_12_gram26_checked : box12107_12_gram26.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12107_12_gram26_run (by decide +kernel)

def box12107_12_gram14 : Tree 12 := .split 3 0x4310b4a84031 4 11 (-151223596320850) box12107_12_gram15 box12107_12_gram26
private theorem box12107_12_gram14_checked : box12107_12_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_12_gram14_run box12107_12_gram14_left_eq box12107_12_gram14_right_eq box12107_12_gram15_checked box12107_12_gram26_checked

def box12107_12_gram0 : Tree 12 := .split 30 0xb3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29621303210a3b792b621303210b296439193712130a2b582b5b1949174b083 4 8 (119621583717204) box12107_12_gram1 box12107_12_gram14
private theorem box12107_12_gram0_checked : box12107_12_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_12_start = true :=
  Tree.checkToFrom_split_eq box12107_12_gram0_run box12107_12_gram0_left_eq box12107_12_gram0_right_eq box12107_12_gram1_checked box12107_12_gram14_checked

def box12107_12 : CoherenceTree 12 := .box box12107_12_gram0

theorem box12107_12_checked : box12107_12.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12107_12_gram0)
    box12107_12_start_eq box12107_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
