module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box28022_13_start : Option (Grid 12) := box28022_13_startRows.map Grid.ofRows
private theorem box28022_13_start_eq : (some (angleStart row28022Pattern row28022Cuts (208590549928640, 208959985835573))) = box28022_13_start := by decide +kernel

private def box28022_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_start.bind (run row28022Orientation.signs 6 0xa953a153a053a04386918640))).map Grid.toRows)
private def box28022_13_gram0_run0 : Option (Grid 12) := box28022_13_gram0_run0Rows.map Grid.ofRows
private theorem box28022_13_gram0_run0_eq : (box28022_13_start.bind (run row28022Orientation.signs 6 0xa953a153a053a04386918640)) = box28022_13_gram0_run0 := by decide +kernel

private theorem box28022_13_gram0_run : box28022_13_start.bind (run row28022Orientation.signs 6 0xa953a153a053a04386918640) = box28022_13_gram0_run0 :=
  box28022_13_gram0_run0_eq

private def box28022_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram0_run0 0 0 3 11 (-118321138968951) false).map Grid.toRows)
private def box28022_13_gram0_left : Option (Grid 12) := box28022_13_gram0_leftRows.map Grid.ofRows
private theorem box28022_13_gram0_left_eq : splitChild? row28022Orientation.signs box28022_13_gram0_run0 0 0 3 11 (-118321138968951) false = box28022_13_gram0_left := by decide +kernel

private def box28022_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram0_run0 0 0 3 11 (-118321138968951) true).map Grid.toRows)
private def box28022_13_gram0_right : Option (Grid 12) := box28022_13_gram0_rightRows.map Grid.ofRows
private theorem box28022_13_gram0_right_eq : splitChild? row28022Orientation.signs box28022_13_gram0_run0 0 0 3 11 (-118321138968951) true = box28022_13_gram0_right := by decide +kernel

private def box28022_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram0_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_13_gram1_run0 : Option (Grid 12) := box28022_13_gram1_run0Rows.map Grid.ofRows
private theorem box28022_13_gram1_run0_eq : (box28022_13_gram0_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_13_gram1_run0 := by decide +kernel

private theorem box28022_13_gram1_run : box28022_13_gram0_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_13_gram1_run0 :=
  box28022_13_gram1_run0_eq

private def box28022_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram1_run0 0 0 1 11 (78737998230136) false).map Grid.toRows)
private def box28022_13_gram1_left : Option (Grid 12) := box28022_13_gram1_leftRows.map Grid.ofRows
private theorem box28022_13_gram1_left_eq : splitChild? row28022Orientation.signs box28022_13_gram1_run0 0 0 1 11 (78737998230136) false = box28022_13_gram1_left := by decide +kernel

private def box28022_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram1_run0 0 0 1 11 (78737998230136) true).map Grid.toRows)
private def box28022_13_gram1_right : Option (Grid 12) := box28022_13_gram1_rightRows.map Grid.ofRows
private theorem box28022_13_gram1_right_eq : splitChild? row28022Orientation.signs box28022_13_gram1_run0 0 0 1 11 (78737998230136) true = box28022_13_gram1_right := by decide +kernel

private def box28022_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram1_left.bind (run row28022Orientation.signs 32 0x32b882a732a552a4a893a253b2915291926195b054b042b0b49052902190b2605210321052a7a28760b46184b084a964a89395b150b1b69186918291b091b28192618261b490b290b19021909260a940a64060b46184b0848493809394839183b6918691b0916091b4818041b4909430b3986184b084849381939183908398b186b1b691b091))).map Grid.toRows)
private def box28022_13_gram2_run0 : Option (Grid 12) := box28022_13_gram2_run0Rows.map Grid.ofRows
private theorem box28022_13_gram2_run0_eq : (box28022_13_gram1_left.bind (run row28022Orientation.signs 32 0x32b882a732a552a4a893a253b2915291926195b054b042b0b49052902190b2605210321052a7a28760b46184b084a964a89395b150b1b69186918291b091b28192618261b490b290b19021909260a940a64060b46184b0848493809394839183b6918691b0916091b4818041b4909430b3986184b084849381939183908398b186b1b691b091)) = box28022_13_gram2_run0 := by decide +kernel

private def box28022_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram2_run0.bind (run row28022Orientation.signs 32 0x32b882a732a552a4a893a253b2915291926195b054b042b0b49052902190b2605210321052a7a28760b46184b084a964a89395b150b1b69186918291b091b28192618261b490))).map Grid.toRows)
private def box28022_13_gram2_run32 : Option (Grid 12) := box28022_13_gram2_run32Rows.map Grid.ofRows
private theorem box28022_13_gram2_run32_eq : (box28022_13_gram2_run0.bind (run row28022Orientation.signs 32 0x32b882a732a552a4a893a253b2915291926195b054b042b0b49052902190b2605210321052a7a28760b46184b084a964a89395b150b1b69186918291b091b28192618261b490)) = box28022_13_gram2_run32 := by decide +kernel

private def box28022_13_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram2_run32.bind (run row28022Orientation.signs 3 0x32b882a732a5))).map Grid.toRows)
private def box28022_13_gram2_run64 : Option (Grid 12) := box28022_13_gram2_run64Rows.map Grid.ofRows
private theorem box28022_13_gram2_run64_eq : (box28022_13_gram2_run32.bind (run row28022Orientation.signs 3 0x32b882a732a5)) = box28022_13_gram2_run64 := by decide +kernel

private theorem box28022_13_gram2_run : box28022_13_gram1_left.bind (run row28022Orientation.signs 67 0x32b882a732a552a4a893a253b2915291926195b054b042b0b49052902190b2605210321052a7a28760b46184b084a964a89395b150b1b69186918291b091b28192618261b490b290b19021909260a940a64060b46184b0848493809394839183b6918691b0916091b4818041b4909430b3986184b084849381939183908398b186b1b691b091) = box28022_13_gram2_run64 :=
  run_from_eq row28022Orientation.signs 32 35 0x32b882a732a552a4a893a253b2915291926195b054b042b0b49052902190b2605210321052a7a28760b46184b084a964a89395b150b1b69186918291b091b28192618261b490b290b19021909260a940a64060b46184b0848493809394839183b6918691b0916091b4818041b4909430b3986184b084849381939183908398b186b1b691b091 box28022_13_gram2_run0_eq (run_from_eq row28022Orientation.signs 32 3 0x32b882a732a552a4a893a253b2915291926195b054b042b0b49052902190b2605210321052a7a28760b46184b084a964a89395b150b1b69186918291b091b28192618261b490 box28022_13_gram2_run32_eq (box28022_13_gram2_run64_eq))

def box28022_13_gram2 : Tree 12 := .close 67 0x32b882a732a552a4a893a253b2915291926195b054b042b0b49052902190b2605210321052a7a28760b46184b084a964a89395b150b1b69186918291b091b28192618261b490b290b19021909260a940a64060b46184b0848493809394839183b6918691b0916091b4818041b4909430b3986184b084849381939183908398b186b1b691b091
private theorem box28022_13_gram2_checked : box28022_13_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_13_gram2_run (by decide +kernel)

private theorem box28022_13_gram3_run : box28022_13_gram1_right.bind (run row28022Orientation.signs 0 0x0) = box28022_13_gram1_right :=
  run_from_zero row28022Orientation.signs 0 box28022_13_gram1_right

private def box28022_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram1_right 0 0 3 11 (-148946893823443) false).map Grid.toRows)
private def box28022_13_gram3_left : Option (Grid 12) := box28022_13_gram3_leftRows.map Grid.ofRows
private theorem box28022_13_gram3_left_eq : splitChild? row28022Orientation.signs box28022_13_gram1_right 0 0 3 11 (-148946893823443) false = box28022_13_gram3_left := by decide +kernel

private def box28022_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram1_right 0 0 3 11 (-148946893823443) true).map Grid.toRows)
private def box28022_13_gram3_right : Option (Grid 12) := box28022_13_gram3_rightRows.map Grid.ofRows
private theorem box28022_13_gram3_right_eq : splitChild? row28022Orientation.signs box28022_13_gram1_right 0 0 3 11 (-148946893823443) true = box28022_13_gram3_right := by decide +kernel

private def box28022_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_13_gram4_run0 : Option (Grid 12) := box28022_13_gram4_run0Rows.map Grid.ofRows
private theorem box28022_13_gram4_run0_eq : (box28022_13_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_13_gram4_run0 := by decide +kernel

private theorem box28022_13_gram4_run : box28022_13_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_13_gram4_run0 :=
  box28022_13_gram4_run0_eq

def box28022_13_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_13_gram4_checked : box28022_13_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_13_gram4_run (by decide +kernel)

private def box28022_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram3_right.bind (run row28022Orientation.signs 10 0x639491438043943084939083b04398b3b493b083))).map Grid.toRows)
private def box28022_13_gram5_run0 : Option (Grid 12) := box28022_13_gram5_run0Rows.map Grid.ofRows
private theorem box28022_13_gram5_run0_eq : (box28022_13_gram3_right.bind (run row28022Orientation.signs 10 0x639491438043943084939083b04398b3b493b083)) = box28022_13_gram5_run0 := by decide +kernel

private theorem box28022_13_gram5_run : box28022_13_gram3_right.bind (run row28022Orientation.signs 10 0x639491438043943084939083b04398b3b493b083) = box28022_13_gram5_run0 :=
  box28022_13_gram5_run0_eq

private def box28022_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram5_run0 0 0 1 11 (99212797651068) false).map Grid.toRows)
private def box28022_13_gram5_left : Option (Grid 12) := box28022_13_gram5_leftRows.map Grid.ofRows
private theorem box28022_13_gram5_left_eq : splitChild? row28022Orientation.signs box28022_13_gram5_run0 0 0 1 11 (99212797651068) false = box28022_13_gram5_left := by decide +kernel

private def box28022_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram5_run0 0 0 1 11 (99212797651068) true).map Grid.toRows)
private def box28022_13_gram5_right : Option (Grid 12) := box28022_13_gram5_rightRows.map Grid.ofRows
private theorem box28022_13_gram5_right_eq : splitChild? row28022Orientation.signs box28022_13_gram5_run0 0 0 1 11 (99212797651068) true = box28022_13_gram5_right := by decide +kernel

private def box28022_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram5_left.bind (run row28022Orientation.signs 17 0xa65365a4a65354b1541065a4a65365b165915091a6405410a05395b150b1b691b481))).map Grid.toRows)
private def box28022_13_gram6_run0 : Option (Grid 12) := box28022_13_gram6_run0Rows.map Grid.ofRows
private theorem box28022_13_gram6_run0_eq : (box28022_13_gram5_left.bind (run row28022Orientation.signs 17 0xa65365a4a65354b1541065a4a65365b165915091a6405410a05395b150b1b691b481)) = box28022_13_gram6_run0 := by decide +kernel

private theorem box28022_13_gram6_run : box28022_13_gram5_left.bind (run row28022Orientation.signs 17 0xa65365a4a65354b1541065a4a65365b165915091a6405410a05395b150b1b691b481) = box28022_13_gram6_run0 :=
  box28022_13_gram6_run0_eq

private def box28022_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram6_run0 0 0 3 11 (-133634016396197) false).map Grid.toRows)
private def box28022_13_gram6_left : Option (Grid 12) := box28022_13_gram6_leftRows.map Grid.ofRows
private theorem box28022_13_gram6_left_eq : splitChild? row28022Orientation.signs box28022_13_gram6_run0 0 0 3 11 (-133634016396197) false = box28022_13_gram6_left := by decide +kernel

private def box28022_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram6_run0 0 0 3 11 (-133634016396197) true).map Grid.toRows)
private def box28022_13_gram6_right : Option (Grid 12) := box28022_13_gram6_rightRows.map Grid.ofRows
private theorem box28022_13_gram6_right_eq : splitChild? row28022Orientation.signs box28022_13_gram6_run0 0 0 3 11 (-133634016396197) true = box28022_13_gram6_right := by decide +kernel

private def box28022_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram6_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_13_gram7_run0 : Option (Grid 12) := box28022_13_gram7_run0Rows.map Grid.ofRows
private theorem box28022_13_gram7_run0_eq : (box28022_13_gram6_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_13_gram7_run0 := by decide +kernel

private theorem box28022_13_gram7_run : box28022_13_gram6_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_13_gram7_run0 :=
  box28022_13_gram7_run0_eq

def box28022_13_gram7 : Tree 12 := .close 1 0xb031
private theorem box28022_13_gram7_checked : box28022_13_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_13_gram7_run (by decide +kernel)

private def box28022_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram6_right.bind (run row28022Orientation.signs 32 0x50a4a062a29160915091926195b021909260a287a1b56184ba93a893a19381939183a953a6538691639160915091534195b0823065a463946184a96484938193b0938093948391839083b04354b18691509195b098b3b493b083))).map Grid.toRows)
private def box28022_13_gram8_run0 : Option (Grid 12) := box28022_13_gram8_run0Rows.map Grid.ofRows
private theorem box28022_13_gram8_run0_eq : (box28022_13_gram6_right.bind (run row28022Orientation.signs 32 0x50a4a062a29160915091926195b021909260a287a1b56184ba93a893a19381939183a953a6538691639160915091534195b0823065a463946184a96484938193b0938093948391839083b04354b18691509195b098b3b493b083)) = box28022_13_gram8_run0 := by decide +kernel

private def box28022_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram8_run0.bind (run row28022Orientation.signs 13 0x50a4a062a29160915091926195b021909260a287a1b56184ba93))).map Grid.toRows)
private def box28022_13_gram8_run32 : Option (Grid 12) := box28022_13_gram8_run32Rows.map Grid.ofRows
private theorem box28022_13_gram8_run32_eq : (box28022_13_gram8_run0.bind (run row28022Orientation.signs 13 0x50a4a062a29160915091926195b021909260a287a1b56184ba93)) = box28022_13_gram8_run32 := by decide +kernel

private theorem box28022_13_gram8_run : box28022_13_gram6_right.bind (run row28022Orientation.signs 45 0x50a4a062a29160915091926195b021909260a287a1b56184ba93a893a19381939183a953a6538691639160915091534195b0823065a463946184a96484938193b0938093948391839083b04354b18691509195b098b3b493b083) = box28022_13_gram8_run32 :=
  run_from_eq row28022Orientation.signs 32 13 0x50a4a062a29160915091926195b021909260a287a1b56184ba93a893a19381939183a953a6538691639160915091534195b0823065a463946184a96484938193b0938093948391839083b04354b18691509195b098b3b493b083 box28022_13_gram8_run0_eq (box28022_13_gram8_run32_eq)

def box28022_13_gram8 : Tree 12 := .close 45 0x50a4a062a29160915091926195b021909260a287a1b56184ba93a893a19381939183a953a6538691639160915091534195b0823065a463946184a96484938193b0938093948391839083b04354b18691509195b098b3b493b083
private theorem box28022_13_gram8_checked : box28022_13_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box28022_13_gram8_run (by decide +kernel)

def box28022_13_gram6 : Tree 12 := .split 17 0xa65365a4a65354b1541065a4a65365b165915091a6405410a05395b150b1b691b481 3 11 (-133634016396197) box28022_13_gram7 box28022_13_gram8
private theorem box28022_13_gram6_checked : box28022_13_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box28022_13_gram6_run box28022_13_gram6_left_eq box28022_13_gram6_right_eq box28022_13_gram7_checked box28022_13_gram8_checked

private def box28022_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram5_right.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_13_gram9_run0 : Option (Grid 12) := box28022_13_gram9_run0Rows.map Grid.ofRows
private theorem box28022_13_gram9_run0_eq : (box28022_13_gram5_right.bind (run row28022Orientation.signs 1 0xb031)) = box28022_13_gram9_run0 := by decide +kernel

private theorem box28022_13_gram9_run : box28022_13_gram5_right.bind (run row28022Orientation.signs 1 0xb031) = box28022_13_gram9_run0 :=
  box28022_13_gram9_run0_eq

def box28022_13_gram9 : Tree 12 := .close 1 0xb031
private theorem box28022_13_gram9_checked : box28022_13_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box28022_13_gram9_run (by decide +kernel)

def box28022_13_gram5 : Tree 12 := .split 10 0x639491438043943084939083b04398b3b493b083 1 11 (99212797651068) box28022_13_gram6 box28022_13_gram9
private theorem box28022_13_gram5_checked : box28022_13_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box28022_13_gram5_run box28022_13_gram5_left_eq box28022_13_gram5_right_eq box28022_13_gram6_checked box28022_13_gram9_checked

def box28022_13_gram3 : Tree 12 := .split 0 0x0 3 11 (-148946893823443) box28022_13_gram4 box28022_13_gram5
private theorem box28022_13_gram3_checked : box28022_13_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_13_gram3_run box28022_13_gram3_left_eq box28022_13_gram3_right_eq box28022_13_gram4_checked box28022_13_gram5_checked

def box28022_13_gram1 : Tree 12 := .split 1 0xb493 1 11 (78737998230136) box28022_13_gram2 box28022_13_gram3
private theorem box28022_13_gram1_checked : box28022_13_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_13_gram1_run box28022_13_gram1_left_eq box28022_13_gram1_right_eq box28022_13_gram2_checked box28022_13_gram3_checked

private theorem box28022_13_gram10_run : box28022_13_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_13_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_13_gram0_right

private def box28022_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram0_right 0 0 1 11 (85816210832091) false).map Grid.toRows)
private def box28022_13_gram10_left : Option (Grid 12) := box28022_13_gram10_leftRows.map Grid.ofRows
private theorem box28022_13_gram10_left_eq : splitChild? row28022Orientation.signs box28022_13_gram0_right 0 0 1 11 (85816210832091) false = box28022_13_gram10_left := by decide +kernel

private def box28022_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram0_right 0 0 1 11 (85816210832091) true).map Grid.toRows)
private def box28022_13_gram10_right : Option (Grid 12) := box28022_13_gram10_rightRows.map Grid.ofRows
private theorem box28022_13_gram10_right_eq : splitChild? row28022Orientation.signs box28022_13_gram0_right 0 0 1 11 (85816210832091) true = box28022_13_gram10_right := by decide +kernel

private def box28022_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram10_left.bind (run row28022Orientation.signs 32 0xa092a062a952a2915291926195b052902190a287a1b56184ba64a964a893a653a053b6918691659182915091926195b021906184a96498b3a653869165915091926195b02190b3405091926195b052b06590b2902190926063b963b460b4618481939143b043b6918691b09160915091b48195b0b49098b3819394839143b04350b1b091b48194b0b490b190b340b430b31081939143b043b091b481b4909430b39884938193b0939183908398b1b091))).map Grid.toRows)
private def box28022_13_gram11_run0 : Option (Grid 12) := box28022_13_gram11_run0Rows.map Grid.ofRows
private theorem box28022_13_gram11_run0_eq : (box28022_13_gram10_left.bind (run row28022Orientation.signs 32 0xa092a062a952a2915291926195b052902190a287a1b56184ba64a964a893a653a053b6918691659182915091926195b021906184a96498b3a653869165915091926195b02190b3405091926195b052b06590b2902190926063b963b460b4618481939143b043b6918691b09160915091b48195b0b49098b3819394839143b04350b1b091b48194b0b490b190b340b430b31081939143b043b091b481b4909430b39884938193b0939183908398b1b091)) = box28022_13_gram11_run0 := by decide +kernel

private def box28022_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram11_run0.bind (run row28022Orientation.signs 32 0xa092a062a952a2915291926195b052902190a287a1b56184ba64a964a893a653a053b6918691659182915091926195b021906184a96498b3a653869165915091926195b02190b3405091926195b052b06590b2902190926063b963b460b4618481939143b043b6918691b09160915091))).map Grid.toRows)
private def box28022_13_gram11_run32 : Option (Grid 12) := box28022_13_gram11_run32Rows.map Grid.ofRows
private theorem box28022_13_gram11_run32_eq : (box28022_13_gram11_run0.bind (run row28022Orientation.signs 32 0xa092a062a952a2915291926195b052902190a287a1b56184ba64a964a893a653a053b6918691659182915091926195b021906184a96498b3a653869165915091926195b02190b3405091926195b052b06590b2902190926063b963b460b4618481939143b043b6918691b09160915091)) = box28022_13_gram11_run32 := by decide +kernel

private def box28022_13_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram11_run32.bind (run row28022Orientation.signs 24 0xa092a062a952a2915291926195b052902190a287a1b56184ba64a964a893a653a053b6918691659182915091926195b0))).map Grid.toRows)
private def box28022_13_gram11_run64 : Option (Grid 12) := box28022_13_gram11_run64Rows.map Grid.ofRows
private theorem box28022_13_gram11_run64_eq : (box28022_13_gram11_run32.bind (run row28022Orientation.signs 24 0xa092a062a952a2915291926195b052902190a287a1b56184ba64a964a893a653a053b6918691659182915091926195b0)) = box28022_13_gram11_run64 := by decide +kernel

private theorem box28022_13_gram11_run : box28022_13_gram10_left.bind (run row28022Orientation.signs 88 0xa092a062a952a2915291926195b052902190a287a1b56184ba64a964a893a653a053b6918691659182915091926195b021906184a96498b3a653869165915091926195b02190b3405091926195b052b06590b2902190926063b963b460b4618481939143b043b6918691b09160915091b48195b0b49098b3819394839143b04350b1b091b48194b0b490b190b340b430b31081939143b043b091b481b4909430b39884938193b0939183908398b1b091) = box28022_13_gram11_run64 :=
  run_from_eq row28022Orientation.signs 32 56 0xa092a062a952a2915291926195b052902190a287a1b56184ba64a964a893a653a053b6918691659182915091926195b021906184a96498b3a653869165915091926195b02190b3405091926195b052b06590b2902190926063b963b460b4618481939143b043b6918691b09160915091b48195b0b49098b3819394839143b04350b1b091b48194b0b490b190b340b430b31081939143b043b091b481b4909430b39884938193b0939183908398b1b091 box28022_13_gram11_run0_eq (run_from_eq row28022Orientation.signs 32 24 0xa092a062a952a2915291926195b052902190a287a1b56184ba64a964a893a653a053b6918691659182915091926195b021906184a96498b3a653869165915091926195b02190b3405091926195b052b06590b2902190926063b963b460b4618481939143b043b6918691b09160915091 box28022_13_gram11_run32_eq (box28022_13_gram11_run64_eq))

def box28022_13_gram11 : Tree 12 := .close 88 0xa092a062a952a2915291926195b052902190a287a1b56184ba64a964a893a653a053b6918691659182915091926195b021906184a96498b3a653869165915091926195b02190b3405091926195b052b06590b2902190926063b963b460b4618481939143b043b6918691b09160915091b48195b0b49098b3819394839143b04350b1b091b48194b0b490b190b340b430b31081939143b043b091b481b4909430b39884938193b0939183908398b1b091
private theorem box28022_13_gram11_checked : box28022_13_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box28022_13_gram11_run (by decide +kernel)

private def box28022_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram10_right.bind (run row28022Orientation.signs 1 0xb195))).map Grid.toRows)
private def box28022_13_gram12_run0 : Option (Grid 12) := box28022_13_gram12_run0Rows.map Grid.ofRows
private theorem box28022_13_gram12_run0_eq : (box28022_13_gram10_right.bind (run row28022Orientation.signs 1 0xb195)) = box28022_13_gram12_run0 := by decide +kernel

private theorem box28022_13_gram12_run : box28022_13_gram10_right.bind (run row28022Orientation.signs 1 0xb195) = box28022_13_gram12_run0 :=
  box28022_13_gram12_run0_eq

private def box28022_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram12_run0 0 0 3 11 (-73001715535640) false).map Grid.toRows)
private def box28022_13_gram12_left : Option (Grid 12) := box28022_13_gram12_leftRows.map Grid.ofRows
private theorem box28022_13_gram12_left_eq : splitChild? row28022Orientation.signs box28022_13_gram12_run0 0 0 3 11 (-73001715535640) false = box28022_13_gram12_left := by decide +kernel

private def box28022_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram12_run0 0 0 3 11 (-73001715535640) true).map Grid.toRows)
private def box28022_13_gram12_right : Option (Grid 12) := box28022_13_gram12_rightRows.map Grid.ofRows
private theorem box28022_13_gram12_right_eq : splitChild? row28022Orientation.signs box28022_13_gram12_run0 0 0 3 11 (-73001715535640) true = box28022_13_gram12_right := by decide +kernel

private theorem box28022_13_gram13_run : box28022_13_gram12_left.bind (run row28022Orientation.signs 0 0x0) = box28022_13_gram12_left :=
  run_from_zero row28022Orientation.signs 0 box28022_13_gram12_left

private def box28022_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram12_left 0 0 1 11 (110765735329454) false).map Grid.toRows)
private def box28022_13_gram13_left : Option (Grid 12) := box28022_13_gram13_leftRows.map Grid.ofRows
private theorem box28022_13_gram13_left_eq : splitChild? row28022Orientation.signs box28022_13_gram12_left 0 0 1 11 (110765735329454) false = box28022_13_gram13_left := by decide +kernel

private def box28022_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram12_left 0 0 1 11 (110765735329454) true).map Grid.toRows)
private def box28022_13_gram13_right : Option (Grid 12) := box28022_13_gram13_rightRows.map Grid.ofRows
private theorem box28022_13_gram13_right_eq : splitChild? row28022Orientation.signs box28022_13_gram12_left 0 0 1 11 (110765735329454) true = box28022_13_gram13_right := by decide +kernel

private def box28022_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram13_left.bind (run row28022Orientation.signs 3 0x659195b1b091))).map Grid.toRows)
private def box28022_13_gram14_run0 : Option (Grid 12) := box28022_13_gram14_run0Rows.map Grid.ofRows
private theorem box28022_13_gram14_run0_eq : (box28022_13_gram13_left.bind (run row28022Orientation.signs 3 0x659195b1b091)) = box28022_13_gram14_run0 := by decide +kernel

private theorem box28022_13_gram14_run : box28022_13_gram13_left.bind (run row28022Orientation.signs 3 0x659195b1b091) = box28022_13_gram14_run0 :=
  box28022_13_gram14_run0_eq

private def box28022_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram14_run0 0 0 3 11 (-95661427252296) false).map Grid.toRows)
private def box28022_13_gram14_left : Option (Grid 12) := box28022_13_gram14_leftRows.map Grid.ofRows
private theorem box28022_13_gram14_left_eq : splitChild? row28022Orientation.signs box28022_13_gram14_run0 0 0 3 11 (-95661427252296) false = box28022_13_gram14_left := by decide +kernel

private def box28022_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram14_run0 0 0 3 11 (-95661427252296) true).map Grid.toRows)
private def box28022_13_gram14_right : Option (Grid 12) := box28022_13_gram14_rightRows.map Grid.ofRows
private theorem box28022_13_gram14_right_eq : splitChild? row28022Orientation.signs box28022_13_gram14_run0 0 0 3 11 (-95661427252296) true = box28022_13_gram14_right := by decide +kernel

private def box28022_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram14_left.bind (run row28022Orientation.signs 2 0xb493b083))).map Grid.toRows)
private def box28022_13_gram15_run0 : Option (Grid 12) := box28022_13_gram15_run0Rows.map Grid.ofRows
private theorem box28022_13_gram15_run0_eq : (box28022_13_gram14_left.bind (run row28022Orientation.signs 2 0xb493b083)) = box28022_13_gram15_run0 := by decide +kernel

private theorem box28022_13_gram15_run : box28022_13_gram14_left.bind (run row28022Orientation.signs 2 0xb493b083) = box28022_13_gram15_run0 :=
  box28022_13_gram15_run0_eq

private def box28022_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram15_run0 0 0 1 11 (98290973080772) false).map Grid.toRows)
private def box28022_13_gram15_left : Option (Grid 12) := box28022_13_gram15_leftRows.map Grid.ofRows
private theorem box28022_13_gram15_left_eq : splitChild? row28022Orientation.signs box28022_13_gram15_run0 0 0 1 11 (98290973080772) false = box28022_13_gram15_left := by decide +kernel

private def box28022_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram15_run0 0 0 1 11 (98290973080772) true).map Grid.toRows)
private def box28022_13_gram15_right : Option (Grid 12) := box28022_13_gram15_rightRows.map Grid.ofRows
private theorem box28022_13_gram15_right_eq : splitChild? row28022Orientation.signs box28022_13_gram15_run0 0 0 1 11 (98290973080772) true = box28022_13_gram15_right := by decide +kernel

private def box28022_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram15_left.bind (run row28022Orientation.signs 10 0x65a4a640541063b9a05365b150b1b691b091b481))).map Grid.toRows)
private def box28022_13_gram16_run0 : Option (Grid 12) := box28022_13_gram16_run0Rows.map Grid.ofRows
private theorem box28022_13_gram16_run0_eq : (box28022_13_gram15_left.bind (run row28022Orientation.signs 10 0x65a4a640541063b9a05365b150b1b691b091b481)) = box28022_13_gram16_run0 := by decide +kernel

private theorem box28022_13_gram16_run : box28022_13_gram15_left.bind (run row28022Orientation.signs 10 0x65a4a640541063b9a05365b150b1b691b091b481) = box28022_13_gram16_run0 :=
  box28022_13_gram16_run0_eq

private def box28022_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram16_run0 0 0 3 11 (-106991283110624) false).map Grid.toRows)
private def box28022_13_gram16_left : Option (Grid 12) := box28022_13_gram16_leftRows.map Grid.ofRows
private theorem box28022_13_gram16_left_eq : splitChild? row28022Orientation.signs box28022_13_gram16_run0 0 0 3 11 (-106991283110624) false = box28022_13_gram16_left := by decide +kernel

private def box28022_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram16_run0 0 0 3 11 (-106991283110624) true).map Grid.toRows)
private def box28022_13_gram16_right : Option (Grid 12) := box28022_13_gram16_rightRows.map Grid.ofRows
private theorem box28022_13_gram16_right_eq : splitChild? row28022Orientation.signs box28022_13_gram16_run0 0 0 3 11 (-106991283110624) true = box28022_13_gram16_right := by decide +kernel

private def box28022_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram16_left.bind (run row28022Orientation.signs 32 0xa084a092a872a291a0919281926182618621219082a7a287a953a06295b18691a2918291609192612160a287a1b560b46184ba93a8938193b483a953a6539143b6918691609195b0823063946184a96484938193b0938093948391839083a653869163b498b394b380b3b493b083))).map Grid.toRows)
private def box28022_13_gram17_run0 : Option (Grid 12) := box28022_13_gram17_run0Rows.map Grid.ofRows
private theorem box28022_13_gram17_run0_eq : (box28022_13_gram16_left.bind (run row28022Orientation.signs 32 0xa084a092a872a291a0919281926182618621219082a7a287a953a06295b18691a2918291609192612160a287a1b560b46184ba93a8938193b483a953a6539143b6918691609195b0823063946184a96484938193b0938093948391839083a653869163b498b394b380b3b493b083)) = box28022_13_gram17_run0 := by decide +kernel

private def box28022_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram17_run0.bind (run row28022Orientation.signs 23 0xa084a092a872a291a0919281926182618621219082a7a287a953a06295b18691a2918291609192612160a287a1b5))).map Grid.toRows)
private def box28022_13_gram17_run32 : Option (Grid 12) := box28022_13_gram17_run32Rows.map Grid.ofRows
private theorem box28022_13_gram17_run32_eq : (box28022_13_gram17_run0.bind (run row28022Orientation.signs 23 0xa084a092a872a291a0919281926182618621219082a7a287a953a06295b18691a2918291609192612160a287a1b5)) = box28022_13_gram17_run32 := by decide +kernel

private theorem box28022_13_gram17_run : box28022_13_gram16_left.bind (run row28022Orientation.signs 55 0xa084a092a872a291a0919281926182618621219082a7a287a953a06295b18691a2918291609192612160a287a1b560b46184ba93a8938193b483a953a6539143b6918691609195b0823063946184a96484938193b0938093948391839083a653869163b498b394b380b3b493b083) = box28022_13_gram17_run32 :=
  run_from_eq row28022Orientation.signs 32 23 0xa084a092a872a291a0919281926182618621219082a7a287a953a06295b18691a2918291609192612160a287a1b560b46184ba93a8938193b483a953a6539143b6918691609195b0823063946184a96484938193b0938093948391839083a653869163b498b394b380b3b493b083 box28022_13_gram17_run0_eq (box28022_13_gram17_run32_eq)

def box28022_13_gram17 : Tree 12 := .close 55 0xa084a092a872a291a0919281926182618621219082a7a287a953a06295b18691a2918291609192612160a287a1b560b46184ba93a8938193b483a953a6539143b6918691609195b0823063946184a96484938193b0938093948391839083a653869163b498b394b380b3b493b083
private theorem box28022_13_gram17_checked : box28022_13_gram17.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box28022_13_gram17_run (by decide +kernel)

private def box28022_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram16_right.bind (run row28022Orientation.signs 13 0x914386916184a96494b386916091b4818493a65363b498b3b493))).map Grid.toRows)
private def box28022_13_gram18_run0 : Option (Grid 12) := box28022_13_gram18_run0Rows.map Grid.ofRows
private theorem box28022_13_gram18_run0_eq : (box28022_13_gram16_right.bind (run row28022Orientation.signs 13 0x914386916184a96494b386916091b4818493a65363b498b3b493)) = box28022_13_gram18_run0 := by decide +kernel

private theorem box28022_13_gram18_run : box28022_13_gram16_right.bind (run row28022Orientation.signs 13 0x914386916184a96494b386916091b4818493a65363b498b3b493) = box28022_13_gram18_run0 :=
  box28022_13_gram18_run0_eq

private def box28022_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram18_run0 0 0 1 11 (92053591956431) false).map Grid.toRows)
private def box28022_13_gram18_left : Option (Grid 12) := box28022_13_gram18_leftRows.map Grid.ofRows
private theorem box28022_13_gram18_left_eq : splitChild? row28022Orientation.signs box28022_13_gram18_run0 0 0 1 11 (92053591956431) false = box28022_13_gram18_left := by decide +kernel

private def box28022_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram18_run0 0 0 1 11 (92053591956431) true).map Grid.toRows)
private def box28022_13_gram18_right : Option (Grid 12) := box28022_13_gram18_rightRows.map Grid.ofRows
private theorem box28022_13_gram18_right_eq : splitChild? row28022Orientation.signs box28022_13_gram18_run0 0 0 1 11 (92053591956431) true = box28022_13_gram18_right := by decide +kernel

private def box28022_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram18_left.bind (run row28022Orientation.signs 18 0x612021a9a287a893a291926182612160a1b560b4ba64a96494b3a953b04395b1b691b481))).map Grid.toRows)
private def box28022_13_gram19_run0 : Option (Grid 12) := box28022_13_gram19_run0Rows.map Grid.ofRows
private theorem box28022_13_gram19_run0_eq : (box28022_13_gram18_left.bind (run row28022Orientation.signs 18 0x612021a9a287a893a291926182612160a1b560b4ba64a96494b3a953b04395b1b691b481)) = box28022_13_gram19_run0 := by decide +kernel

private theorem box28022_13_gram19_run : box28022_13_gram18_left.bind (run row28022Orientation.signs 18 0x612021a9a287a893a291926182612160a1b560b4ba64a96494b3a953b04395b1b691b481) = box28022_13_gram19_run0 :=
  box28022_13_gram19_run0_eq

def box28022_13_gram19 : Tree 12 := .close 18 0x612021a9a287a893a291926182612160a1b560b4ba64a96494b3a953b04395b1b691b481
private theorem box28022_13_gram19_checked : box28022_13_gram19.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box28022_13_gram19_run (by decide +kernel)

private def box28022_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram18_right.bind (run row28022Orientation.signs 16 0xb691ba51b6516184a953a15395b186916091534191b5a19565a4a95395b154b1))).map Grid.toRows)
private def box28022_13_gram20_run0 : Option (Grid 12) := box28022_13_gram20_run0Rows.map Grid.ofRows
private theorem box28022_13_gram20_run0_eq : (box28022_13_gram18_right.bind (run row28022Orientation.signs 16 0xb691ba51b6516184a953a15395b186916091534191b5a19565a4a95395b154b1)) = box28022_13_gram20_run0 := by decide +kernel

private theorem box28022_13_gram20_run : box28022_13_gram18_right.bind (run row28022Orientation.signs 16 0xb691ba51b6516184a953a15395b186916091534191b5a19565a4a95395b154b1) = box28022_13_gram20_run0 :=
  box28022_13_gram20_run0_eq

private def box28022_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram20_run0 0 0 3 11 (-101326355181460) false).map Grid.toRows)
private def box28022_13_gram20_left : Option (Grid 12) := box28022_13_gram20_leftRows.map Grid.ofRows
private theorem box28022_13_gram20_left_eq : splitChild? row28022Orientation.signs box28022_13_gram20_run0 0 0 3 11 (-101326355181460) false = box28022_13_gram20_left := by decide +kernel

private def box28022_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram20_run0 0 0 3 11 (-101326355181460) true).map Grid.toRows)
private def box28022_13_gram20_right : Option (Grid 12) := box28022_13_gram20_rightRows.map Grid.ofRows
private theorem box28022_13_gram20_right_eq : splitChild? row28022Orientation.signs box28022_13_gram20_run0 0 0 3 11 (-101326355181460) true = box28022_13_gram20_right := by decide +kernel

private def box28022_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram20_left.bind (run row28022Orientation.signs 32 0x21b8b298219882a7b284a864a65365b1b6918691a291b481b261926182615341b290219082a74296a1b565a46184a964ba93a8938493819394839083914354b18691a2919261216063b9a19560b4a96498b394b3b493b083))).map Grid.toRows)
private def box28022_13_gram21_run0 : Option (Grid 12) := box28022_13_gram21_run0Rows.map Grid.ofRows
private theorem box28022_13_gram21_run0_eq : (box28022_13_gram20_left.bind (run row28022Orientation.signs 32 0x21b8b298219882a7b284a864a65365b1b6918691a291b481b261926182615341b290219082a74296a1b565a46184a964ba93a8938493819394839083914354b18691a2919261216063b9a19560b4a96498b394b3b493b083)) = box28022_13_gram21_run0 := by decide +kernel

private def box28022_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram21_run0.bind (run row28022Orientation.signs 12 0x21b8b298219882a7b284a864a65365b1b6918691a291b481))).map Grid.toRows)
private def box28022_13_gram21_run32 : Option (Grid 12) := box28022_13_gram21_run32Rows.map Grid.ofRows
private theorem box28022_13_gram21_run32_eq : (box28022_13_gram21_run0.bind (run row28022Orientation.signs 12 0x21b8b298219882a7b284a864a65365b1b6918691a291b481)) = box28022_13_gram21_run32 := by decide +kernel

private theorem box28022_13_gram21_run : box28022_13_gram20_left.bind (run row28022Orientation.signs 44 0x21b8b298219882a7b284a864a65365b1b6918691a291b481b261926182615341b290219082a74296a1b565a46184a964ba93a8938493819394839083914354b18691a2919261216063b9a19560b4a96498b394b3b493b083) = box28022_13_gram21_run32 :=
  run_from_eq row28022Orientation.signs 32 12 0x21b8b298219882a7b284a864a65365b1b6918691a291b481b261926182615341b290219082a74296a1b565a46184a964ba93a8938493819394839083914354b18691a2919261216063b9a19560b4a96498b394b3b493b083 box28022_13_gram21_run0_eq (box28022_13_gram21_run32_eq)

def box28022_13_gram21 : Tree 12 := .close 44 0x21b8b298219882a7b284a864a65365b1b6918691a291b481b261926182615341b290219082a74296a1b565a46184a964ba93a8938493819394839083914354b18691a2919261216063b9a19560b4a96498b394b3b493b083
private theorem box28022_13_gram21_checked : box28022_13_gram21.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box28022_13_gram21_run (by decide +kernel)

private def box28022_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram20_right.bind (run row28022Orientation.signs 32 0x806480726072706286916091768171907620712071ba70ba97b871b8b7a882a76184a864ba93a893849390839143a0628691a29192612160a1b5a6b4a1b4a0b460b4a964a9b398b394b3b493b083ba53))).map Grid.toRows)
private def box28022_13_gram22_run0 : Option (Grid 12) := box28022_13_gram22_run0Rows.map Grid.ofRows
private theorem box28022_13_gram22_run0_eq : (box28022_13_gram20_right.bind (run row28022Orientation.signs 32 0x806480726072706286916091768171907620712071ba70ba97b871b8b7a882a76184a864ba93a893849390839143a0628691a29192612160a1b5a6b4a1b4a0b460b4a964a9b398b394b3b493b083ba53)) = box28022_13_gram22_run0 := by decide +kernel

private def box28022_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram22_run0.bind (run row28022Orientation.signs 8 0x80648072607270628691609176817190))).map Grid.toRows)
private def box28022_13_gram22_run32 : Option (Grid 12) := box28022_13_gram22_run32Rows.map Grid.ofRows
private theorem box28022_13_gram22_run32_eq : (box28022_13_gram22_run0.bind (run row28022Orientation.signs 8 0x80648072607270628691609176817190)) = box28022_13_gram22_run32 := by decide +kernel

private theorem box28022_13_gram22_run : box28022_13_gram20_right.bind (run row28022Orientation.signs 40 0x806480726072706286916091768171907620712071ba70ba97b871b8b7a882a76184a864ba93a893849390839143a0628691a29192612160a1b5a6b4a1b4a0b460b4a964a9b398b394b3b493b083ba53) = box28022_13_gram22_run32 :=
  run_from_eq row28022Orientation.signs 32 8 0x806480726072706286916091768171907620712071ba70ba97b871b8b7a882a76184a864ba93a893849390839143a0628691a29192612160a1b5a6b4a1b4a0b460b4a964a9b398b394b3b493b083ba53 box28022_13_gram22_run0_eq (box28022_13_gram22_run32_eq)

def box28022_13_gram22 : Tree 12 := .close 40 0x806480726072706286916091768171907620712071ba70ba97b871b8b7a882a76184a864ba93a893849390839143a0628691a29192612160a1b5a6b4a1b4a0b460b4a964a9b398b394b3b493b083ba53
private theorem box28022_13_gram22_checked : box28022_13_gram22.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box28022_13_gram22_run (by decide +kernel)

def box28022_13_gram20 : Tree 12 := .split 16 0xb691ba51b6516184a953a15395b186916091534191b5a19565a4a95395b154b1 3 11 (-101326355181460) box28022_13_gram21 box28022_13_gram22
private theorem box28022_13_gram20_checked : box28022_13_gram20.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box28022_13_gram20_run box28022_13_gram20_left_eq box28022_13_gram20_right_eq box28022_13_gram21_checked box28022_13_gram22_checked

def box28022_13_gram18 : Tree 12 := .split 13 0x914386916184a96494b386916091b4818493a65363b498b3b493 1 11 (92053591956431) box28022_13_gram19 box28022_13_gram20
private theorem box28022_13_gram18_checked : box28022_13_gram18.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box28022_13_gram18_run box28022_13_gram18_left_eq box28022_13_gram18_right_eq box28022_13_gram19_checked box28022_13_gram20_checked

def box28022_13_gram16 : Tree 12 := .split 10 0x65a4a640541063b9a05365b150b1b691b091b481 3 11 (-106991283110624) box28022_13_gram17 box28022_13_gram18
private theorem box28022_13_gram16_checked : box28022_13_gram16.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box28022_13_gram16_run box28022_13_gram16_left_eq box28022_13_gram16_right_eq box28022_13_gram17_checked box28022_13_gram18_checked

private def box28022_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram15_right.bind (run row28022Orientation.signs 10 0xb45154b1b691b451a640541091b5a05350b1b051))).map Grid.toRows)
private def box28022_13_gram23_run0 : Option (Grid 12) := box28022_13_gram23_run0Rows.map Grid.ofRows
private theorem box28022_13_gram23_run0_eq : (box28022_13_gram15_right.bind (run row28022Orientation.signs 10 0xb45154b1b691b451a640541091b5a05350b1b051)) = box28022_13_gram23_run0 := by decide +kernel

private theorem box28022_13_gram23_run : box28022_13_gram15_right.bind (run row28022Orientation.signs 10 0xb45154b1b691b451a640541091b5a05350b1b051) = box28022_13_gram23_run0 :=
  box28022_13_gram23_run0_eq

private def box28022_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram23_run0 0 0 3 11 (-106991283110624) false).map Grid.toRows)
private def box28022_13_gram23_left : Option (Grid 12) := box28022_13_gram23_leftRows.map Grid.ofRows
private theorem box28022_13_gram23_left_eq : splitChild? row28022Orientation.signs box28022_13_gram23_run0 0 0 3 11 (-106991283110624) false = box28022_13_gram23_left := by decide +kernel

private def box28022_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram23_run0 0 0 3 11 (-106991283110624) true).map Grid.toRows)
private def box28022_13_gram23_right : Option (Grid 12) := box28022_13_gram23_rightRows.map Grid.ofRows
private theorem box28022_13_gram23_right_eq : splitChild? row28022Orientation.signs box28022_13_gram23_run0 0 0 3 11 (-106991283110624) true = box28022_13_gram23_right := by decide +kernel

private def box28022_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram23_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_13_gram24_run0 : Option (Grid 12) := box28022_13_gram24_run0Rows.map Grid.ofRows
private theorem box28022_13_gram24_run0_eq : (box28022_13_gram23_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_13_gram24_run0 := by decide +kernel

private theorem box28022_13_gram24_run : box28022_13_gram23_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_13_gram24_run0 :=
  box28022_13_gram24_run0_eq

def box28022_13_gram24 : Tree 12 := .close 1 0xb031
private theorem box28022_13_gram24_checked : box28022_13_gram24.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box28022_13_gram24_run (by decide +kernel)

private def box28022_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram23_right.bind (run row28022Orientation.signs 32 0x50a4a06254b1a2916091509192612190a287a195a893b493a953a653926182619431216063b96184a9648193a653914395b165b18691609165a4618484938193948390839143869163b498b394b3b493))).map Grid.toRows)
private def box28022_13_gram25_run0 : Option (Grid 12) := box28022_13_gram25_run0Rows.map Grid.ofRows
private theorem box28022_13_gram25_run0_eq : (box28022_13_gram23_right.bind (run row28022Orientation.signs 32 0x50a4a06254b1a2916091509192612190a287a195a893b493a953a653926182619431216063b96184a9648193a653914395b165b18691609165a4618484938193948390839143869163b498b394b3b493)) = box28022_13_gram25_run0 := by decide +kernel

private def box28022_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram25_run0.bind (run row28022Orientation.signs 8 0x50a4a06254b1a2916091509192612190))).map Grid.toRows)
private def box28022_13_gram25_run32 : Option (Grid 12) := box28022_13_gram25_run32Rows.map Grid.ofRows
private theorem box28022_13_gram25_run32_eq : (box28022_13_gram25_run0.bind (run row28022Orientation.signs 8 0x50a4a06254b1a2916091509192612190)) = box28022_13_gram25_run32 := by decide +kernel

private theorem box28022_13_gram25_run : box28022_13_gram23_right.bind (run row28022Orientation.signs 40 0x50a4a06254b1a2916091509192612190a287a195a893b493a953a653926182619431216063b96184a9648193a653914395b165b18691609165a4618484938193948390839143869163b498b394b3b493) = box28022_13_gram25_run32 :=
  run_from_eq row28022Orientation.signs 32 8 0x50a4a06254b1a2916091509192612190a287a195a893b493a953a653926182619431216063b96184a9648193a653914395b165b18691609165a4618484938193948390839143869163b498b394b3b493 box28022_13_gram25_run0_eq (box28022_13_gram25_run32_eq)

def box28022_13_gram25 : Tree 12 := .close 40 0x50a4a06254b1a2916091509192612190a287a195a893b493a953a653926182619431216063b96184a9648193a653914395b165b18691609165a4618484938193948390839143869163b498b394b3b493
private theorem box28022_13_gram25_checked : box28022_13_gram25.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box28022_13_gram25_run (by decide +kernel)

def box28022_13_gram23 : Tree 12 := .split 10 0xb45154b1b691b451a640541091b5a05350b1b051 3 11 (-106991283110624) box28022_13_gram24 box28022_13_gram25
private theorem box28022_13_gram23_checked : box28022_13_gram23.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box28022_13_gram23_run box28022_13_gram23_left_eq box28022_13_gram23_right_eq box28022_13_gram24_checked box28022_13_gram25_checked

def box28022_13_gram15 : Tree 12 := .split 2 0xb493b083 1 11 (98290973080772) box28022_13_gram16 box28022_13_gram23
private theorem box28022_13_gram15_checked : box28022_13_gram15.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box28022_13_gram15_run box28022_13_gram15_left_eq box28022_13_gram15_right_eq box28022_13_gram16_checked box28022_13_gram23_checked

private def box28022_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram14_right.bind (run row28022Orientation.signs 2 0xb493b083))).map Grid.toRows)
private def box28022_13_gram26_run0 : Option (Grid 12) := box28022_13_gram26_run0Rows.map Grid.ofRows
private theorem box28022_13_gram26_run0_eq : (box28022_13_gram14_right.bind (run row28022Orientation.signs 2 0xb493b083)) = box28022_13_gram26_run0 := by decide +kernel

private theorem box28022_13_gram26_run : box28022_13_gram14_right.bind (run row28022Orientation.signs 2 0xb493b083) = box28022_13_gram26_run0 :=
  box28022_13_gram26_run0_eq

private def box28022_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram26_run0 0 0 1 11 (98290973080772) false).map Grid.toRows)
private def box28022_13_gram26_left : Option (Grid 12) := box28022_13_gram26_leftRows.map Grid.ofRows
private theorem box28022_13_gram26_left_eq : splitChild? row28022Orientation.signs box28022_13_gram26_run0 0 0 1 11 (98290973080772) false = box28022_13_gram26_left := by decide +kernel

private def box28022_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram26_run0 0 0 1 11 (98290973080772) true).map Grid.toRows)
private def box28022_13_gram26_right : Option (Grid 12) := box28022_13_gram26_rightRows.map Grid.ofRows
private theorem box28022_13_gram26_right_eq : splitChild? row28022Orientation.signs box28022_13_gram26_run0 0 0 1 11 (98290973080772) true = box28022_13_gram26_right := by decide +kernel

private def box28022_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram26_left.bind (run row28022Orientation.signs 4 0xb031b05350b1b091))).map Grid.toRows)
private def box28022_13_gram27_run0 : Option (Grid 12) := box28022_13_gram27_run0Rows.map Grid.ofRows
private theorem box28022_13_gram27_run0_eq : (box28022_13_gram26_left.bind (run row28022Orientation.signs 4 0xb031b05350b1b091)) = box28022_13_gram27_run0 := by decide +kernel

private theorem box28022_13_gram27_run : box28022_13_gram26_left.bind (run row28022Orientation.signs 4 0xb031b05350b1b091) = box28022_13_gram27_run0 :=
  box28022_13_gram27_run0_eq

def box28022_13_gram27 : Tree 12 := .close 4 0xb031b05350b1b091
private theorem box28022_13_gram27_checked : box28022_13_gram27.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box28022_13_gram27_run (by decide +kernel)

private def box28022_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram26_right.bind (run row28022Orientation.signs 20 0xa653a14063b963b465a4a05365b1b6915091b45195b154b1b091b451a640541091b5a05350b1b051))).map Grid.toRows)
private def box28022_13_gram28_run0 : Option (Grid 12) := box28022_13_gram28_run0Rows.map Grid.ofRows
private theorem box28022_13_gram28_run0_eq : (box28022_13_gram26_right.bind (run row28022Orientation.signs 20 0xa653a14063b963b465a4a05365b1b6915091b45195b154b1b091b451a640541091b5a05350b1b051)) = box28022_13_gram28_run0 := by decide +kernel

private theorem box28022_13_gram28_run : box28022_13_gram26_right.bind (run row28022Orientation.signs 20 0xa653a14063b963b465a4a05365b1b6915091b45195b154b1b091b451a640541091b5a05350b1b051) = box28022_13_gram28_run0 :=
  box28022_13_gram28_run0_eq

private def box28022_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram28_run0 0 0 3 11 (-84331571393968) false).map Grid.toRows)
private def box28022_13_gram28_left : Option (Grid 12) := box28022_13_gram28_leftRows.map Grid.ofRows
private theorem box28022_13_gram28_left_eq : splitChild? row28022Orientation.signs box28022_13_gram28_run0 0 0 3 11 (-84331571393968) false = box28022_13_gram28_left := by decide +kernel

private def box28022_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_13_gram28_run0 0 0 3 11 (-84331571393968) true).map Grid.toRows)
private def box28022_13_gram28_right : Option (Grid 12) := box28022_13_gram28_rightRows.map Grid.ofRows
private theorem box28022_13_gram28_right_eq : splitChild? row28022Orientation.signs box28022_13_gram28_run0 0 0 3 11 (-84331571393968) true = box28022_13_gram28_right := by decide +kernel

private def box28022_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram28_left.bind (run row28022Orientation.signs 32 0x90b5b062b240b296428682a74296b2839283a291926182612160321082a721868691a2919261826182a7218660b46184a864a291926182a72186b6918691a29192618261b651216082a760b465a46184a864b053b6918691a291509192612160a1b5a195a6b460b46184a964a9b3b4938493ba53b05395b1b6918691b0916091509153419431618484939083914354b18691ba51a195a96498b394b3b493))).map Grid.toRows)
private def box28022_13_gram29_run0 : Option (Grid 12) := box28022_13_gram29_run0Rows.map Grid.ofRows
private theorem box28022_13_gram29_run0_eq : (box28022_13_gram28_left.bind (run row28022Orientation.signs 32 0x90b5b062b240b296428682a74296b2839283a291926182612160321082a721868691a2919261826182a7218660b46184a864a291926182a72186b6918691a29192618261b651216082a760b465a46184a864b053b6918691a291509192612160a1b5a195a6b460b46184a964a9b3b4938493ba53b05395b1b6918691b0916091509153419431618484939083914354b18691ba51a195a96498b394b3b493)) = box28022_13_gram29_run0 := by decide +kernel

private def box28022_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram29_run0.bind (run row28022Orientation.signs 32 0x90b5b062b240b296428682a74296b2839283a291926182612160321082a721868691a2919261826182a7218660b46184a864a291926182a72186b6918691a29192618261b651216082a760b465a46184a864b053b6918691a29150919261))).map Grid.toRows)
private def box28022_13_gram29_run32 : Option (Grid 12) := box28022_13_gram29_run32Rows.map Grid.ofRows
private theorem box28022_13_gram29_run32_eq : (box28022_13_gram29_run0.bind (run row28022Orientation.signs 32 0x90b5b062b240b296428682a74296b2839283a291926182612160321082a721868691a2919261826182a7218660b46184a864a291926182a72186b6918691a29192618261b651216082a760b465a46184a864b053b6918691a29150919261)) = box28022_13_gram29_run32 := by decide +kernel

private def box28022_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram29_run32.bind (run row28022Orientation.signs 15 0x90b5b062b240b296428682a74296b2839283a291926182612160321082a7))).map Grid.toRows)
private def box28022_13_gram29_run64 : Option (Grid 12) := box28022_13_gram29_run64Rows.map Grid.ofRows
private theorem box28022_13_gram29_run64_eq : (box28022_13_gram29_run32.bind (run row28022Orientation.signs 15 0x90b5b062b240b296428682a74296b2839283a291926182612160321082a7)) = box28022_13_gram29_run64 := by decide +kernel

private theorem box28022_13_gram29_run : box28022_13_gram28_left.bind (run row28022Orientation.signs 79 0x90b5b062b240b296428682a74296b2839283a291926182612160321082a721868691a2919261826182a7218660b46184a864a291926182a72186b6918691a29192618261b651216082a760b465a46184a864b053b6918691a291509192612160a1b5a195a6b460b46184a964a9b3b4938493ba53b05395b1b6918691b0916091509153419431618484939083914354b18691ba51a195a96498b394b3b493) = box28022_13_gram29_run64 :=
  run_from_eq row28022Orientation.signs 32 47 0x90b5b062b240b296428682a74296b2839283a291926182612160321082a721868691a2919261826182a7218660b46184a864a291926182a72186b6918691a29192618261b651216082a760b465a46184a864b053b6918691a291509192612160a1b5a195a6b460b46184a964a9b3b4938493ba53b05395b1b6918691b0916091509153419431618484939083914354b18691ba51a195a96498b394b3b493 box28022_13_gram29_run0_eq (run_from_eq row28022Orientation.signs 32 15 0x90b5b062b240b296428682a74296b2839283a291926182612160321082a721868691a2919261826182a7218660b46184a864a291926182a72186b6918691a29192618261b651216082a760b465a46184a864b053b6918691a29150919261 box28022_13_gram29_run32_eq (box28022_13_gram29_run64_eq))

def box28022_13_gram29 : Tree 12 := .close 79 0x90b5b062b240b296428682a74296b2839283a291926182612160321082a721868691a2919261826182a7218660b46184a864a291926182a72186b6918691a29192618261b651216082a760b465a46184a864b053b6918691a291509192612160a1b5a195a6b460b46184a964a9b3b4938493ba53b05395b1b6918691b0916091509153419431618484939083914354b18691ba51a195a96498b394b3b493
private theorem box28022_13_gram29_checked : box28022_13_gram29.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box28022_13_gram29_run (by decide +kernel)

private def box28022_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram28_right.bind (run row28022Orientation.signs 3 0xb041b431b031))).map Grid.toRows)
private def box28022_13_gram30_run0 : Option (Grid 12) := box28022_13_gram30_run0Rows.map Grid.ofRows
private theorem box28022_13_gram30_run0_eq : (box28022_13_gram28_right.bind (run row28022Orientation.signs 3 0xb041b431b031)) = box28022_13_gram30_run0 := by decide +kernel

private theorem box28022_13_gram30_run : box28022_13_gram28_right.bind (run row28022Orientation.signs 3 0xb041b431b031) = box28022_13_gram30_run0 :=
  box28022_13_gram30_run0_eq

def box28022_13_gram30 : Tree 12 := .close 3 0xb041b431b031
private theorem box28022_13_gram30_checked : box28022_13_gram30.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box28022_13_gram30_run (by decide +kernel)

def box28022_13_gram28 : Tree 12 := .split 20 0xa653a14063b963b465a4a05365b1b6915091b45195b154b1b091b451a640541091b5a05350b1b051 3 11 (-84331571393968) box28022_13_gram29 box28022_13_gram30
private theorem box28022_13_gram28_checked : box28022_13_gram28.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box28022_13_gram28_run box28022_13_gram28_left_eq box28022_13_gram28_right_eq box28022_13_gram29_checked box28022_13_gram30_checked

def box28022_13_gram26 : Tree 12 := .split 2 0xb493b083 1 11 (98290973080772) box28022_13_gram27 box28022_13_gram28
private theorem box28022_13_gram26_checked : box28022_13_gram26.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box28022_13_gram26_run box28022_13_gram26_left_eq box28022_13_gram26_right_eq box28022_13_gram27_checked box28022_13_gram28_checked

def box28022_13_gram14 : Tree 12 := .split 3 0x659195b1b091 3 11 (-95661427252296) box28022_13_gram15 box28022_13_gram26
private theorem box28022_13_gram14_checked : box28022_13_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box28022_13_gram14_run box28022_13_gram14_left_eq box28022_13_gram14_right_eq box28022_13_gram15_checked box28022_13_gram26_checked

private def box28022_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram13_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a19560b46184a964a654a953a653a153905395b165b154b1b691869165915391b09160915091a951b451b19563946184b49384935493904395b186919831943191b5b19595b1b051))).map Grid.toRows)
private def box28022_13_gram31_run0 : Option (Grid 12) := box28022_13_gram31_run0Rows.map Grid.ofRows
private theorem box28022_13_gram31_run0_eq : (box28022_13_gram13_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a19560b46184a964a654a953a653a153905395b165b154b1b691869165915391b09160915091a951b451b19563946184b49384935493904395b186919831943191b5b19595b1b051)) = box28022_13_gram31_run0 := by decide +kernel

private def box28022_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram31_run0.bind (run row28022Orientation.signs 11 0xa062a691a291a091a96192612160a19560b46184a964))).map Grid.toRows)
private def box28022_13_gram31_run32 : Option (Grid 12) := box28022_13_gram31_run32Rows.map Grid.ofRows
private theorem box28022_13_gram31_run32_eq : (box28022_13_gram31_run0.bind (run row28022Orientation.signs 11 0xa062a691a291a091a96192612160a19560b46184a964)) = box28022_13_gram31_run32 := by decide +kernel

private theorem box28022_13_gram31_run : box28022_13_gram13_right.bind (run row28022Orientation.signs 43 0xa062a691a291a091a96192612160a19560b46184a964a654a953a653a153905395b165b154b1b691869165915391b09160915091a951b451b19563946184b49384935493904395b186919831943191b5b19595b1b051) = box28022_13_gram31_run32 :=
  run_from_eq row28022Orientation.signs 32 11 0xa062a691a291a091a96192612160a19560b46184a964a654a953a653a153905395b165b154b1b691869165915391b09160915091a951b451b19563946184b49384935493904395b186919831943191b5b19595b1b051 box28022_13_gram31_run0_eq (box28022_13_gram31_run32_eq)

def box28022_13_gram31 : Tree 12 := .close 43 0xa062a691a291a091a96192612160a19560b46184a964a654a953a653a153905395b165b154b1b691869165915391b09160915091a951b451b19563946184b49384935493904395b186919831943191b5b19595b1b051
private theorem box28022_13_gram31_checked : box28022_13_gram31.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box28022_13_gram31_run (by decide +kernel)

def box28022_13_gram13 : Tree 12 := .split 0 0x0 1 11 (110765735329454) box28022_13_gram14 box28022_13_gram31
private theorem box28022_13_gram13_checked : box28022_13_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box28022_13_gram13_run box28022_13_gram13_left_eq box28022_13_gram13_right_eq box28022_13_gram14_checked box28022_13_gram31_checked

private def box28022_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_13_gram12_right.bind (run row28022Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box28022_13_gram32_run0 : Option (Grid 12) := box28022_13_gram32_run0Rows.map Grid.ofRows
private theorem box28022_13_gram32_run0_eq : (box28022_13_gram12_right.bind (run row28022Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3)) = box28022_13_gram32_run0 := by decide +kernel

private theorem box28022_13_gram32_run : box28022_13_gram12_right.bind (run row28022Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3) = box28022_13_gram32_run0 :=
  box28022_13_gram32_run0_eq

def box28022_13_gram32 : Tree 12 := .close 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3
private theorem box28022_13_gram32_checked : box28022_13_gram32.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box28022_13_gram32_run (by decide +kernel)

def box28022_13_gram12 : Tree 12 := .split 1 0xb195 3 11 (-73001715535640) box28022_13_gram13 box28022_13_gram32
private theorem box28022_13_gram12_checked : box28022_13_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box28022_13_gram12_run box28022_13_gram12_left_eq box28022_13_gram12_right_eq box28022_13_gram13_checked box28022_13_gram32_checked

def box28022_13_gram10 : Tree 12 := .split 0 0x0 1 11 (85816210832091) box28022_13_gram11 box28022_13_gram12
private theorem box28022_13_gram10_checked : box28022_13_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_13_gram10_run box28022_13_gram10_left_eq box28022_13_gram10_right_eq box28022_13_gram11_checked box28022_13_gram12_checked

def box28022_13_gram0 : Tree 12 := .split 6 0xa953a153a053a04386918640 3 11 (-118321138968951) box28022_13_gram1 box28022_13_gram10
private theorem box28022_13_gram0_checked : box28022_13_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_13_start = true :=
  Tree.checkToFrom_split_eq box28022_13_gram0_run box28022_13_gram0_left_eq box28022_13_gram0_right_eq box28022_13_gram1_checked box28022_13_gram10_checked

def box28022_13 : CoherenceTree 12 := .box box28022_13_gram0

theorem box28022_13_checked : box28022_13.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box28022_13_gram0)
    box28022_13_start_eq box28022_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
