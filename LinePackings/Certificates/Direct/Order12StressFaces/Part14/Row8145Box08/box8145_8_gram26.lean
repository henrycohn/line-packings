module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box08.Bounds

/-! # Gram checks for row 8145 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_8_gram26_run : box8145_8_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram0_right

private def box8145_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram0_right 0 0 4 5 (114671920349500) false).map Grid.toRows)
private def box8145_8_gram26_left : Option (Grid 12) := box8145_8_gram26_leftRows.map Grid.ofRows
private theorem box8145_8_gram26_left_eq : splitChild? row8145Orientation.signs box8145_8_gram0_right 0 0 4 5 (114671920349500) false = box8145_8_gram26_left := by decide +kernel

private def box8145_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram0_right 0 0 4 5 (114671920349500) true).map Grid.toRows)
private def box8145_8_gram26_right : Option (Grid 12) := box8145_8_gram26_rightRows.map Grid.ofRows
private theorem box8145_8_gram26_right_eq : splitChild? row8145Orientation.signs box8145_8_gram0_right 0 0 4 5 (114671920349500) true = box8145_8_gram26_right := by decide +kernel

private theorem box8145_8_gram27_run : box8145_8_gram26_left.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram26_left :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram26_left

private def box8145_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram26_left 0 0 5 6 (110333807079551) false).map Grid.toRows)
private def box8145_8_gram27_left : Option (Grid 12) := box8145_8_gram27_leftRows.map Grid.ofRows
private theorem box8145_8_gram27_left_eq : splitChild? row8145Orientation.signs box8145_8_gram26_left 0 0 5 6 (110333807079551) false = box8145_8_gram27_left := by decide +kernel

private def box8145_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram26_left 0 0 5 6 (110333807079551) true).map Grid.toRows)
private def box8145_8_gram27_right : Option (Grid 12) := box8145_8_gram27_rightRows.map Grid.ofRows
private theorem box8145_8_gram27_right_eq : splitChild? row8145Orientation.signs box8145_8_gram26_left 0 0 5 6 (110333807079551) true = box8145_8_gram27_right := by decide +kernel

private theorem box8145_8_gram28_run : box8145_8_gram27_left.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram27_left :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram27_left

private def box8145_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram27_left 0 0 1 5 (134123476592726) false).map Grid.toRows)
private def box8145_8_gram28_left : Option (Grid 12) := box8145_8_gram28_leftRows.map Grid.ofRows
private theorem box8145_8_gram28_left_eq : splitChild? row8145Orientation.signs box8145_8_gram27_left 0 0 1 5 (134123476592726) false = box8145_8_gram28_left := by decide +kernel

private def box8145_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram27_left 0 0 1 5 (134123476592726) true).map Grid.toRows)
private def box8145_8_gram28_right : Option (Grid 12) := box8145_8_gram28_rightRows.map Grid.ofRows
private theorem box8145_8_gram28_right_eq : splitChild? row8145Orientation.signs box8145_8_gram27_left 0 0 1 5 (134123476592726) true = box8145_8_gram28_right := by decide +kernel

private theorem box8145_8_gram29_run : box8145_8_gram28_left.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram28_left :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram28_left

private def box8145_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram28_left 0 0 4 5 (68451477373796) false).map Grid.toRows)
private def box8145_8_gram29_left : Option (Grid 12) := box8145_8_gram29_leftRows.map Grid.ofRows
private theorem box8145_8_gram29_left_eq : splitChild? row8145Orientation.signs box8145_8_gram28_left 0 0 4 5 (68451477373796) false = box8145_8_gram29_left := by decide +kernel

private def box8145_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram28_left 0 0 4 5 (68451477373796) true).map Grid.toRows)
private def box8145_8_gram29_right : Option (Grid 12) := box8145_8_gram29_rightRows.map Grid.ofRows
private theorem box8145_8_gram29_right_eq : splitChild? row8145Orientation.signs box8145_8_gram28_left 0 0 4 5 (68451477373796) true = box8145_8_gram29_right := by decide +kernel

private theorem box8145_8_gram30_run : box8145_8_gram29_left.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram29_left :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram29_left

private def box8145_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram29_left 0 0 5 6 (66282420738821) false).map Grid.toRows)
private def box8145_8_gram30_left : Option (Grid 12) := box8145_8_gram30_leftRows.map Grid.ofRows
private theorem box8145_8_gram30_left_eq : splitChild? row8145Orientation.signs box8145_8_gram29_left 0 0 5 6 (66282420738821) false = box8145_8_gram30_left := by decide +kernel

private def box8145_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram29_left 0 0 5 6 (66282420738821) true).map Grid.toRows)
private def box8145_8_gram30_right : Option (Grid 12) := box8145_8_gram30_rightRows.map Grid.ofRows
private theorem box8145_8_gram30_right_eq : splitChild? row8145Orientation.signs box8145_8_gram29_left 0 0 5 6 (66282420738821) true = box8145_8_gram30_right := by decide +kernel

private def box8145_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram30_left.bind (run row8145Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box8145_8_gram31_run0 : Option (Grid 12) := box8145_8_gram31_run0Rows.map Grid.ofRows
private theorem box8145_8_gram31_run0_eq : (box8145_8_gram30_left.bind (run row8145Orientation.signs 3 0xa26565a2a265)) = box8145_8_gram31_run0 := by decide +kernel

private theorem box8145_8_gram31_run : box8145_8_gram30_left.bind (run row8145Orientation.signs 3 0xa26565a2a265) = box8145_8_gram31_run0 :=
  box8145_8_gram31_run0_eq

def box8145_8_gram31 : Tree 12 := .close 3 0xa26565a2a265
private theorem box8145_8_gram31_checked : box8145_8_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram31_run (by decide +kernel)

private def box8145_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram30_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_8_gram32_run0 : Option (Grid 12) := box8145_8_gram32_run0Rows.map Grid.ofRows
private theorem box8145_8_gram32_run0_eq : (box8145_8_gram30_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_8_gram32_run0 := by decide +kernel

private theorem box8145_8_gram32_run : box8145_8_gram30_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_8_gram32_run0 :=
  box8145_8_gram32_run0_eq

private def box8145_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram32_run0 0 0 1 5 (97628811738635) false).map Grid.toRows)
private def box8145_8_gram32_left : Option (Grid 12) := box8145_8_gram32_leftRows.map Grid.ofRows
private theorem box8145_8_gram32_left_eq : splitChild? row8145Orientation.signs box8145_8_gram32_run0 0 0 1 5 (97628811738635) false = box8145_8_gram32_left := by decide +kernel

private def box8145_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram32_run0 0 0 1 5 (97628811738635) true).map Grid.toRows)
private def box8145_8_gram32_right : Option (Grid 12) := box8145_8_gram32_rightRows.map Grid.ofRows
private theorem box8145_8_gram32_right_eq : splitChild? row8145Orientation.signs box8145_8_gram32_run0 0 0 1 5 (97628811738635) true = box8145_8_gram32_right := by decide +kernel

private def box8145_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram32_left.bind (run row8145Orientation.signs 8 0x50424051504240515042405150424051))).map Grid.toRows)
private def box8145_8_gram33_run0 : Option (Grid 12) := box8145_8_gram33_run0Rows.map Grid.ofRows
private theorem box8145_8_gram33_run0_eq : (box8145_8_gram32_left.bind (run row8145Orientation.signs 8 0x50424051504240515042405150424051)) = box8145_8_gram33_run0 := by decide +kernel

private theorem box8145_8_gram33_run : box8145_8_gram32_left.bind (run row8145Orientation.signs 8 0x50424051504240515042405150424051) = box8145_8_gram33_run0 :=
  box8145_8_gram33_run0_eq

private def box8145_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram33_run0 0 0 4 5 (45341255885944) false).map Grid.toRows)
private def box8145_8_gram33_left : Option (Grid 12) := box8145_8_gram33_leftRows.map Grid.ofRows
private theorem box8145_8_gram33_left_eq : splitChild? row8145Orientation.signs box8145_8_gram33_run0 0 0 4 5 (45341255885944) false = box8145_8_gram33_left := by decide +kernel

private def box8145_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram33_run0 0 0 4 5 (45341255885944) true).map Grid.toRows)
private def box8145_8_gram33_right : Option (Grid 12) := box8145_8_gram33_rightRows.map Grid.ofRows
private theorem box8145_8_gram33_right_eq : splitChild? row8145Orientation.signs box8145_8_gram33_run0 0 0 4 5 (45341255885944) true = box8145_8_gram33_right := by decide +kernel

private def box8145_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram33_left.bind (run row8145Orientation.signs 32 0xa45261525042425140515341534021304310321050424351405153402130431032105042405121303210a3872154834250424251405153418241213063204310321082a62130321086b9869496542154605250425041))).map Grid.toRows)
private def box8145_8_gram34_run0 : Option (Grid 12) := box8145_8_gram34_run0Rows.map Grid.ofRows
private theorem box8145_8_gram34_run0_eq : (box8145_8_gram33_left.bind (run row8145Orientation.signs 32 0xa45261525042425140515341534021304310321050424351405153402130431032105042405121303210a3872154834250424251405153418241213063204310321082a62130321086b9869496542154605250425041)) = box8145_8_gram34_run0 := by decide +kernel

private def box8145_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram34_run0.bind (run row8145Orientation.signs 11 0xa4526152504242514051534153402130431032105042))).map Grid.toRows)
private def box8145_8_gram34_run32 : Option (Grid 12) := box8145_8_gram34_run32Rows.map Grid.ofRows
private theorem box8145_8_gram34_run32_eq : (box8145_8_gram34_run0.bind (run row8145Orientation.signs 11 0xa4526152504242514051534153402130431032105042)) = box8145_8_gram34_run32 := by decide +kernel

private theorem box8145_8_gram34_run : box8145_8_gram33_left.bind (run row8145Orientation.signs 43 0xa45261525042425140515341534021304310321050424351405153402130431032105042405121303210a3872154834250424251405153418241213063204310321082a62130321086b9869496542154605250425041) = box8145_8_gram34_run32 :=
  run_from_eq row8145Orientation.signs 32 11 0xa45261525042425140515341534021304310321050424351405153402130431032105042405121303210a3872154834250424251405153418241213063204310321082a62130321086b9869496542154605250425041 box8145_8_gram34_run0_eq (box8145_8_gram34_run32_eq)

private def box8145_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram34_run32 0 0 5 6 (88308113909186) false).map Grid.toRows)
private def box8145_8_gram34_left : Option (Grid 12) := box8145_8_gram34_leftRows.map Grid.ofRows
private theorem box8145_8_gram34_left_eq : splitChild? row8145Orientation.signs box8145_8_gram34_run32 0 0 5 6 (88308113909186) false = box8145_8_gram34_left := by decide +kernel

private def box8145_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram34_run32 0 0 5 6 (88308113909186) true).map Grid.toRows)
private def box8145_8_gram34_right : Option (Grid 12) := box8145_8_gram34_rightRows.map Grid.ofRows
private theorem box8145_8_gram34_right_eq : splitChild? row8145Orientation.signs box8145_8_gram34_run32 0 0 5 6 (88308113909186) true = box8145_8_gram34_right := by decide +kernel

private def box8145_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram34_left.bind (run row8145Orientation.signs 26 0x7431743043a870a471a3a362a0626352a152834243514251405163212130321074a842a6a465a265a16521655164635461546054))).map Grid.toRows)
private def box8145_8_gram35_run0 : Option (Grid 12) := box8145_8_gram35_run0Rows.map Grid.ofRows
private theorem box8145_8_gram35_run0_eq : (box8145_8_gram34_left.bind (run row8145Orientation.signs 26 0x7431743043a870a471a3a362a0626352a152834243514251405163212130321074a842a6a465a265a16521655164635461546054)) = box8145_8_gram35_run0 := by decide +kernel

private theorem box8145_8_gram35_run : box8145_8_gram34_left.bind (run row8145Orientation.signs 26 0x7431743043a870a471a3a362a0626352a152834243514251405163212130321074a842a6a465a265a16521655164635461546054) = box8145_8_gram35_run0 :=
  box8145_8_gram35_run0_eq

def box8145_8_gram35 : Tree 12 := .close 26 0x7431743043a870a471a3a362a0626352a152834243514251405163212130321074a842a6a465a265a16521655164635461546054
private theorem box8145_8_gram35_checked : box8145_8_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram35_run (by decide +kernel)

private def box8145_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram34_right.bind (run row8145Orientation.signs 2 0x51646152))).map Grid.toRows)
private def box8145_8_gram36_run0 : Option (Grid 12) := box8145_8_gram36_run0Rows.map Grid.ofRows
private theorem box8145_8_gram36_run0_eq : (box8145_8_gram34_right.bind (run row8145Orientation.signs 2 0x51646152)) = box8145_8_gram36_run0 := by decide +kernel

private theorem box8145_8_gram36_run : box8145_8_gram34_right.bind (run row8145Orientation.signs 2 0x51646152) = box8145_8_gram36_run0 :=
  box8145_8_gram36_run0_eq

def box8145_8_gram36 : Tree 12 := .close 2 0x51646152
private theorem box8145_8_gram36_checked : box8145_8_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram36_run (by decide +kernel)

def box8145_8_gram34 : Tree 12 := .split 43 0xa45261525042425140515341534021304310321050424351405153402130431032105042405121303210a3872154834250424251405153418241213063204310321082a62130321086b9869496542154605250425041 5 6 (88308113909186) box8145_8_gram35 box8145_8_gram36
private theorem box8145_8_gram34_checked : box8145_8_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram34_run box8145_8_gram34_left_eq box8145_8_gram34_right_eq box8145_8_gram35_checked box8145_8_gram36_checked

private def box8145_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram33_right.bind (run row8145Orientation.signs 32 0x7432437174517251754174317130213070437041324072307130431032107465405175417031713070a99054a062a052504290516051405174b8b46575649154215450424051))).map Grid.toRows)
private def box8145_8_gram37_run0 : Option (Grid 12) := box8145_8_gram37_run0Rows.map Grid.ofRows
private theorem box8145_8_gram37_run0_eq : (box8145_8_gram33_right.bind (run row8145Orientation.signs 32 0x7432437174517251754174317130213070437041324072307130431032107465405175417031713070a99054a062a052504290516051405174b8b46575649154215450424051)) = box8145_8_gram37_run0 := by decide +kernel

private def box8145_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram37_run0.bind (run row8145Orientation.signs 3 0x743243717451))).map Grid.toRows)
private def box8145_8_gram37_run32 : Option (Grid 12) := box8145_8_gram37_run32Rows.map Grid.ofRows
private theorem box8145_8_gram37_run32_eq : (box8145_8_gram37_run0.bind (run row8145Orientation.signs 3 0x743243717451)) = box8145_8_gram37_run32 := by decide +kernel

private theorem box8145_8_gram37_run : box8145_8_gram33_right.bind (run row8145Orientation.signs 35 0x7432437174517251754174317130213070437041324072307130431032107465405175417031713070a99054a062a052504290516051405174b8b46575649154215450424051) = box8145_8_gram37_run32 :=
  run_from_eq row8145Orientation.signs 32 3 0x7432437174517251754174317130213070437041324072307130431032107465405175417031713070a99054a062a052504290516051405174b8b46575649154215450424051 box8145_8_gram37_run0_eq (box8145_8_gram37_run32_eq)

def box8145_8_gram37 : Tree 12 := .close 35 0x7432437174517251754174317130213070437041324072307130431032107465405175417031713070a99054a062a052504290516051405174b8b46575649154215450424051
private theorem box8145_8_gram37_checked : box8145_8_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram37_run (by decide +kernel)

def box8145_8_gram33 : Tree 12 := .split 8 0x50424051504240515042405150424051 4 5 (45341255885944) box8145_8_gram34 box8145_8_gram37
private theorem box8145_8_gram33_checked : box8145_8_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram33_run box8145_8_gram33_left_eq box8145_8_gram33_right_eq box8145_8_gram34_checked box8145_8_gram37_checked

private def box8145_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram32_right.bind (run row8145Orientation.signs 9 0x504240515042405150424051504240515041))).map Grid.toRows)
private def box8145_8_gram38_run0 : Option (Grid 12) := box8145_8_gram38_run0Rows.map Grid.ofRows
private theorem box8145_8_gram38_run0_eq : (box8145_8_gram32_right.bind (run row8145Orientation.signs 9 0x504240515042405150424051504240515041)) = box8145_8_gram38_run0 := by decide +kernel

private theorem box8145_8_gram38_run : box8145_8_gram32_right.bind (run row8145Orientation.signs 9 0x504240515042405150424051504240515041) = box8145_8_gram38_run0 :=
  box8145_8_gram38_run0_eq

private def box8145_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram38_run0 0 0 4 5 (45341255885944) false).map Grid.toRows)
private def box8145_8_gram38_left : Option (Grid 12) := box8145_8_gram38_leftRows.map Grid.ofRows
private theorem box8145_8_gram38_left_eq : splitChild? row8145Orientation.signs box8145_8_gram38_run0 0 0 4 5 (45341255885944) false = box8145_8_gram38_left := by decide +kernel

private def box8145_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram38_run0 0 0 4 5 (45341255885944) true).map Grid.toRows)
private def box8145_8_gram38_right : Option (Grid 12) := box8145_8_gram38_rightRows.map Grid.ofRows
private theorem box8145_8_gram38_right_eq : splitChild? row8145Orientation.signs box8145_8_gram38_run0 0 0 4 5 (45341255885944) true = box8145_8_gram38_right := by decide +kernel

private def box8145_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram38_left.bind (run row8145Orientation.signs 5 0x50646054605240515041))).map Grid.toRows)
private def box8145_8_gram39_run0 : Option (Grid 12) := box8145_8_gram39_run0Rows.map Grid.ofRows
private theorem box8145_8_gram39_run0_eq : (box8145_8_gram38_left.bind (run row8145Orientation.signs 5 0x50646054605240515041)) = box8145_8_gram39_run0 := by decide +kernel

private theorem box8145_8_gram39_run : box8145_8_gram38_left.bind (run row8145Orientation.signs 5 0x50646054605240515041) = box8145_8_gram39_run0 :=
  box8145_8_gram39_run0_eq

def box8145_8_gram39 : Tree 12 := .close 5 0x50646054605240515041
private theorem box8145_8_gram39_checked : box8145_8_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram39_run (by decide +kernel)

private def box8145_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram38_right.bind (run row8145Orientation.signs 14 0x704174307130431070a99054a0525042905140515041915450424051))).map Grid.toRows)
private def box8145_8_gram40_run0 : Option (Grid 12) := box8145_8_gram40_run0Rows.map Grid.ofRows
private theorem box8145_8_gram40_run0_eq : (box8145_8_gram38_right.bind (run row8145Orientation.signs 14 0x704174307130431070a99054a0525042905140515041915450424051)) = box8145_8_gram40_run0 := by decide +kernel

private theorem box8145_8_gram40_run : box8145_8_gram38_right.bind (run row8145Orientation.signs 14 0x704174307130431070a99054a0525042905140515041915450424051) = box8145_8_gram40_run0 :=
  box8145_8_gram40_run0_eq

def box8145_8_gram40 : Tree 12 := .close 14 0x704174307130431070a99054a0525042905140515041915450424051
private theorem box8145_8_gram40_checked : box8145_8_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram40_run (by decide +kernel)

def box8145_8_gram38 : Tree 12 := .split 9 0x504240515042405150424051504240515041 4 5 (45341255885944) box8145_8_gram39 box8145_8_gram40
private theorem box8145_8_gram38_checked : box8145_8_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram38_run box8145_8_gram38_left_eq box8145_8_gram38_right_eq box8145_8_gram39_checked box8145_8_gram40_checked

def box8145_8_gram32 : Tree 12 := .split 1 0xa265 1 5 (97628811738635) box8145_8_gram33 box8145_8_gram38
private theorem box8145_8_gram32_checked : box8145_8_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram32_run box8145_8_gram32_left_eq box8145_8_gram32_right_eq box8145_8_gram33_checked box8145_8_gram38_checked

def box8145_8_gram30 : Tree 12 := .split 0 0x0 5 6 (66282420738821) box8145_8_gram31 box8145_8_gram32
private theorem box8145_8_gram30_checked : box8145_8_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram30_run box8145_8_gram30_left_eq box8145_8_gram30_right_eq box8145_8_gram31_checked box8145_8_gram32_checked

private def box8145_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram29_right.bind (run row8145Orientation.signs 4 0x92548254a4525042))).map Grid.toRows)
private def box8145_8_gram41_run0 : Option (Grid 12) := box8145_8_gram41_run0Rows.map Grid.ofRows
private theorem box8145_8_gram41_run0_eq : (box8145_8_gram29_right.bind (run row8145Orientation.signs 4 0x92548254a4525042)) = box8145_8_gram41_run0 := by decide +kernel

private theorem box8145_8_gram41_run : box8145_8_gram29_right.bind (run row8145Orientation.signs 4 0x92548254a4525042) = box8145_8_gram41_run0 :=
  box8145_8_gram41_run0_eq

private def box8145_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram41_run0 0 0 5 6 (66282420738821) false).map Grid.toRows)
private def box8145_8_gram41_left : Option (Grid 12) := box8145_8_gram41_leftRows.map Grid.ofRows
private theorem box8145_8_gram41_left_eq : splitChild? row8145Orientation.signs box8145_8_gram41_run0 0 0 5 6 (66282420738821) false = box8145_8_gram41_left := by decide +kernel

private def box8145_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram41_run0 0 0 5 6 (66282420738821) true).map Grid.toRows)
private def box8145_8_gram41_right : Option (Grid 12) := box8145_8_gram41_rightRows.map Grid.ofRows
private theorem box8145_8_gram41_right_eq : splitChild? row8145Orientation.signs box8145_8_gram41_run0 0 0 5 6 (66282420738821) true = box8145_8_gram41_right := by decide +kernel

private def box8145_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram41_left.bind (run row8145Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box8145_8_gram42_run0 : Option (Grid 12) := box8145_8_gram42_run0Rows.map Grid.ofRows
private theorem box8145_8_gram42_run0_eq : (box8145_8_gram41_left.bind (run row8145Orientation.signs 3 0xa26565a2a265)) = box8145_8_gram42_run0 := by decide +kernel

private theorem box8145_8_gram42_run : box8145_8_gram41_left.bind (run row8145Orientation.signs 3 0xa26565a2a265) = box8145_8_gram42_run0 :=
  box8145_8_gram42_run0_eq

def box8145_8_gram42 : Tree 12 := .close 3 0xa26565a2a265
private theorem box8145_8_gram42_checked : box8145_8_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram42_run (by decide +kernel)

private def box8145_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram41_right.bind (run row8145Orientation.signs 7 0xa4b874b882a6b465a26575648654))).map Grid.toRows)
private def box8145_8_gram43_run0 : Option (Grid 12) := box8145_8_gram43_run0Rows.map Grid.ofRows
private theorem box8145_8_gram43_run0_eq : (box8145_8_gram41_right.bind (run row8145Orientation.signs 7 0xa4b874b882a6b465a26575648654)) = box8145_8_gram43_run0 := by decide +kernel

private theorem box8145_8_gram43_run : box8145_8_gram41_right.bind (run row8145Orientation.signs 7 0xa4b874b882a6b465a26575648654) = box8145_8_gram43_run0 :=
  box8145_8_gram43_run0_eq

private def box8145_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram43_run0 0 0 1 5 (97628811738635) false).map Grid.toRows)
private def box8145_8_gram43_left : Option (Grid 12) := box8145_8_gram43_leftRows.map Grid.ofRows
private theorem box8145_8_gram43_left_eq : splitChild? row8145Orientation.signs box8145_8_gram43_run0 0 0 1 5 (97628811738635) false = box8145_8_gram43_left := by decide +kernel

private def box8145_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram43_run0 0 0 1 5 (97628811738635) true).map Grid.toRows)
private def box8145_8_gram43_right : Option (Grid 12) := box8145_8_gram43_rightRows.map Grid.ofRows
private theorem box8145_8_gram43_right_eq : splitChild? row8145Orientation.signs box8145_8_gram43_run0 0 0 1 5 (97628811738635) true = box8145_8_gram43_right := by decide +kernel

private def box8145_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram43_left.bind (run row8145Orientation.signs 32 0x218481922130321082a9218492512130321082a92184914292512130321082a92184914292512130321082a92184925182412130321082a9914292512130321021849142824121303210a387a1842184819283429142934182414321213043103210218481929142829192512130321021848192402121303210218481929142829121303210216591545310))).map Grid.toRows)
private def box8145_8_gram44_run0 : Option (Grid 12) := box8145_8_gram44_run0Rows.map Grid.ofRows
private theorem box8145_8_gram44_run0_eq : (box8145_8_gram43_left.bind (run row8145Orientation.signs 32 0x218481922130321082a9218492512130321082a92184914292512130321082a92184914292512130321082a92184925182412130321082a9914292512130321021849142824121303210a387a1842184819283429142934182414321213043103210218481929142829192512130321021848192402121303210218481929142829121303210216591545310)) = box8145_8_gram44_run0 := by decide +kernel

private def box8145_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram44_run0.bind (run row8145Orientation.signs 32 0x218481922130321082a9218492512130321082a92184914292512130321082a92184914292512130321082a92184925182412130321082a9914292512130321021849142824121303210a387))).map Grid.toRows)
private def box8145_8_gram44_run32 : Option (Grid 12) := box8145_8_gram44_run32Rows.map Grid.ofRows
private theorem box8145_8_gram44_run32_eq : (box8145_8_gram44_run0.bind (run row8145Orientation.signs 32 0x218481922130321082a9218492512130321082a92184914292512130321082a92184914292512130321082a92184925182412130321082a9914292512130321021849142824121303210a387)) = box8145_8_gram44_run32 := by decide +kernel

private def box8145_8_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram44_run32.bind (run row8145Orientation.signs 6 0x218481922130321082a92184))).map Grid.toRows)
private def box8145_8_gram44_run64 : Option (Grid 12) := box8145_8_gram44_run64Rows.map Grid.ofRows
private theorem box8145_8_gram44_run64_eq : (box8145_8_gram44_run32.bind (run row8145Orientation.signs 6 0x218481922130321082a92184)) = box8145_8_gram44_run64 := by decide +kernel

private theorem box8145_8_gram44_run : box8145_8_gram43_left.bind (run row8145Orientation.signs 70 0x218481922130321082a9218492512130321082a92184914292512130321082a92184914292512130321082a92184925182412130321082a9914292512130321021849142824121303210a387a1842184819283429142934182414321213043103210218481929142829192512130321021848192402121303210218481929142829121303210216591545310) = box8145_8_gram44_run64 :=
  run_from_eq row8145Orientation.signs 32 38 0x218481922130321082a9218492512130321082a92184914292512130321082a92184914292512130321082a92184925182412130321082a9914292512130321021849142824121303210a387a1842184819283429142934182414321213043103210218481929142829192512130321021848192402121303210218481929142829121303210216591545310 box8145_8_gram44_run0_eq (run_from_eq row8145Orientation.signs 32 6 0x218481922130321082a9218492512130321082a92184914292512130321082a92184914292512130321082a92184925182412130321082a9914292512130321021849142824121303210a387 box8145_8_gram44_run32_eq (box8145_8_gram44_run64_eq))

private def box8145_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram44_run64 0 0 4 5 (91561698861648) false).map Grid.toRows)
private def box8145_8_gram44_left : Option (Grid 12) := box8145_8_gram44_leftRows.map Grid.ofRows
private theorem box8145_8_gram44_left_eq : splitChild? row8145Orientation.signs box8145_8_gram44_run64 0 0 4 5 (91561698861648) false = box8145_8_gram44_left := by decide +kernel

private def box8145_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram44_run64 0 0 4 5 (91561698861648) true).map Grid.toRows)
private def box8145_8_gram44_right : Option (Grid 12) := box8145_8_gram44_rightRows.map Grid.ofRows
private theorem box8145_8_gram44_right_eq : splitChild? row8145Orientation.signs box8145_8_gram44_run64 0 0 4 5 (91561698861648) true = box8145_8_gram44_right := by decide +kernel

private def box8145_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram44_left.bind (run row8145Orientation.signs 32 0x9271725175417241743171302130321071a970a972a5a1842184905470434382a052a032829190514051502121303210a4b874b8759882a6b46521848654a39281928291a351854170312130321086b971a9b598938782a681a69654865492549154a1526152834285415321432121303210))).map Grid.toRows)
private def box8145_8_gram45_run0 : Option (Grid 12) := box8145_8_gram45_run0Rows.map Grid.ofRows
private theorem box8145_8_gram45_run0_eq : (box8145_8_gram44_left.bind (run row8145Orientation.signs 32 0x9271725175417241743171302130321071a970a972a5a1842184905470434382a052a032829190514051502121303210a4b874b8759882a6b46521848654a39281928291a351854170312130321086b971a9b598938782a681a69654865492549154a1526152834285415321432121303210)) = box8145_8_gram45_run0 := by decide +kernel

private def box8145_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram45_run0.bind (run row8145Orientation.signs 25 0x9271725175417241743171302130321071a970a972a5a1842184905470434382a052a032829190514051502121303210a4b8))).map Grid.toRows)
private def box8145_8_gram45_run32 : Option (Grid 12) := box8145_8_gram45_run32Rows.map Grid.ofRows
private theorem box8145_8_gram45_run32_eq : (box8145_8_gram45_run0.bind (run row8145Orientation.signs 25 0x9271725175417241743171302130321071a970a972a5a1842184905470434382a052a032829190514051502121303210a4b8)) = box8145_8_gram45_run32 := by decide +kernel

private theorem box8145_8_gram45_run : box8145_8_gram44_left.bind (run row8145Orientation.signs 57 0x9271725175417241743171302130321071a970a972a5a1842184905470434382a052a032829190514051502121303210a4b874b8759882a6b46521848654a39281928291a351854170312130321086b971a9b598938782a681a69654865492549154a1526152834285415321432121303210) = box8145_8_gram45_run32 :=
  run_from_eq row8145Orientation.signs 32 25 0x9271725175417241743171302130321071a970a972a5a1842184905470434382a052a032829190514051502121303210a4b874b8759882a6b46521848654a39281928291a351854170312130321086b971a9b598938782a681a69654865492549154a1526152834285415321432121303210 box8145_8_gram45_run0_eq (box8145_8_gram45_run32_eq)

def box8145_8_gram45 : Tree 12 := .close 57 0x9271725175417241743171302130321071a970a972a5a1842184905470434382a052a032829190514051502121303210a4b874b8759882a6b46521848654a39281928291a351854170312130321086b971a9b598938782a681a69654865492549154a1526152834285415321432121303210
private theorem box8145_8_gram45_checked : box8145_8_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram45_run (by decide +kernel)

private def box8145_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram44_right.bind (run row8145Orientation.signs 16 0x21737261321071a997b87298a19881a621a6a184b864865491546154a452a152))).map Grid.toRows)
private def box8145_8_gram46_run0 : Option (Grid 12) := box8145_8_gram46_run0Rows.map Grid.ofRows
private theorem box8145_8_gram46_run0_eq : (box8145_8_gram44_right.bind (run row8145Orientation.signs 16 0x21737261321071a997b87298a19881a621a6a184b864865491546154a452a152)) = box8145_8_gram46_run0 := by decide +kernel

private theorem box8145_8_gram46_run : box8145_8_gram44_right.bind (run row8145Orientation.signs 16 0x21737261321071a997b87298a19881a621a6a184b864865491546154a452a152) = box8145_8_gram46_run0 :=
  box8145_8_gram46_run0_eq

def box8145_8_gram46 : Tree 12 := .close 16 0x21737261321071a997b87298a19881a621a6a184b864865491546154a452a152
private theorem box8145_8_gram46_checked : box8145_8_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram46_run (by decide +kernel)

def box8145_8_gram44 : Tree 12 := .split 70 0x218481922130321082a9218492512130321082a92184914292512130321082a92184914292512130321082a92184925182412130321082a9914292512130321021849142824121303210a387a1842184819283429142934182414321213043103210218481929142829192512130321021848192402121303210218481929142829121303210216591545310 4 5 (91561698861648) box8145_8_gram45 box8145_8_gram46
private theorem box8145_8_gram44_checked : box8145_8_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram44_run box8145_8_gram44_left_eq box8145_8_gram44_right_eq box8145_8_gram45_checked box8145_8_gram46_checked

private def box8145_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram43_right.bind (run row8145Orientation.signs 4 0x8192214091544051))).map Grid.toRows)
private def box8145_8_gram47_run0 : Option (Grid 12) := box8145_8_gram47_run0Rows.map Grid.ofRows
private theorem box8145_8_gram47_run0_eq : (box8145_8_gram43_right.bind (run row8145Orientation.signs 4 0x8192214091544051)) = box8145_8_gram47_run0 := by decide +kernel

private theorem box8145_8_gram47_run : box8145_8_gram43_right.bind (run row8145Orientation.signs 4 0x8192214091544051) = box8145_8_gram47_run0 :=
  box8145_8_gram47_run0_eq

private def box8145_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram47_run0 0 0 4 5 (91561698861648) false).map Grid.toRows)
private def box8145_8_gram47_left : Option (Grid 12) := box8145_8_gram47_leftRows.map Grid.ofRows
private theorem box8145_8_gram47_left_eq : splitChild? row8145Orientation.signs box8145_8_gram47_run0 0 0 4 5 (91561698861648) false = box8145_8_gram47_left := by decide +kernel

private def box8145_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram47_run0 0 0 4 5 (91561698861648) true).map Grid.toRows)
private def box8145_8_gram47_right : Option (Grid 12) := box8145_8_gram47_rightRows.map Grid.ofRows
private theorem box8145_8_gram47_right_eq : splitChild? row8145Orientation.signs box8145_8_gram47_run0 0 0 4 5 (91561698861648) true = box8145_8_gram47_right := by decide +kernel

private def box8145_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram47_left.bind (run row8145Orientation.signs 32 0x7430431070a97465a065608490548073407380924382a05283425042405175418241803170316521432171302130321070a982a661842184865490546152a0528342504290514051854182412130321082a62184819250428291405121304310321086b982a9216596548654925491542154504240515041))).map Grid.toRows)
private def box8145_8_gram48_run0 : Option (Grid 12) := box8145_8_gram48_run0Rows.map Grid.ofRows
private theorem box8145_8_gram48_run0_eq : (box8145_8_gram47_left.bind (run row8145Orientation.signs 32 0x7430431070a97465a065608490548073407380924382a05283425042405175418241803170316521432171302130321070a982a661842184865490546152a0528342504290514051854182412130321082a62184819250428291405121304310321086b982a9216596548654925491542154504240515041)) = box8145_8_gram48_run0 := by decide +kernel

private def box8145_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram48_run0.bind (run row8145Orientation.signs 28 0x7430431070a97465a065608490548073407380924382a05283425042405175418241803170316521432171302130321070a982a661842184))).map Grid.toRows)
private def box8145_8_gram48_run32 : Option (Grid 12) := box8145_8_gram48_run32Rows.map Grid.ofRows
private theorem box8145_8_gram48_run32_eq : (box8145_8_gram48_run0.bind (run row8145Orientation.signs 28 0x7430431070a97465a065608490548073407380924382a05283425042405175418241803170316521432171302130321070a982a661842184)) = box8145_8_gram48_run32 := by decide +kernel

private theorem box8145_8_gram48_run : box8145_8_gram47_left.bind (run row8145Orientation.signs 60 0x7430431070a97465a065608490548073407380924382a05283425042405175418241803170316521432171302130321070a982a661842184865490546152a0528342504290514051854182412130321082a62184819250428291405121304310321086b982a9216596548654925491542154504240515041) = box8145_8_gram48_run32 :=
  run_from_eq row8145Orientation.signs 32 28 0x7430431070a97465a065608490548073407380924382a05283425042405175418241803170316521432171302130321070a982a661842184865490546152a0528342504290514051854182412130321082a62184819250428291405121304310321086b982a9216596548654925491542154504240515041 box8145_8_gram48_run0_eq (box8145_8_gram48_run32_eq)

def box8145_8_gram48 : Tree 12 := .close 60 0x7430431070a97465a065608490548073407380924382a05283425042405175418241803170316521432171302130321070a982a661842184865490546152a0528342504290514051854182412130321082a62184819250428291405121304310321086b982a9216596548654925491542154504240515041
private theorem box8145_8_gram48_checked : box8145_8_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram48_run (by decide +kernel)

private def box8145_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram47_right.bind (run row8145Orientation.signs 32 0x653263212130321063b753b721a6b385b594a18461848192a15261528542532121305310321086b9a4b8b4a882a6b46521652184b86475649654865482549154a452))).map Grid.toRows)
private def box8145_8_gram49_run0 : Option (Grid 12) := box8145_8_gram49_run0Rows.map Grid.ofRows
private theorem box8145_8_gram49_run0_eq : (box8145_8_gram47_right.bind (run row8145Orientation.signs 32 0x653263212130321063b753b721a6b385b594a18461848192a15261528542532121305310321086b9a4b8b4a882a6b46521652184b86475649654865482549154a452)) = box8145_8_gram49_run0 := by decide +kernel

private def box8145_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram49_run0.bind (run row8145Orientation.signs 1 0x6532))).map Grid.toRows)
private def box8145_8_gram49_run32 : Option (Grid 12) := box8145_8_gram49_run32Rows.map Grid.ofRows
private theorem box8145_8_gram49_run32_eq : (box8145_8_gram49_run0.bind (run row8145Orientation.signs 1 0x6532)) = box8145_8_gram49_run32 := by decide +kernel

private theorem box8145_8_gram49_run : box8145_8_gram47_right.bind (run row8145Orientation.signs 33 0x653263212130321063b753b721a6b385b594a18461848192a15261528542532121305310321086b9a4b8b4a882a6b46521652184b86475649654865482549154a452) = box8145_8_gram49_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x653263212130321063b753b721a6b385b594a18461848192a15261528542532121305310321086b9a4b8b4a882a6b46521652184b86475649654865482549154a452 box8145_8_gram49_run0_eq (box8145_8_gram49_run32_eq)

def box8145_8_gram49 : Tree 12 := .close 33 0x653263212130321063b753b721a6b385b594a18461848192a15261528542532121305310321086b9a4b8b4a882a6b46521652184b86475649654865482549154a452
private theorem box8145_8_gram49_checked : box8145_8_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram49_run (by decide +kernel)

def box8145_8_gram47 : Tree 12 := .split 4 0x8192214091544051 4 5 (91561698861648) box8145_8_gram48 box8145_8_gram49
private theorem box8145_8_gram47_checked : box8145_8_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram47_run box8145_8_gram47_left_eq box8145_8_gram47_right_eq box8145_8_gram48_checked box8145_8_gram49_checked

def box8145_8_gram43 : Tree 12 := .split 7 0xa4b874b882a6b465a26575648654 1 5 (97628811738635) box8145_8_gram44 box8145_8_gram47
private theorem box8145_8_gram43_checked : box8145_8_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram43_run box8145_8_gram43_left_eq box8145_8_gram43_right_eq box8145_8_gram44_checked box8145_8_gram47_checked

def box8145_8_gram41 : Tree 12 := .split 4 0x92548254a4525042 5 6 (66282420738821) box8145_8_gram42 box8145_8_gram43
private theorem box8145_8_gram41_checked : box8145_8_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram41_run box8145_8_gram41_left_eq box8145_8_gram41_right_eq box8145_8_gram42_checked box8145_8_gram43_checked

def box8145_8_gram29 : Tree 12 := .split 0 0x0 4 5 (68451477373796) box8145_8_gram30 box8145_8_gram41
private theorem box8145_8_gram29_checked : box8145_8_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram29_run box8145_8_gram29_left_eq box8145_8_gram29_right_eq box8145_8_gram30_checked box8145_8_gram41_checked

private theorem box8145_8_gram50_run : box8145_8_gram28_right.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram28_right :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram28_right

private def box8145_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram28_right 0 0 4 5 (68451477373796) false).map Grid.toRows)
private def box8145_8_gram50_left : Option (Grid 12) := box8145_8_gram50_leftRows.map Grid.ofRows
private theorem box8145_8_gram50_left_eq : splitChild? row8145Orientation.signs box8145_8_gram28_right 0 0 4 5 (68451477373796) false = box8145_8_gram50_left := by decide +kernel

private def box8145_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram28_right 0 0 4 5 (68451477373796) true).map Grid.toRows)
private def box8145_8_gram50_right : Option (Grid 12) := box8145_8_gram50_rightRows.map Grid.ofRows
private theorem box8145_8_gram50_right_eq : splitChild? row8145Orientation.signs box8145_8_gram28_right 0 0 4 5 (68451477373796) true = box8145_8_gram50_right := by decide +kernel

private def box8145_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram50_left.bind (run row8145Orientation.signs 2 0x40525041))).map Grid.toRows)
private def box8145_8_gram51_run0 : Option (Grid 12) := box8145_8_gram51_run0Rows.map Grid.ofRows
private theorem box8145_8_gram51_run0_eq : (box8145_8_gram50_left.bind (run row8145Orientation.signs 2 0x40525041)) = box8145_8_gram51_run0 := by decide +kernel

private theorem box8145_8_gram51_run : box8145_8_gram50_left.bind (run row8145Orientation.signs 2 0x40525041) = box8145_8_gram51_run0 :=
  box8145_8_gram51_run0_eq

private def box8145_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram51_run0 0 0 5 6 (66282420738821) false).map Grid.toRows)
private def box8145_8_gram51_left : Option (Grid 12) := box8145_8_gram51_leftRows.map Grid.ofRows
private theorem box8145_8_gram51_left_eq : splitChild? row8145Orientation.signs box8145_8_gram51_run0 0 0 5 6 (66282420738821) false = box8145_8_gram51_left := by decide +kernel

private def box8145_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram51_run0 0 0 5 6 (66282420738821) true).map Grid.toRows)
private def box8145_8_gram51_right : Option (Grid 12) := box8145_8_gram51_rightRows.map Grid.ofRows
private theorem box8145_8_gram51_right_eq : splitChild? row8145Orientation.signs box8145_8_gram51_run0 0 0 5 6 (66282420738821) true = box8145_8_gram51_right := by decide +kernel

private def box8145_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram51_left.bind (run row8145Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box8145_8_gram52_run0 : Option (Grid 12) := box8145_8_gram52_run0Rows.map Grid.ofRows
private theorem box8145_8_gram52_run0_eq : (box8145_8_gram51_left.bind (run row8145Orientation.signs 3 0xa26565a2a265)) = box8145_8_gram52_run0 := by decide +kernel

private theorem box8145_8_gram52_run : box8145_8_gram51_left.bind (run row8145Orientation.signs 3 0xa26565a2a265) = box8145_8_gram52_run0 :=
  box8145_8_gram52_run0_eq

def box8145_8_gram52 : Tree 12 := .close 3 0xa26565a2a265
private theorem box8145_8_gram52_checked : box8145_8_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram52_run (by decide +kernel)

private theorem box8145_8_gram53_run : box8145_8_gram51_right.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram51_right :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram51_right

private def box8145_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram51_right 0 0 1 5 (170618141446817) false).map Grid.toRows)
private def box8145_8_gram53_left : Option (Grid 12) := box8145_8_gram53_leftRows.map Grid.ofRows
private theorem box8145_8_gram53_left_eq : splitChild? row8145Orientation.signs box8145_8_gram51_right 0 0 1 5 (170618141446817) false = box8145_8_gram53_left := by decide +kernel

private def box8145_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram51_right 0 0 1 5 (170618141446817) true).map Grid.toRows)
private def box8145_8_gram53_right : Option (Grid 12) := box8145_8_gram53_rightRows.map Grid.ofRows
private theorem box8145_8_gram53_right_eq : splitChild? row8145Orientation.signs box8145_8_gram51_right 0 0 1 5 (170618141446817) true = box8145_8_gram53_right := by decide +kernel

private def box8145_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram53_left.bind (run row8145Orientation.signs 4 0x4210215440525041))).map Grid.toRows)
private def box8145_8_gram54_run0 : Option (Grid 12) := box8145_8_gram54_run0Rows.map Grid.ofRows
private theorem box8145_8_gram54_run0_eq : (box8145_8_gram53_left.bind (run row8145Orientation.signs 4 0x4210215440525041)) = box8145_8_gram54_run0 := by decide +kernel

private theorem box8145_8_gram54_run : box8145_8_gram53_left.bind (run row8145Orientation.signs 4 0x4210215440525041) = box8145_8_gram54_run0 :=
  box8145_8_gram54_run0_eq

def box8145_8_gram54 : Tree 12 := .close 4 0x4210215440525041
private theorem box8145_8_gram54_checked : box8145_8_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram54_run (by decide +kernel)

private def box8145_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram53_right.bind (run row8145Orientation.signs 8 0x50646054605240525042405150415410))).map Grid.toRows)
private def box8145_8_gram55_run0 : Option (Grid 12) := box8145_8_gram55_run0Rows.map Grid.ofRows
private theorem box8145_8_gram55_run0_eq : (box8145_8_gram53_right.bind (run row8145Orientation.signs 8 0x50646054605240525042405150415410)) = box8145_8_gram55_run0 := by decide +kernel

private theorem box8145_8_gram55_run : box8145_8_gram53_right.bind (run row8145Orientation.signs 8 0x50646054605240525042405150415410) = box8145_8_gram55_run0 :=
  box8145_8_gram55_run0_eq

def box8145_8_gram55 : Tree 12 := .close 8 0x50646054605240525042405150415410
private theorem box8145_8_gram55_checked : box8145_8_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram55_run (by decide +kernel)

def box8145_8_gram53 : Tree 12 := .split 0 0x0 1 5 (170618141446817) box8145_8_gram54 box8145_8_gram55
private theorem box8145_8_gram53_checked : box8145_8_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram53_run box8145_8_gram53_left_eq box8145_8_gram53_right_eq box8145_8_gram54_checked box8145_8_gram55_checked

def box8145_8_gram51 : Tree 12 := .split 2 0x40525041 5 6 (66282420738821) box8145_8_gram52 box8145_8_gram53
private theorem box8145_8_gram51_checked : box8145_8_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram51_run box8145_8_gram51_left_eq box8145_8_gram51_right_eq box8145_8_gram52_checked box8145_8_gram53_checked

private theorem box8145_8_gram56_run : box8145_8_gram50_right.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram50_right :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram50_right

private def box8145_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram50_right 0 0 5 6 (66282420738821) false).map Grid.toRows)
private def box8145_8_gram56_left : Option (Grid 12) := box8145_8_gram56_leftRows.map Grid.ofRows
private theorem box8145_8_gram56_left_eq : splitChild? row8145Orientation.signs box8145_8_gram50_right 0 0 5 6 (66282420738821) false = box8145_8_gram56_left := by decide +kernel

private def box8145_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram50_right 0 0 5 6 (66282420738821) true).map Grid.toRows)
private def box8145_8_gram56_right : Option (Grid 12) := box8145_8_gram56_rightRows.map Grid.ofRows
private theorem box8145_8_gram56_right_eq : splitChild? row8145Orientation.signs box8145_8_gram50_right 0 0 5 6 (66282420738821) true = box8145_8_gram56_right := by decide +kernel

private def box8145_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram56_left.bind (run row8145Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box8145_8_gram57_run0 : Option (Grid 12) := box8145_8_gram57_run0Rows.map Grid.ofRows
private theorem box8145_8_gram57_run0_eq : (box8145_8_gram56_left.bind (run row8145Orientation.signs 3 0xa26565a2a265)) = box8145_8_gram57_run0 := by decide +kernel

private theorem box8145_8_gram57_run : box8145_8_gram56_left.bind (run row8145Orientation.signs 3 0xa26565a2a265) = box8145_8_gram57_run0 :=
  box8145_8_gram57_run0_eq

def box8145_8_gram57 : Tree 12 := .close 3 0xa26565a2a265
private theorem box8145_8_gram57_checked : box8145_8_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram57_run (by decide +kernel)

private def box8145_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram56_right.bind (run row8145Orientation.signs 6 0x74b876a882a6b465a2658654))).map Grid.toRows)
private def box8145_8_gram58_run0 : Option (Grid 12) := box8145_8_gram58_run0Rows.map Grid.ofRows
private theorem box8145_8_gram58_run0_eq : (box8145_8_gram56_right.bind (run row8145Orientation.signs 6 0x74b876a882a6b465a2658654)) = box8145_8_gram58_run0 := by decide +kernel

private theorem box8145_8_gram58_run : box8145_8_gram56_right.bind (run row8145Orientation.signs 6 0x74b876a882a6b465a2658654) = box8145_8_gram58_run0 :=
  box8145_8_gram58_run0_eq

private def box8145_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram58_run0 0 0 1 5 (170618141446817) false).map Grid.toRows)
private def box8145_8_gram58_left : Option (Grid 12) := box8145_8_gram58_leftRows.map Grid.ofRows
private theorem box8145_8_gram58_left_eq : splitChild? row8145Orientation.signs box8145_8_gram58_run0 0 0 1 5 (170618141446817) false = box8145_8_gram58_left := by decide +kernel

private def box8145_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram58_run0 0 0 1 5 (170618141446817) true).map Grid.toRows)
private def box8145_8_gram58_right : Option (Grid 12) := box8145_8_gram58_rightRows.map Grid.ofRows
private theorem box8145_8_gram58_right_eq : splitChild? row8145Orientation.signs box8145_8_gram58_run0 0 0 1 5 (170618141446817) true = box8145_8_gram58_right := by decide +kernel

private theorem box8145_8_gram59_run : box8145_8_gram58_left.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram58_left :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram58_left

private def box8145_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram58_left 0 0 4 5 (91561698861648) false).map Grid.toRows)
private def box8145_8_gram59_left : Option (Grid 12) := box8145_8_gram59_leftRows.map Grid.ofRows
private theorem box8145_8_gram59_left_eq : splitChild? row8145Orientation.signs box8145_8_gram58_left 0 0 4 5 (91561698861648) false = box8145_8_gram59_left := by decide +kernel

private def box8145_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram58_left 0 0 4 5 (91561698861648) true).map Grid.toRows)
private def box8145_8_gram59_right : Option (Grid 12) := box8145_8_gram59_rightRows.map Grid.ofRows
private theorem box8145_8_gram59_right_eq : splitChild? row8145Orientation.signs box8145_8_gram58_left 0 0 4 5 (91561698861648) true = box8145_8_gram59_right := by decide +kernel

private def box8145_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram59_left.bind (run row8145Orientation.signs 32 0x704374824382834243618241724172307130213063104310321070a9905481926352a0529042504240515041213063205310321082a9925421546052504240515041))).map Grid.toRows)
private def box8145_8_gram60_run0 : Option (Grid 12) := box8145_8_gram60_run0Rows.map Grid.ofRows
private theorem box8145_8_gram60_run0_eq : (box8145_8_gram59_left.bind (run row8145Orientation.signs 32 0x704374824382834243618241724172307130213063104310321070a9905481926352a0529042504240515041213063205310321082a9925421546052504240515041)) = box8145_8_gram60_run0 := by decide +kernel

private def box8145_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram60_run0.bind (run row8145Orientation.signs 1 0x7043))).map Grid.toRows)
private def box8145_8_gram60_run32 : Option (Grid 12) := box8145_8_gram60_run32Rows.map Grid.ofRows
private theorem box8145_8_gram60_run32_eq : (box8145_8_gram60_run0.bind (run row8145Orientation.signs 1 0x7043)) = box8145_8_gram60_run32 := by decide +kernel

private theorem box8145_8_gram60_run : box8145_8_gram59_left.bind (run row8145Orientation.signs 33 0x704374824382834243618241724172307130213063104310321070a9905481926352a0529042504240515041213063205310321082a9925421546052504240515041) = box8145_8_gram60_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x704374824382834243618241724172307130213063104310321070a9905481926352a0529042504240515041213063205310321082a9925421546052504240515041 box8145_8_gram60_run0_eq (box8145_8_gram60_run32_eq)

def box8145_8_gram60 : Tree 12 := .close 33 0x704374824382834243618241724172307130213063104310321070a9905481926352a0529042504240515041213063205310321082a9925421546052504240515041
private theorem box8145_8_gram60_checked : box8145_8_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram60_run (by decide +kernel)

private def box8145_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram59_right.bind (run row8145Orientation.signs 22 0x5162615265212130321021a6a1846184a1928192a1522130321086b9a4b82195b4659654865492549154a452))).map Grid.toRows)
private def box8145_8_gram61_run0 : Option (Grid 12) := box8145_8_gram61_run0Rows.map Grid.ofRows
private theorem box8145_8_gram61_run0_eq : (box8145_8_gram59_right.bind (run row8145Orientation.signs 22 0x5162615265212130321021a6a1846184a1928192a1522130321086b9a4b82195b4659654865492549154a452)) = box8145_8_gram61_run0 := by decide +kernel

private theorem box8145_8_gram61_run : box8145_8_gram59_right.bind (run row8145Orientation.signs 22 0x5162615265212130321021a6a1846184a1928192a1522130321086b9a4b82195b4659654865492549154a452) = box8145_8_gram61_run0 :=
  box8145_8_gram61_run0_eq

def box8145_8_gram61 : Tree 12 := .close 22 0x5162615265212130321021a6a1846184a1928192a1522130321086b9a4b82195b4659654865492549154a452
private theorem box8145_8_gram61_checked : box8145_8_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram61_run (by decide +kernel)

def box8145_8_gram59 : Tree 12 := .split 0 0x0 4 5 (91561698861648) box8145_8_gram60 box8145_8_gram61
private theorem box8145_8_gram59_checked : box8145_8_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram58_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram59_run box8145_8_gram59_left_eq box8145_8_gram59_right_eq box8145_8_gram60_checked box8145_8_gram61_checked

private def box8145_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram58_right.bind (run row8145Orientation.signs 25 0x6130638483424361824143212130631032108376635253412130632053104310321060524051504121303210219540515041))).map Grid.toRows)
private def box8145_8_gram62_run0 : Option (Grid 12) := box8145_8_gram62_run0Rows.map Grid.ofRows
private theorem box8145_8_gram62_run0_eq : (box8145_8_gram58_right.bind (run row8145Orientation.signs 25 0x6130638483424361824143212130631032108376635253412130632053104310321060524051504121303210219540515041)) = box8145_8_gram62_run0 := by decide +kernel

private theorem box8145_8_gram62_run : box8145_8_gram58_right.bind (run row8145Orientation.signs 25 0x6130638483424361824143212130631032108376635253412130632053104310321060524051504121303210219540515041) = box8145_8_gram62_run0 :=
  box8145_8_gram62_run0_eq

def box8145_8_gram62 : Tree 12 := .close 25 0x6130638483424361824143212130631032108376635253412130632053104310321060524051504121303210219540515041
private theorem box8145_8_gram62_checked : box8145_8_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram62_run (by decide +kernel)

def box8145_8_gram58 : Tree 12 := .split 6 0x74b876a882a6b465a2658654 1 5 (170618141446817) box8145_8_gram59 box8145_8_gram62
private theorem box8145_8_gram58_checked : box8145_8_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram58_run box8145_8_gram58_left_eq box8145_8_gram58_right_eq box8145_8_gram59_checked box8145_8_gram62_checked

def box8145_8_gram56 : Tree 12 := .split 0 0x0 5 6 (66282420738821) box8145_8_gram57 box8145_8_gram58
private theorem box8145_8_gram56_checked : box8145_8_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram56_run box8145_8_gram56_left_eq box8145_8_gram56_right_eq box8145_8_gram57_checked box8145_8_gram58_checked

def box8145_8_gram50 : Tree 12 := .split 0 0x0 4 5 (68451477373796) box8145_8_gram51 box8145_8_gram56
private theorem box8145_8_gram50_checked : box8145_8_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram50_run box8145_8_gram50_left_eq box8145_8_gram50_right_eq box8145_8_gram51_checked box8145_8_gram56_checked

def box8145_8_gram28 : Tree 12 := .split 0 0x0 1 5 (134123476592726) box8145_8_gram29 box8145_8_gram50
private theorem box8145_8_gram28_checked : box8145_8_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram28_run box8145_8_gram28_left_eq box8145_8_gram28_right_eq box8145_8_gram29_checked box8145_8_gram50_checked

private def box8145_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram27_right.bind (run row8145Orientation.signs 2 0xb4655062))).map Grid.toRows)
private def box8145_8_gram63_run0 : Option (Grid 12) := box8145_8_gram63_run0Rows.map Grid.ofRows
private theorem box8145_8_gram63_run0_eq : (box8145_8_gram27_right.bind (run row8145Orientation.signs 2 0xb4655062)) = box8145_8_gram63_run0 := by decide +kernel

private theorem box8145_8_gram63_run : box8145_8_gram27_right.bind (run row8145Orientation.signs 2 0xb4655062) = box8145_8_gram63_run0 :=
  box8145_8_gram63_run0_eq

private def box8145_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram63_run0 0 0 1 5 (134123476592726) false).map Grid.toRows)
private def box8145_8_gram63_left : Option (Grid 12) := box8145_8_gram63_leftRows.map Grid.ofRows
private theorem box8145_8_gram63_left_eq : splitChild? row8145Orientation.signs box8145_8_gram63_run0 0 0 1 5 (134123476592726) false = box8145_8_gram63_left := by decide +kernel

private def box8145_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram63_run0 0 0 1 5 (134123476592726) true).map Grid.toRows)
private def box8145_8_gram63_right : Option (Grid 12) := box8145_8_gram63_rightRows.map Grid.ofRows
private theorem box8145_8_gram63_right_eq : splitChild? row8145Orientation.signs box8145_8_gram63_run0 0 0 1 5 (134123476592726) true = box8145_8_gram63_right := by decide +kernel

private theorem box8145_8_gram64_run : box8145_8_gram63_left.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram63_left :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram63_left

private def box8145_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram63_left 0 0 4 5 (68451477373796) false).map Grid.toRows)
private def box8145_8_gram64_left : Option (Grid 12) := box8145_8_gram64_leftRows.map Grid.ofRows
private theorem box8145_8_gram64_left_eq : splitChild? row8145Orientation.signs box8145_8_gram63_left 0 0 4 5 (68451477373796) false = box8145_8_gram64_left := by decide +kernel

private def box8145_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram63_left 0 0 4 5 (68451477373796) true).map Grid.toRows)
private def box8145_8_gram64_right : Option (Grid 12) := box8145_8_gram64_rightRows.map Grid.ofRows
private theorem box8145_8_gram64_right_eq : splitChild? row8145Orientation.signs box8145_8_gram63_left 0 0 4 5 (68451477373796) true = box8145_8_gram64_right := by decide +kernel

private def box8145_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram64_left.bind (run row8145Orientation.signs 2 0x96b88654))).map Grid.toRows)
private def box8145_8_gram65_run0 : Option (Grid 12) := box8145_8_gram65_run0Rows.map Grid.ofRows
private theorem box8145_8_gram65_run0_eq : (box8145_8_gram64_left.bind (run row8145Orientation.signs 2 0x96b88654)) = box8145_8_gram65_run0 := by decide +kernel

private theorem box8145_8_gram65_run : box8145_8_gram64_left.bind (run row8145Orientation.signs 2 0x96b88654) = box8145_8_gram65_run0 :=
  box8145_8_gram65_run0_eq

private def box8145_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram65_run0 0 0 5 6 (154385193420281) false).map Grid.toRows)
private def box8145_8_gram65_left : Option (Grid 12) := box8145_8_gram65_leftRows.map Grid.ofRows
private theorem box8145_8_gram65_left_eq : splitChild? row8145Orientation.signs box8145_8_gram65_run0 0 0 5 6 (154385193420281) false = box8145_8_gram65_left := by decide +kernel

private def box8145_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram65_run0 0 0 5 6 (154385193420281) true).map Grid.toRows)
private def box8145_8_gram65_right : Option (Grid 12) := box8145_8_gram65_rightRows.map Grid.ofRows
private theorem box8145_8_gram65_right_eq : splitChild? row8145Orientation.signs box8145_8_gram65_run0 0 0 5 6 (154385193420281) true = box8145_8_gram65_right := by decide +kernel

private theorem box8145_8_gram66_run : box8145_8_gram65_left.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram65_left :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram65_left

private def box8145_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram65_left 0 0 1 5 (97628811738635) false).map Grid.toRows)
private def box8145_8_gram66_left : Option (Grid 12) := box8145_8_gram66_leftRows.map Grid.ofRows
private theorem box8145_8_gram66_left_eq : splitChild? row8145Orientation.signs box8145_8_gram65_left 0 0 1 5 (97628811738635) false = box8145_8_gram66_left := by decide +kernel

private def box8145_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram65_left 0 0 1 5 (97628811738635) true).map Grid.toRows)
private def box8145_8_gram66_right : Option (Grid 12) := box8145_8_gram66_rightRows.map Grid.ofRows
private theorem box8145_8_gram66_right_eq : splitChild? row8145Orientation.signs box8145_8_gram65_left 0 0 1 5 (97628811738635) true = box8145_8_gram66_right := by decide +kernel

private def box8145_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram66_left.bind (run row8145Orientation.signs 9 0x652121303210216551626152213032102165))).map Grid.toRows)
private def box8145_8_gram67_run0 : Option (Grid 12) := box8145_8_gram67_run0Rows.map Grid.ofRows
private theorem box8145_8_gram67_run0_eq : (box8145_8_gram66_left.bind (run row8145Orientation.signs 9 0x652121303210216551626152213032102165)) = box8145_8_gram67_run0 := by decide +kernel

private theorem box8145_8_gram67_run : box8145_8_gram66_left.bind (run row8145Orientation.signs 9 0x652121303210216551626152213032102165) = box8145_8_gram67_run0 :=
  box8145_8_gram67_run0_eq

def box8145_8_gram67 : Tree 12 := .close 9 0x652121303210216551626152213032102165
private theorem box8145_8_gram67_checked : box8145_8_gram67.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram67_run (by decide +kernel)

private def box8145_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram66_right.bind (run row8145Orientation.signs 10 0x5261652121303210215451626152213032102154))).map Grid.toRows)
private def box8145_8_gram68_run0 : Option (Grid 12) := box8145_8_gram68_run0Rows.map Grid.ofRows
private theorem box8145_8_gram68_run0_eq : (box8145_8_gram66_right.bind (run row8145Orientation.signs 10 0x5261652121303210215451626152213032102154)) = box8145_8_gram68_run0 := by decide +kernel

private theorem box8145_8_gram68_run : box8145_8_gram66_right.bind (run row8145Orientation.signs 10 0x5261652121303210215451626152213032102154) = box8145_8_gram68_run0 :=
  box8145_8_gram68_run0_eq

def box8145_8_gram68 : Tree 12 := .close 10 0x5261652121303210215451626152213032102154
private theorem box8145_8_gram68_checked : box8145_8_gram68.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram68_run (by decide +kernel)

def box8145_8_gram66 : Tree 12 := .split 0 0x0 1 5 (97628811738635) box8145_8_gram67 box8145_8_gram68
private theorem box8145_8_gram66_checked : box8145_8_gram66.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram66_run box8145_8_gram66_left_eq box8145_8_gram66_right_eq box8145_8_gram67_checked box8145_8_gram68_checked

private def box8145_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram65_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_8_gram69_run0 : Option (Grid 12) := box8145_8_gram69_run0Rows.map Grid.ofRows
private theorem box8145_8_gram69_run0_eq : (box8145_8_gram65_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_8_gram69_run0 := by decide +kernel

private theorem box8145_8_gram69_run : box8145_8_gram65_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_8_gram69_run0 :=
  box8145_8_gram69_run0_eq

def box8145_8_gram69 : Tree 12 := .close 1 0x9065
private theorem box8145_8_gram69_checked : box8145_8_gram69.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram69_run (by decide +kernel)

def box8145_8_gram65 : Tree 12 := .split 2 0x96b88654 5 6 (154385193420281) box8145_8_gram66 box8145_8_gram69
private theorem box8145_8_gram65_checked : box8145_8_gram65.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram65_run box8145_8_gram65_left_eq box8145_8_gram65_right_eq box8145_8_gram66_checked box8145_8_gram69_checked

private def box8145_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram64_right.bind (run row8145Orientation.signs 6 0x54b885b6b465b864b5648654))).map Grid.toRows)
private def box8145_8_gram70_run0 : Option (Grid 12) := box8145_8_gram70_run0Rows.map Grid.ofRows
private theorem box8145_8_gram70_run0_eq : (box8145_8_gram64_right.bind (run row8145Orientation.signs 6 0x54b885b6b465b864b5648654)) = box8145_8_gram70_run0 := by decide +kernel

private theorem box8145_8_gram70_run : box8145_8_gram64_right.bind (run row8145Orientation.signs 6 0x54b885b6b465b864b5648654) = box8145_8_gram70_run0 :=
  box8145_8_gram70_run0_eq

def box8145_8_gram70 : Tree 12 := .close 6 0x54b885b6b465b864b5648654
private theorem box8145_8_gram70_checked : box8145_8_gram70.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram70_run (by decide +kernel)

def box8145_8_gram64 : Tree 12 := .split 0 0x0 4 5 (68451477373796) box8145_8_gram65 box8145_8_gram70
private theorem box8145_8_gram64_checked : box8145_8_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram64_run box8145_8_gram64_left_eq box8145_8_gram64_right_eq box8145_8_gram65_checked box8145_8_gram70_checked

private theorem box8145_8_gram71_run : box8145_8_gram63_right.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram63_right :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram63_right

private def box8145_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram63_right 0 0 4 5 (68451477373796) false).map Grid.toRows)
private def box8145_8_gram71_left : Option (Grid 12) := box8145_8_gram71_leftRows.map Grid.ofRows
private theorem box8145_8_gram71_left_eq : splitChild? row8145Orientation.signs box8145_8_gram63_right 0 0 4 5 (68451477373796) false = box8145_8_gram71_left := by decide +kernel

private def box8145_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram63_right 0 0 4 5 (68451477373796) true).map Grid.toRows)
private def box8145_8_gram71_right : Option (Grid 12) := box8145_8_gram71_rightRows.map Grid.ofRows
private theorem box8145_8_gram71_right_eq : splitChild? row8145Orientation.signs box8145_8_gram63_right 0 0 4 5 (68451477373796) true = box8145_8_gram71_right := by decide +kernel

private def box8145_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram71_left.bind (run row8145Orientation.signs 10 0x4210215440525041541040525041541040525041))).map Grid.toRows)
private def box8145_8_gram72_run0 : Option (Grid 12) := box8145_8_gram72_run0Rows.map Grid.ofRows
private theorem box8145_8_gram72_run0_eq : (box8145_8_gram71_left.bind (run row8145Orientation.signs 10 0x4210215440525041541040525041541040525041)) = box8145_8_gram72_run0 := by decide +kernel

private theorem box8145_8_gram72_run : box8145_8_gram71_left.bind (run row8145Orientation.signs 10 0x4210215440525041541040525041541040525041) = box8145_8_gram72_run0 :=
  box8145_8_gram72_run0_eq

def box8145_8_gram72 : Tree 12 := .close 10 0x4210215440525041541040525041541040525041
private theorem box8145_8_gram72_checked : box8145_8_gram72.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram71_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram72_run (by decide +kernel)

private def box8145_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram71_right.bind (run row8145Orientation.signs 6 0x54b885b6b465b864b5648654))).map Grid.toRows)
private def box8145_8_gram73_run0 : Option (Grid 12) := box8145_8_gram73_run0Rows.map Grid.ofRows
private theorem box8145_8_gram73_run0_eq : (box8145_8_gram71_right.bind (run row8145Orientation.signs 6 0x54b885b6b465b864b5648654)) = box8145_8_gram73_run0 := by decide +kernel

private theorem box8145_8_gram73_run : box8145_8_gram71_right.bind (run row8145Orientation.signs 6 0x54b885b6b465b864b5648654) = box8145_8_gram73_run0 :=
  box8145_8_gram73_run0_eq

def box8145_8_gram73 : Tree 12 := .close 6 0x54b885b6b465b864b5648654
private theorem box8145_8_gram73_checked : box8145_8_gram73.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram71_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram73_run (by decide +kernel)

def box8145_8_gram71 : Tree 12 := .split 0 0x0 4 5 (68451477373796) box8145_8_gram72 box8145_8_gram73
private theorem box8145_8_gram71_checked : box8145_8_gram71.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram63_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram71_run box8145_8_gram71_left_eq box8145_8_gram71_right_eq box8145_8_gram72_checked box8145_8_gram73_checked

def box8145_8_gram63 : Tree 12 := .split 2 0xb4655062 1 5 (134123476592726) box8145_8_gram64 box8145_8_gram71
private theorem box8145_8_gram63_checked : box8145_8_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram63_run box8145_8_gram63_left_eq box8145_8_gram63_right_eq box8145_8_gram64_checked box8145_8_gram71_checked

def box8145_8_gram27 : Tree 12 := .split 0 0x0 5 6 (110333807079551) box8145_8_gram28 box8145_8_gram63
private theorem box8145_8_gram27_checked : box8145_8_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram27_run box8145_8_gram27_left_eq box8145_8_gram27_right_eq box8145_8_gram28_checked box8145_8_gram63_checked

private def box8145_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram26_right.bind (run row8145Orientation.signs 31 0x74327241432171302130321072a470a421848192a05274a874a682a6928586a47264a25492549154a4528542504254b9a4b882a64295b4658654a2548254))).map Grid.toRows)
private def box8145_8_gram74_run0 : Option (Grid 12) := box8145_8_gram74_run0Rows.map Grid.ofRows
private theorem box8145_8_gram74_run0_eq : (box8145_8_gram26_right.bind (run row8145Orientation.signs 31 0x74327241432171302130321072a470a421848192a05274a874a682a6928586a47264a25492549154a4528542504254b9a4b882a64295b4658654a2548254)) = box8145_8_gram74_run0 := by decide +kernel

private theorem box8145_8_gram74_run : box8145_8_gram26_right.bind (run row8145Orientation.signs 31 0x74327241432171302130321072a470a421848192a05274a874a682a6928586a47264a25492549154a4528542504254b9a4b882a64295b4658654a2548254) = box8145_8_gram74_run0 :=
  box8145_8_gram74_run0_eq

def box8145_8_gram74 : Tree 12 := .close 31 0x74327241432171302130321072a470a421848192a05274a874a682a6928586a47264a25492549154a4528542504254b9a4b882a64295b4658654a2548254
private theorem box8145_8_gram74_checked : box8145_8_gram74.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram74_run (by decide +kernel)

def box8145_8_gram26 : Tree 12 := .split 0 0x0 4 5 (114671920349500) box8145_8_gram27 box8145_8_gram74
theorem box8145_8_gram26_checked : box8145_8_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram26_run box8145_8_gram26_left_eq box8145_8_gram26_right_eq box8145_8_gram27_checked box8145_8_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
