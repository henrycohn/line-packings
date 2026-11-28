module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box01.Bounds

/-! # Gram checks for row 8145 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8145_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram0_right.bind (run row8145Orientation.signs 2 0x85b9b5a9))).map Grid.toRows)
private def box8145_1_gram32_run0 : Option (Grid 12) := box8145_1_gram32_run0Rows.map Grid.ofRows
private theorem box8145_1_gram32_run0_eq : (box8145_1_gram0_right.bind (run row8145Orientation.signs 2 0x85b9b5a9)) = box8145_1_gram32_run0 := by decide +kernel

private theorem box8145_1_gram32_run : box8145_1_gram0_right.bind (run row8145Orientation.signs 2 0x85b9b5a9) = box8145_1_gram32_run0 :=
  box8145_1_gram32_run0_eq

private def box8145_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram32_run0 0 0 4 5 (109603744591009) false).map Grid.toRows)
private def box8145_1_gram32_left : Option (Grid 12) := box8145_1_gram32_leftRows.map Grid.ofRows
private theorem box8145_1_gram32_left_eq : splitChild? row8145Orientation.signs box8145_1_gram32_run0 0 0 4 5 (109603744591009) false = box8145_1_gram32_left := by decide +kernel

private def box8145_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram32_run0 0 0 4 5 (109603744591009) true).map Grid.toRows)
private def box8145_1_gram32_right : Option (Grid 12) := box8145_1_gram32_rightRows.map Grid.ofRows
private theorem box8145_1_gram32_right_eq : splitChild? row8145Orientation.signs box8145_1_gram32_run0 0 0 4 5 (109603744591009) true = box8145_1_gram32_right := by decide +kernel

private theorem box8145_1_gram33_run : box8145_1_gram32_left.bind (run row8145Orientation.signs 0 0x0) = box8145_1_gram32_left :=
  run_from_zero row8145Orientation.signs 0 box8145_1_gram32_left

private def box8145_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram32_left 0 0 5 6 (109603744591009) false).map Grid.toRows)
private def box8145_1_gram33_left : Option (Grid 12) := box8145_1_gram33_leftRows.map Grid.ofRows
private theorem box8145_1_gram33_left_eq : splitChild? row8145Orientation.signs box8145_1_gram32_left 0 0 5 6 (109603744591009) false = box8145_1_gram33_left := by decide +kernel

private def box8145_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram32_left 0 0 5 6 (109603744591009) true).map Grid.toRows)
private def box8145_1_gram33_right : Option (Grid 12) := box8145_1_gram33_rightRows.map Grid.ofRows
private theorem box8145_1_gram33_right_eq : splitChild? row8145Orientation.signs box8145_1_gram32_left 0 0 5 6 (109603744591009) true = box8145_1_gram33_right := by decide +kernel

private def box8145_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram33_left.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_1_gram34_run0 : Option (Grid 12) := box8145_1_gram34_run0Rows.map Grid.ofRows
private theorem box8145_1_gram34_run0_eq : (box8145_1_gram33_left.bind (run row8145Orientation.signs 1 0xa265)) = box8145_1_gram34_run0 := by decide +kernel

private theorem box8145_1_gram34_run : box8145_1_gram33_left.bind (run row8145Orientation.signs 1 0xa265) = box8145_1_gram34_run0 :=
  box8145_1_gram34_run0_eq

private def box8145_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram34_run0 0 0 1 5 (126506814609015) false).map Grid.toRows)
private def box8145_1_gram34_left : Option (Grid 12) := box8145_1_gram34_leftRows.map Grid.ofRows
private theorem box8145_1_gram34_left_eq : splitChild? row8145Orientation.signs box8145_1_gram34_run0 0 0 1 5 (126506814609015) false = box8145_1_gram34_left := by decide +kernel

private def box8145_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram34_run0 0 0 1 5 (126506814609015) true).map Grid.toRows)
private def box8145_1_gram34_right : Option (Grid 12) := box8145_1_gram34_rightRows.map Grid.ofRows
private theorem box8145_1_gram34_right_eq : splitChild? row8145Orientation.signs box8145_1_gram34_run0 0 0 1 5 (126506814609015) true = box8145_1_gram34_right := by decide +kernel

private def box8145_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram34_left.bind (run row8145Orientation.signs 1 0xa152))).map Grid.toRows)
private def box8145_1_gram35_run0 : Option (Grid 12) := box8145_1_gram35_run0Rows.map Grid.ofRows
private theorem box8145_1_gram35_run0_eq : (box8145_1_gram34_left.bind (run row8145Orientation.signs 1 0xa152)) = box8145_1_gram35_run0 := by decide +kernel

private theorem box8145_1_gram35_run : box8145_1_gram34_left.bind (run row8145Orientation.signs 1 0xa152) = box8145_1_gram35_run0 :=
  box8145_1_gram35_run0_eq

private def box8145_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram35_run0 0 0 4 5 (62142239410324) false).map Grid.toRows)
private def box8145_1_gram35_left : Option (Grid 12) := box8145_1_gram35_leftRows.map Grid.ofRows
private theorem box8145_1_gram35_left_eq : splitChild? row8145Orientation.signs box8145_1_gram35_run0 0 0 4 5 (62142239410324) false = box8145_1_gram35_left := by decide +kernel

private def box8145_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram35_run0 0 0 4 5 (62142239410324) true).map Grid.toRows)
private def box8145_1_gram35_right : Option (Grid 12) := box8145_1_gram35_rightRows.map Grid.ofRows
private theorem box8145_1_gram35_right_eq : splitChild? row8145Orientation.signs box8145_1_gram35_run0 0 0 4 5 (62142239410324) true = box8145_1_gram35_right := by decide +kernel

private def box8145_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram35_left.bind (run row8145Orientation.signs 5 0x21303210213032102154))).map Grid.toRows)
private def box8145_1_gram36_run0 : Option (Grid 12) := box8145_1_gram36_run0Rows.map Grid.ofRows
private theorem box8145_1_gram36_run0_eq : (box8145_1_gram35_left.bind (run row8145Orientation.signs 5 0x21303210213032102154)) = box8145_1_gram36_run0 := by decide +kernel

private theorem box8145_1_gram36_run : box8145_1_gram35_left.bind (run row8145Orientation.signs 5 0x21303210213032102154) = box8145_1_gram36_run0 :=
  box8145_1_gram36_run0_eq

private def box8145_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram36_run0 0 0 5 6 (62142239410324) false).map Grid.toRows)
private def box8145_1_gram36_left : Option (Grid 12) := box8145_1_gram36_leftRows.map Grid.ofRows
private theorem box8145_1_gram36_left_eq : splitChild? row8145Orientation.signs box8145_1_gram36_run0 0 0 5 6 (62142239410324) false = box8145_1_gram36_left := by decide +kernel

private def box8145_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram36_run0 0 0 5 6 (62142239410324) true).map Grid.toRows)
private def box8145_1_gram36_right : Option (Grid 12) := box8145_1_gram36_rightRows.map Grid.ofRows
private theorem box8145_1_gram36_right_eq : splitChild? row8145Orientation.signs box8145_1_gram36_run0 0 0 5 6 (62142239410324) true = box8145_1_gram36_right := by decide +kernel

private def box8145_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram36_left.bind (run row8145Orientation.signs 31 0x217371437432432172302130321042a6a46521657264615465a251622130321074a842a6a465a2652165615465a2514221303210a265216565a2a452a265))).map Grid.toRows)
private def box8145_1_gram37_run0 : Option (Grid 12) := box8145_1_gram37_run0Rows.map Grid.ofRows
private theorem box8145_1_gram37_run0_eq : (box8145_1_gram36_left.bind (run row8145Orientation.signs 31 0x217371437432432172302130321042a6a46521657264615465a251622130321074a842a6a465a2652165615465a2514221303210a265216565a2a452a265)) = box8145_1_gram37_run0 := by decide +kernel

private theorem box8145_1_gram37_run : box8145_1_gram36_left.bind (run row8145Orientation.signs 31 0x217371437432432172302130321042a6a46521657264615465a251622130321074a842a6a465a2652165615465a2514221303210a265216565a2a452a265) = box8145_1_gram37_run0 :=
  box8145_1_gram37_run0_eq

def box8145_1_gram37 : Tree 12 := .close 31 0x217371437432432172302130321042a6a46521657264615465a251622130321074a842a6a465a2652165615465a2514221303210a265216565a2a452a265
private theorem box8145_1_gram37_checked : box8145_1_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram37_run (by decide +kernel)

private def box8145_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram36_right.bind (run row8145Orientation.signs 32 0xa2652154516250424051652121303210215451626152504240512130321021545162504240512130321021545162504240512130321021545162504240512130321021545162213032102154516221303210213032102154a152514221303210))).map Grid.toRows)
private def box8145_1_gram38_run0 : Option (Grid 12) := box8145_1_gram38_run0Rows.map Grid.ofRows
private theorem box8145_1_gram38_run0_eq : (box8145_1_gram36_right.bind (run row8145Orientation.signs 32 0xa2652154516250424051652121303210215451626152504240512130321021545162504240512130321021545162504240512130321021545162504240512130321021545162213032102154516221303210213032102154a152514221303210)) = box8145_1_gram38_run0 := by decide +kernel

private def box8145_1_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram38_run0.bind (run row8145Orientation.signs 16 0xa265215451625042405165212130321021545162615250424051213032102154))).map Grid.toRows)
private def box8145_1_gram38_run32 : Option (Grid 12) := box8145_1_gram38_run32Rows.map Grid.ofRows
private theorem box8145_1_gram38_run32_eq : (box8145_1_gram38_run0.bind (run row8145Orientation.signs 16 0xa265215451625042405165212130321021545162615250424051213032102154)) = box8145_1_gram38_run32 := by decide +kernel

private theorem box8145_1_gram38_run : box8145_1_gram36_right.bind (run row8145Orientation.signs 48 0xa2652154516250424051652121303210215451626152504240512130321021545162504240512130321021545162504240512130321021545162504240512130321021545162213032102154516221303210213032102154a152514221303210) = box8145_1_gram38_run32 :=
  run_from_eq row8145Orientation.signs 32 16 0xa2652154516250424051652121303210215451626152504240512130321021545162504240512130321021545162504240512130321021545162504240512130321021545162213032102154516221303210213032102154a152514221303210 box8145_1_gram38_run0_eq (box8145_1_gram38_run32_eq)

private def box8145_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram38_run32 0 0 4 5 (38411486819982) false).map Grid.toRows)
private def box8145_1_gram38_left : Option (Grid 12) := box8145_1_gram38_leftRows.map Grid.ofRows
private theorem box8145_1_gram38_left_eq : splitChild? row8145Orientation.signs box8145_1_gram38_run32 0 0 4 5 (38411486819982) false = box8145_1_gram38_left := by decide +kernel

private def box8145_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram38_run32 0 0 4 5 (38411486819982) true).map Grid.toRows)
private def box8145_1_gram38_right : Option (Grid 12) := box8145_1_gram38_rightRows.map Grid.ofRows
private theorem box8145_1_gram38_right_eq : splitChild? row8145Orientation.signs box8145_1_gram38_run32 0 0 4 5 (38411486819982) true = box8145_1_gram38_right := by decide +kernel

private def box8145_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram38_left.bind (run row8145Orientation.signs 11 0x65416521213032105164615421546152654251424251))).map Grid.toRows)
private def box8145_1_gram39_run0 : Option (Grid 12) := box8145_1_gram39_run0Rows.map Grid.ofRows
private theorem box8145_1_gram39_run0_eq : (box8145_1_gram38_left.bind (run row8145Orientation.signs 11 0x65416521213032105164615421546152654251424251)) = box8145_1_gram39_run0 := by decide +kernel

private theorem box8145_1_gram39_run : box8145_1_gram38_left.bind (run row8145Orientation.signs 11 0x65416521213032105164615421546152654251424251) = box8145_1_gram39_run0 :=
  box8145_1_gram39_run0_eq

def box8145_1_gram39 : Tree 12 := .close 11 0x65416521213032105164615421546152654251424251
private theorem box8145_1_gram39_checked : box8145_1_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram39_run (by decide +kernel)

private def box8145_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram38_right.bind (run row8145Orientation.signs 32 0x52a885a682a6a28686a582a586548541824165212130321081a621a6a1848192a1625162a45261528691965142518241a4502130321082a6a1658194965486549254915421545162a0626152504242516051405121303210))).map Grid.toRows)
private def box8145_1_gram40_run0 : Option (Grid 12) := box8145_1_gram40_run0Rows.map Grid.ofRows
private theorem box8145_1_gram40_run0_eq : (box8145_1_gram38_right.bind (run row8145Orientation.signs 32 0x52a885a682a6a28686a582a586548541824165212130321081a621a6a1848192a1625162a45261528691965142518241a4502130321082a6a1658194965486549254915421545162a0626152504242516051405121303210)) = box8145_1_gram40_run0 := by decide +kernel

private def box8145_1_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram40_run0.bind (run row8145Orientation.signs 12 0x52a885a682a6a28686a582a5865485418241652121303210))).map Grid.toRows)
private def box8145_1_gram40_run32 : Option (Grid 12) := box8145_1_gram40_run32Rows.map Grid.ofRows
private theorem box8145_1_gram40_run32_eq : (box8145_1_gram40_run0.bind (run row8145Orientation.signs 12 0x52a885a682a6a28686a582a5865485418241652121303210)) = box8145_1_gram40_run32 := by decide +kernel

private theorem box8145_1_gram40_run : box8145_1_gram38_right.bind (run row8145Orientation.signs 44 0x52a885a682a6a28686a582a586548541824165212130321081a621a6a1848192a1625162a45261528691965142518241a4502130321082a6a1658194965486549254915421545162a0626152504242516051405121303210) = box8145_1_gram40_run32 :=
  run_from_eq row8145Orientation.signs 32 12 0x52a885a682a6a28686a582a586548541824165212130321081a621a6a1848192a1625162a45261528691965142518241a4502130321082a6a1658194965486549254915421545162a0626152504242516051405121303210 box8145_1_gram40_run0_eq (box8145_1_gram40_run32_eq)

def box8145_1_gram40 : Tree 12 := .close 44 0x52a885a682a6a28686a582a586548541824165212130321081a621a6a1848192a1625162a45261528691965142518241a4502130321082a6a1658194965486549254915421545162a0626152504242516051405121303210
private theorem box8145_1_gram40_checked : box8145_1_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram40_run (by decide +kernel)

def box8145_1_gram38 : Tree 12 := .split 48 0xa2652154516250424051652121303210215451626152504240512130321021545162504240512130321021545162504240512130321021545162504240512130321021545162213032102154516221303210213032102154a152514221303210 4 5 (38411486819982) box8145_1_gram39 box8145_1_gram40
private theorem box8145_1_gram38_checked : box8145_1_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram38_run box8145_1_gram38_left_eq box8145_1_gram38_right_eq box8145_1_gram39_checked box8145_1_gram40_checked

def box8145_1_gram36 : Tree 12 := .split 5 0x21303210213032102154 5 6 (62142239410324) box8145_1_gram37 box8145_1_gram38
private theorem box8145_1_gram36_checked : box8145_1_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram35_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram36_run box8145_1_gram36_left_eq box8145_1_gram36_right_eq box8145_1_gram37_checked box8145_1_gram38_checked

private def box8145_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram35_right.bind (run row8145Orientation.signs 3 0x92549154a452))).map Grid.toRows)
private def box8145_1_gram41_run0 : Option (Grid 12) := box8145_1_gram41_run0Rows.map Grid.ofRows
private theorem box8145_1_gram41_run0_eq : (box8145_1_gram35_right.bind (run row8145Orientation.signs 3 0x92549154a452)) = box8145_1_gram41_run0 := by decide +kernel

private theorem box8145_1_gram41_run : box8145_1_gram35_right.bind (run row8145Orientation.signs 3 0x92549154a452) = box8145_1_gram41_run0 :=
  box8145_1_gram41_run0_eq

private def box8145_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram41_run0 0 0 5 6 (62142239410324) false).map Grid.toRows)
private def box8145_1_gram41_left : Option (Grid 12) := box8145_1_gram41_leftRows.map Grid.ofRows
private theorem box8145_1_gram41_left_eq : splitChild? row8145Orientation.signs box8145_1_gram41_run0 0 0 5 6 (62142239410324) false = box8145_1_gram41_left := by decide +kernel

private def box8145_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram41_run0 0 0 5 6 (62142239410324) true).map Grid.toRows)
private def box8145_1_gram41_right : Option (Grid 12) := box8145_1_gram41_rightRows.map Grid.ofRows
private theorem box8145_1_gram41_right_eq : splitChild? row8145Orientation.signs box8145_1_gram41_run0 0 0 5 6 (62142239410324) true = box8145_1_gram41_right := by decide +kernel

private def box8145_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram41_left.bind (run row8145Orientation.signs 32 0x65212130321061a821a686a5a18451848654815485a265a2a162516261528142a46182412130321082a681a6a465a26542652165a1848564865465a28192a1625162a452a15291422130321082a6a465a26542652165865465a2824121303210a265216565a22130321021a6a265a165))).map Grid.toRows)
private def box8145_1_gram42_run0 : Option (Grid 12) := box8145_1_gram42_run0Rows.map Grid.ofRows
private theorem box8145_1_gram42_run0_eq : (box8145_1_gram41_left.bind (run row8145Orientation.signs 32 0x65212130321061a821a686a5a18451848654815485a265a2a162516261528142a46182412130321082a681a6a465a26542652165a1848564865465a28192a1625162a452a15291422130321082a6a465a26542652165865465a2824121303210a265216565a22130321021a6a265a165)) = box8145_1_gram42_run0 := by decide +kernel

private def box8145_1_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram42_run0.bind (run row8145Orientation.signs 24 0x65212130321061a821a686a5a18451848654815485a265a2a162516261528142a46182412130321082a681a6a465a265))).map Grid.toRows)
private def box8145_1_gram42_run32 : Option (Grid 12) := box8145_1_gram42_run32Rows.map Grid.ofRows
private theorem box8145_1_gram42_run32_eq : (box8145_1_gram42_run0.bind (run row8145Orientation.signs 24 0x65212130321061a821a686a5a18451848654815485a265a2a162516261528142a46182412130321082a681a6a465a265)) = box8145_1_gram42_run32 := by decide +kernel

private theorem box8145_1_gram42_run : box8145_1_gram41_left.bind (run row8145Orientation.signs 56 0x65212130321061a821a686a5a18451848654815485a265a2a162516261528142a46182412130321082a681a6a465a26542652165a1848564865465a28192a1625162a452a15291422130321082a6a465a26542652165865465a2824121303210a265216565a22130321021a6a265a165) = box8145_1_gram42_run32 :=
  run_from_eq row8145Orientation.signs 32 24 0x65212130321061a821a686a5a18451848654815485a265a2a162516261528142a46182412130321082a681a6a465a26542652165a1848564865465a28192a1625162a452a15291422130321082a6a465a26542652165865465a2824121303210a265216565a22130321021a6a265a165 box8145_1_gram42_run0_eq (box8145_1_gram42_run32_eq)

def box8145_1_gram42 : Tree 12 := .close 56 0x65212130321061a821a686a5a18451848654815485a265a2a162516261528142a46182412130321082a681a6a465a26542652165a1848564865465a28192a1625162a452a15291422130321082a6a465a26542652165865465a2824121303210a265216565a22130321021a6a265a165
private theorem box8145_1_gram42_checked : box8145_1_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram42_run (by decide +kernel)

private def box8145_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram41_right.bind (run row8145Orientation.signs 2 0x82a68654))).map Grid.toRows)
private def box8145_1_gram43_run0 : Option (Grid 12) := box8145_1_gram43_run0Rows.map Grid.ofRows
private theorem box8145_1_gram43_run0_eq : (box8145_1_gram41_right.bind (run row8145Orientation.signs 2 0x82a68654)) = box8145_1_gram43_run0 := by decide +kernel

private theorem box8145_1_gram43_run : box8145_1_gram41_right.bind (run row8145Orientation.signs 2 0x82a68654) = box8145_1_gram43_run0 :=
  box8145_1_gram43_run0_eq

private def box8145_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram43_run0 0 0 1 5 (87496844437333) false).map Grid.toRows)
private def box8145_1_gram43_left : Option (Grid 12) := box8145_1_gram43_leftRows.map Grid.ofRows
private theorem box8145_1_gram43_left_eq : splitChild? row8145Orientation.signs box8145_1_gram43_run0 0 0 1 5 (87496844437333) false = box8145_1_gram43_left := by decide +kernel

private def box8145_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram43_run0 0 0 1 5 (87496844437333) true).map Grid.toRows)
private def box8145_1_gram43_right : Option (Grid 12) := box8145_1_gram43_rightRows.map Grid.ofRows
private theorem box8145_1_gram43_right_eq : splitChild? row8145Orientation.signs box8145_1_gram43_run0 0 0 1 5 (87496844437333) true = box8145_1_gram43_right := by decide +kernel

private def box8145_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram43_left.bind (run row8145Orientation.signs 32 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a162516261528142a461213032102184a1622130321082a621a6a18486546152a461854121303210a1842184a16261528142a4612130321082a681a6a1842184a16261528691a461965182412130321082a681a6a184a16261528691a461965121303210a1848192a1626152a4619251824121303210914221303210a16521659154a152))).map Grid.toRows)
private def box8145_1_gram44_run0 : Option (Grid 12) := box8145_1_gram44_run0Rows.map Grid.ofRows
private theorem box8145_1_gram44_run0_eq : (box8145_1_gram43_left.bind (run row8145Orientation.signs 32 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a162516261528142a461213032102184a1622130321082a621a6a18486546152a461854121303210a1842184a16261528142a4612130321082a681a6a1842184a16261528691a461965182412130321082a681a6a184a16261528691a461965121303210a1848192a1626152a4619251824121303210914221303210a16521659154a152)) = box8145_1_gram44_run0 := by decide +kernel

private def box8145_1_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram44_run0.bind (run row8145Orientation.signs 32 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a162516261528142a461213032102184a1622130321082a621a6a18486546152a461854121303210a1842184a16261528142a4612130321082a681a6a1842184a1626152))).map Grid.toRows)
private def box8145_1_gram44_run32 : Option (Grid 12) := box8145_1_gram44_run32Rows.map Grid.ofRows
private theorem box8145_1_gram44_run32_eq : (box8145_1_gram44_run0.bind (run row8145Orientation.signs 32 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a162516261528142a461213032102184a1622130321082a621a6a18486546152a461854121303210a1842184a16261528142a4612130321082a681a6a1842184a1626152)) = box8145_1_gram44_run32 := by decide +kernel

private def box8145_1_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram44_run32.bind (run row8145Orientation.signs 32 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a1625162))).map Grid.toRows)
private def box8145_1_gram44_run64 : Option (Grid 12) := box8145_1_gram44_run64Rows.map Grid.ofRows
private theorem box8145_1_gram44_run64_eq : (box8145_1_gram44_run32.bind (run row8145Orientation.signs 32 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a1625162)) = box8145_1_gram44_run64 := by decide +kernel

private def box8145_1_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram44_run64.bind (run row8145Orientation.signs 2 0x41a881a6))).map Grid.toRows)
private def box8145_1_gram44_run96 : Option (Grid 12) := box8145_1_gram44_run96Rows.map Grid.ofRows
private theorem box8145_1_gram44_run96_eq : (box8145_1_gram44_run64.bind (run row8145Orientation.signs 2 0x41a881a6)) = box8145_1_gram44_run96 := by decide +kernel

private theorem box8145_1_gram44_run : box8145_1_gram43_left.bind (run row8145Orientation.signs 98 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a162516261528142a461213032102184a1622130321082a621a6a18486546152a461854121303210a1842184a16261528142a4612130321082a681a6a1842184a16261528691a461965182412130321082a681a6a184a16261528691a461965121303210a1848192a1626152a4619251824121303210914221303210a16521659154a152) = box8145_1_gram44_run96 :=
  run_from_eq row8145Orientation.signs 32 66 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a162516261528142a461213032102184a1622130321082a621a6a18486546152a461854121303210a1842184a16261528142a4612130321082a681a6a1842184a16261528691a461965182412130321082a681a6a184a16261528691a461965121303210a1848192a1626152a4619251824121303210914221303210a16521659154a152 box8145_1_gram44_run0_eq (run_from_eq row8145Orientation.signs 32 34 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a162516261528142a461213032102184a1622130321082a621a6a18486546152a461854121303210a1842184a16261528142a4612130321082a681a6a1842184a1626152 box8145_1_gram44_run32_eq (run_from_eq row8145Orientation.signs 32 2 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a1625162 box8145_1_gram44_run64_eq (box8145_1_gram44_run96_eq)))

def box8145_1_gram44 : Tree 12 := .close 98 0x41a881a686a5a184a16261528691a4619651854165212130321021a6a465a18481649154a1625162a452615291428691a461a26165212130321021a6a1849154a162516261528142a461213032102184a1622130321082a621a6a18486546152a461854121303210a1842184a16261528142a4612130321082a681a6a1842184a16261528691a461965182412130321082a681a6a184a16261528691a461965121303210a1848192a1626152a4619251824121303210914221303210a16521659154a152
private theorem box8145_1_gram44_checked : box8145_1_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram43_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram44_run (by decide +kernel)

private def box8145_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram43_right.bind (run row8145Orientation.signs 9 0x615221303210216551622130321021652154))).map Grid.toRows)
private def box8145_1_gram45_run0 : Option (Grid 12) := box8145_1_gram45_run0Rows.map Grid.ofRows
private theorem box8145_1_gram45_run0_eq : (box8145_1_gram43_right.bind (run row8145Orientation.signs 9 0x615221303210216551622130321021652154)) = box8145_1_gram45_run0 := by decide +kernel

private theorem box8145_1_gram45_run : box8145_1_gram43_right.bind (run row8145Orientation.signs 9 0x615221303210216551622130321021652154) = box8145_1_gram45_run0 :=
  box8145_1_gram45_run0_eq

def box8145_1_gram45 : Tree 12 := .close 9 0x615221303210216551622130321021652154
private theorem box8145_1_gram45_checked : box8145_1_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram45_run (by decide +kernel)

def box8145_1_gram43 : Tree 12 := .split 2 0x82a68654 1 5 (87496844437333) box8145_1_gram44 box8145_1_gram45
private theorem box8145_1_gram43_checked : box8145_1_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram41_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram43_run box8145_1_gram43_left_eq box8145_1_gram43_right_eq box8145_1_gram44_checked box8145_1_gram45_checked

def box8145_1_gram41 : Tree 12 := .split 3 0x92549154a452 5 6 (62142239410324) box8145_1_gram42 box8145_1_gram43
private theorem box8145_1_gram41_checked : box8145_1_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram35_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram41_run box8145_1_gram41_left_eq box8145_1_gram41_right_eq box8145_1_gram42_checked box8145_1_gram43_checked

def box8145_1_gram35 : Tree 12 := .split 1 0xa152 4 5 (62142239410324) box8145_1_gram36 box8145_1_gram41
private theorem box8145_1_gram35_checked : box8145_1_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram35_run box8145_1_gram35_left_eq box8145_1_gram35_right_eq box8145_1_gram36_checked box8145_1_gram41_checked

private theorem box8145_1_gram46_run : box8145_1_gram34_right.bind (run row8145Orientation.signs 0 0x0) = box8145_1_gram34_right :=
  run_from_zero row8145Orientation.signs 0 box8145_1_gram34_right

private def box8145_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram34_right 0 0 4 5 (62142239410324) false).map Grid.toRows)
private def box8145_1_gram46_left : Option (Grid 12) := box8145_1_gram46_leftRows.map Grid.ofRows
private theorem box8145_1_gram46_left_eq : splitChild? row8145Orientation.signs box8145_1_gram34_right 0 0 4 5 (62142239410324) false = box8145_1_gram46_left := by decide +kernel

private def box8145_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram34_right 0 0 4 5 (62142239410324) true).map Grid.toRows)
private def box8145_1_gram46_right : Option (Grid 12) := box8145_1_gram46_rightRows.map Grid.ofRows
private theorem box8145_1_gram46_right_eq : splitChild? row8145Orientation.signs box8145_1_gram34_right 0 0 4 5 (62142239410324) true = box8145_1_gram46_right := by decide +kernel

private def box8145_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram46_left.bind (run row8145Orientation.signs 5 0x42102154405251425041))).map Grid.toRows)
private def box8145_1_gram47_run0 : Option (Grid 12) := box8145_1_gram47_run0Rows.map Grid.ofRows
private theorem box8145_1_gram47_run0_eq : (box8145_1_gram46_left.bind (run row8145Orientation.signs 5 0x42102154405251425041)) = box8145_1_gram47_run0 := by decide +kernel

private theorem box8145_1_gram47_run : box8145_1_gram46_left.bind (run row8145Orientation.signs 5 0x42102154405251425041) = box8145_1_gram47_run0 :=
  box8145_1_gram47_run0_eq

def box8145_1_gram47 : Tree 12 := .close 5 0x42102154405251425041
private theorem box8145_1_gram47_checked : box8145_1_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram46_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram47_run (by decide +kernel)

private def box8145_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram46_right.bind (run row8145Orientation.signs 19 0x2154514221303210215451422130321021545142213032102154514221303210213032102154))).map Grid.toRows)
private def box8145_1_gram48_run0 : Option (Grid 12) := box8145_1_gram48_run0Rows.map Grid.ofRows
private theorem box8145_1_gram48_run0_eq : (box8145_1_gram46_right.bind (run row8145Orientation.signs 19 0x2154514221303210215451422130321021545142213032102154514221303210213032102154)) = box8145_1_gram48_run0 := by decide +kernel

private theorem box8145_1_gram48_run : box8145_1_gram46_right.bind (run row8145Orientation.signs 19 0x2154514221303210215451422130321021545142213032102154514221303210213032102154) = box8145_1_gram48_run0 :=
  box8145_1_gram48_run0_eq

private def box8145_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram48_run0 0 0 5 6 (62142239410324) false).map Grid.toRows)
private def box8145_1_gram48_left : Option (Grid 12) := box8145_1_gram48_leftRows.map Grid.ofRows
private theorem box8145_1_gram48_left_eq : splitChild? row8145Orientation.signs box8145_1_gram48_run0 0 0 5 6 (62142239410324) false = box8145_1_gram48_left := by decide +kernel

private def box8145_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram48_run0 0 0 5 6 (62142239410324) true).map Grid.toRows)
private def box8145_1_gram48_right : Option (Grid 12) := box8145_1_gram48_rightRows.map Grid.ofRows
private theorem box8145_1_gram48_right_eq : splitChild? row8145Orientation.signs box8145_1_gram48_run0 0 0 5 6 (62142239410324) true = box8145_1_gram48_right := by decide +kernel

private def box8145_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram48_left.bind (run row8145Orientation.signs 16 0x516251422130321021a6a16565a2a152514221303210a2652154514221303210))).map Grid.toRows)
private def box8145_1_gram49_run0 : Option (Grid 12) := box8145_1_gram49_run0Rows.map Grid.ofRows
private theorem box8145_1_gram49_run0_eq : (box8145_1_gram48_left.bind (run row8145Orientation.signs 16 0x516251422130321021a6a16565a2a152514221303210a2652154514221303210)) = box8145_1_gram49_run0 := by decide +kernel

private theorem box8145_1_gram49_run : box8145_1_gram48_left.bind (run row8145Orientation.signs 16 0x516251422130321021a6a16565a2a152514221303210a2652154514221303210) = box8145_1_gram49_run0 :=
  box8145_1_gram49_run0_eq

def box8145_1_gram49 : Tree 12 := .close 16 0x516251422130321021a6a16565a2a152514221303210a2652154514221303210
private theorem box8145_1_gram49_checked : box8145_1_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram49_run (by decide +kernel)

private def box8145_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram48_right.bind (run row8145Orientation.signs 24 0x215451424051213032102154514250422130321021545142213032102154514221303210213032102154514221303210))).map Grid.toRows)
private def box8145_1_gram50_run0 : Option (Grid 12) := box8145_1_gram50_run0Rows.map Grid.ofRows
private theorem box8145_1_gram50_run0_eq : (box8145_1_gram48_right.bind (run row8145Orientation.signs 24 0x215451424051213032102154514250422130321021545142213032102154514221303210213032102154514221303210)) = box8145_1_gram50_run0 := by decide +kernel

private theorem box8145_1_gram50_run : box8145_1_gram48_right.bind (run row8145Orientation.signs 24 0x215451424051213032102154514250422130321021545142213032102154514221303210213032102154514221303210) = box8145_1_gram50_run0 :=
  box8145_1_gram50_run0_eq

private def box8145_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram50_run0 0 0 1 5 (152824280518121) false).map Grid.toRows)
private def box8145_1_gram50_left : Option (Grid 12) := box8145_1_gram50_leftRows.map Grid.ofRows
private theorem box8145_1_gram50_left_eq : splitChild? row8145Orientation.signs box8145_1_gram50_run0 0 0 1 5 (152824280518121) false = box8145_1_gram50_left := by decide +kernel

private def box8145_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram50_run0 0 0 1 5 (152824280518121) true).map Grid.toRows)
private def box8145_1_gram50_right : Option (Grid 12) := box8145_1_gram50_rightRows.map Grid.ofRows
private theorem box8145_1_gram50_right_eq : splitChild? row8145Orientation.signs box8145_1_gram50_run0 0 0 1 5 (152824280518121) true = box8145_1_gram50_right := by decide +kernel

private def box8145_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram50_left.bind (run row8145Orientation.signs 6 0x615265212130321021652154))).map Grid.toRows)
private def box8145_1_gram51_run0 : Option (Grid 12) := box8145_1_gram51_run0Rows.map Grid.ofRows
private theorem box8145_1_gram51_run0_eq : (box8145_1_gram50_left.bind (run row8145Orientation.signs 6 0x615265212130321021652154)) = box8145_1_gram51_run0 := by decide +kernel

private theorem box8145_1_gram51_run : box8145_1_gram50_left.bind (run row8145Orientation.signs 6 0x615265212130321021652154) = box8145_1_gram51_run0 :=
  box8145_1_gram51_run0_eq

def box8145_1_gram51 : Tree 12 := .close 6 0x615265212130321021652154
private theorem box8145_1_gram51_checked : box8145_1_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram51_run (by decide +kernel)

private def box8145_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram50_right.bind (run row8145Orientation.signs 14 0x50615041652121303210215461526052514250424051504121303210))).map Grid.toRows)
private def box8145_1_gram52_run0 : Option (Grid 12) := box8145_1_gram52_run0Rows.map Grid.ofRows
private theorem box8145_1_gram52_run0_eq : (box8145_1_gram50_right.bind (run row8145Orientation.signs 14 0x50615041652121303210215461526052514250424051504121303210)) = box8145_1_gram52_run0 := by decide +kernel

private theorem box8145_1_gram52_run : box8145_1_gram50_right.bind (run row8145Orientation.signs 14 0x50615041652121303210215461526052514250424051504121303210) = box8145_1_gram52_run0 :=
  box8145_1_gram52_run0_eq

def box8145_1_gram52 : Tree 12 := .close 14 0x50615041652121303210215461526052514250424051504121303210
private theorem box8145_1_gram52_checked : box8145_1_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram52_run (by decide +kernel)

def box8145_1_gram50 : Tree 12 := .split 24 0x215451424051213032102154514250422130321021545142213032102154514221303210213032102154514221303210 1 5 (152824280518121) box8145_1_gram51 box8145_1_gram52
private theorem box8145_1_gram50_checked : box8145_1_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram50_run box8145_1_gram50_left_eq box8145_1_gram50_right_eq box8145_1_gram51_checked box8145_1_gram52_checked

def box8145_1_gram48 : Tree 12 := .split 19 0x2154514221303210215451422130321021545142213032102154514221303210213032102154 5 6 (62142239410324) box8145_1_gram49 box8145_1_gram50
private theorem box8145_1_gram48_checked : box8145_1_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram46_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram48_run box8145_1_gram48_left_eq box8145_1_gram48_right_eq box8145_1_gram49_checked box8145_1_gram50_checked

def box8145_1_gram46 : Tree 12 := .split 0 0x0 4 5 (62142239410324) box8145_1_gram47 box8145_1_gram48
private theorem box8145_1_gram46_checked : box8145_1_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram46_run box8145_1_gram46_left_eq box8145_1_gram46_right_eq box8145_1_gram47_checked box8145_1_gram48_checked

def box8145_1_gram34 : Tree 12 := .split 1 0xa265 1 5 (126506814609015) box8145_1_gram35 box8145_1_gram46
private theorem box8145_1_gram34_checked : box8145_1_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram34_run box8145_1_gram34_left_eq box8145_1_gram34_right_eq box8145_1_gram35_checked box8145_1_gram46_checked

private def box8145_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram33_right.bind (run row8145Orientation.signs 1 0xb465))).map Grid.toRows)
private def box8145_1_gram53_run0 : Option (Grid 12) := box8145_1_gram53_run0Rows.map Grid.ofRows
private theorem box8145_1_gram53_run0_eq : (box8145_1_gram33_right.bind (run row8145Orientation.signs 1 0xb465)) = box8145_1_gram53_run0 := by decide +kernel

private theorem box8145_1_gram53_run : box8145_1_gram33_right.bind (run row8145Orientation.signs 1 0xb465) = box8145_1_gram53_run0 :=
  box8145_1_gram53_run0_eq

private def box8145_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram53_run0 0 0 1 5 (126506814609015) false).map Grid.toRows)
private def box8145_1_gram53_left : Option (Grid 12) := box8145_1_gram53_leftRows.map Grid.ofRows
private theorem box8145_1_gram53_left_eq : splitChild? row8145Orientation.signs box8145_1_gram53_run0 0 0 1 5 (126506814609015) false = box8145_1_gram53_left := by decide +kernel

private def box8145_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram53_run0 0 0 1 5 (126506814609015) true).map Grid.toRows)
private def box8145_1_gram53_right : Option (Grid 12) := box8145_1_gram53_rightRows.map Grid.ofRows
private theorem box8145_1_gram53_right_eq : splitChild? row8145Orientation.signs box8145_1_gram53_run0 0 0 1 5 (126506814609015) true = box8145_1_gram53_right := by decide +kernel

private theorem box8145_1_gram54_run : box8145_1_gram53_left.bind (run row8145Orientation.signs 0 0x0) = box8145_1_gram53_left :=
  run_from_zero row8145Orientation.signs 0 box8145_1_gram53_left

private def box8145_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram53_left 0 0 5 6 (157065249771694) false).map Grid.toRows)
private def box8145_1_gram54_left : Option (Grid 12) := box8145_1_gram54_leftRows.map Grid.ofRows
private theorem box8145_1_gram54_left_eq : splitChild? row8145Orientation.signs box8145_1_gram53_left 0 0 5 6 (157065249771694) false = box8145_1_gram54_left := by decide +kernel

private def box8145_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram53_left 0 0 5 6 (157065249771694) true).map Grid.toRows)
private def box8145_1_gram54_right : Option (Grid 12) := box8145_1_gram54_rightRows.map Grid.ofRows
private theorem box8145_1_gram54_right_eq : splitChild? row8145Orientation.signs box8145_1_gram53_left 0 0 5 6 (157065249771694) true = box8145_1_gram54_right := by decide +kernel

private def box8145_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram54_left.bind (run row8145Orientation.signs 10 0x6521213032102165516221303210213032102165))).map Grid.toRows)
private def box8145_1_gram55_run0 : Option (Grid 12) := box8145_1_gram55_run0Rows.map Grid.ofRows
private theorem box8145_1_gram55_run0_eq : (box8145_1_gram54_left.bind (run row8145Orientation.signs 10 0x6521213032102165516221303210213032102165)) = box8145_1_gram55_run0 := by decide +kernel

private theorem box8145_1_gram55_run : box8145_1_gram54_left.bind (run row8145Orientation.signs 10 0x6521213032102165516221303210213032102165) = box8145_1_gram55_run0 :=
  box8145_1_gram55_run0_eq

def box8145_1_gram55 : Tree 12 := .close 10 0x6521213032102165516221303210213032102165
private theorem box8145_1_gram55_checked : box8145_1_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram54_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram55_run (by decide +kernel)

private def box8145_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram54_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_1_gram56_run0 : Option (Grid 12) := box8145_1_gram56_run0Rows.map Grid.ofRows
private theorem box8145_1_gram56_run0_eq : (box8145_1_gram54_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_1_gram56_run0 := by decide +kernel

private theorem box8145_1_gram56_run : box8145_1_gram54_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_1_gram56_run0 :=
  box8145_1_gram56_run0_eq

def box8145_1_gram56 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_1_gram56_checked : box8145_1_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram56_run (by decide +kernel)

def box8145_1_gram54 : Tree 12 := .split 0 0x0 5 6 (157065249771694) box8145_1_gram55 box8145_1_gram56
private theorem box8145_1_gram54_checked : box8145_1_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram53_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram54_run box8145_1_gram54_left_eq box8145_1_gram54_right_eq box8145_1_gram55_checked box8145_1_gram56_checked

private def box8145_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram53_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_1_gram57_run0 : Option (Grid 12) := box8145_1_gram57_run0Rows.map Grid.ofRows
private theorem box8145_1_gram57_run0_eq : (box8145_1_gram53_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_1_gram57_run0 := by decide +kernel

private theorem box8145_1_gram57_run : box8145_1_gram53_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_1_gram57_run0 :=
  box8145_1_gram57_run0_eq

private def box8145_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram57_run0 0 0 5 6 (157065249771694) false).map Grid.toRows)
private def box8145_1_gram57_left : Option (Grid 12) := box8145_1_gram57_leftRows.map Grid.ofRows
private theorem box8145_1_gram57_left_eq : splitChild? row8145Orientation.signs box8145_1_gram57_run0 0 0 5 6 (157065249771694) false = box8145_1_gram57_left := by decide +kernel

private def box8145_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram57_run0 0 0 5 6 (157065249771694) true).map Grid.toRows)
private def box8145_1_gram57_right : Option (Grid 12) := box8145_1_gram57_rightRows.map Grid.ofRows
private theorem box8145_1_gram57_right_eq : splitChild? row8145Orientation.signs box8145_1_gram57_run0 0 0 5 6 (157065249771694) true = box8145_1_gram57_right := by decide +kernel

private def box8145_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram57_left.bind (run row8145Orientation.signs 2 0xa2656052))).map Grid.toRows)
private def box8145_1_gram58_run0 : Option (Grid 12) := box8145_1_gram58_run0Rows.map Grid.ofRows
private theorem box8145_1_gram58_run0_eq : (box8145_1_gram57_left.bind (run row8145Orientation.signs 2 0xa2656052)) = box8145_1_gram58_run0 := by decide +kernel

private theorem box8145_1_gram58_run : box8145_1_gram57_left.bind (run row8145Orientation.signs 2 0xa2656052) = box8145_1_gram58_run0 :=
  box8145_1_gram58_run0_eq

private def box8145_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram58_run0 0 0 4 5 (62142239410324) false).map Grid.toRows)
private def box8145_1_gram58_left : Option (Grid 12) := box8145_1_gram58_leftRows.map Grid.ofRows
private theorem box8145_1_gram58_left_eq : splitChild? row8145Orientation.signs box8145_1_gram58_run0 0 0 4 5 (62142239410324) false = box8145_1_gram58_left := by decide +kernel

private def box8145_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram58_run0 0 0 4 5 (62142239410324) true).map Grid.toRows)
private def box8145_1_gram58_right : Option (Grid 12) := box8145_1_gram58_rightRows.map Grid.ofRows
private theorem box8145_1_gram58_right_eq : splitChild? row8145Orientation.signs box8145_1_gram58_run0 0 0 4 5 (62142239410324) true = box8145_1_gram58_right := by decide +kernel

private def box8145_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram58_left.bind (run row8145Orientation.signs 5 0x42102154405251425041))).map Grid.toRows)
private def box8145_1_gram59_run0 : Option (Grid 12) := box8145_1_gram59_run0Rows.map Grid.ofRows
private theorem box8145_1_gram59_run0_eq : (box8145_1_gram58_left.bind (run row8145Orientation.signs 5 0x42102154405251425041)) = box8145_1_gram59_run0 := by decide +kernel

private theorem box8145_1_gram59_run : box8145_1_gram58_left.bind (run row8145Orientation.signs 5 0x42102154405251425041) = box8145_1_gram59_run0 :=
  box8145_1_gram59_run0_eq

def box8145_1_gram59 : Tree 12 := .close 5 0x42102154405251425041
private theorem box8145_1_gram59_checked : box8145_1_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram58_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram59_run (by decide +kernel)

private def box8145_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram58_right.bind (run row8145Orientation.signs 31 0x438283424361432121306310321021848192824121306320321082a6a2548192824121304310321086b9a4b882a68196b465b86496548654925491542154))).map Grid.toRows)
private def box8145_1_gram60_run0 : Option (Grid 12) := box8145_1_gram60_run0Rows.map Grid.ofRows
private theorem box8145_1_gram60_run0_eq : (box8145_1_gram58_right.bind (run row8145Orientation.signs 31 0x438283424361432121306310321021848192824121306320321082a6a2548192824121304310321086b9a4b882a68196b465b86496548654925491542154)) = box8145_1_gram60_run0 := by decide +kernel

private theorem box8145_1_gram60_run : box8145_1_gram58_right.bind (run row8145Orientation.signs 31 0x438283424361432121306310321021848192824121306320321082a6a2548192824121304310321086b9a4b882a68196b465b86496548654925491542154) = box8145_1_gram60_run0 :=
  box8145_1_gram60_run0_eq

def box8145_1_gram60 : Tree 12 := .close 31 0x438283424361432121306310321021848192824121306320321082a6a2548192824121304310321086b9a4b882a68196b465b86496548654925491542154
private theorem box8145_1_gram60_checked : box8145_1_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram60_run (by decide +kernel)

def box8145_1_gram58 : Tree 12 := .split 2 0xa2656052 4 5 (62142239410324) box8145_1_gram59 box8145_1_gram60
private theorem box8145_1_gram58_checked : box8145_1_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram57_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram58_run box8145_1_gram58_left_eq box8145_1_gram58_right_eq box8145_1_gram59_checked box8145_1_gram60_checked

private def box8145_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram57_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_1_gram61_run0 : Option (Grid 12) := box8145_1_gram61_run0Rows.map Grid.ofRows
private theorem box8145_1_gram61_run0_eq : (box8145_1_gram57_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_1_gram61_run0 := by decide +kernel

private theorem box8145_1_gram61_run : box8145_1_gram57_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_1_gram61_run0 :=
  box8145_1_gram61_run0_eq

def box8145_1_gram61 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_1_gram61_checked : box8145_1_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram57_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram61_run (by decide +kernel)

def box8145_1_gram57 : Tree 12 := .split 1 0x5041 5 6 (157065249771694) box8145_1_gram58 box8145_1_gram61
private theorem box8145_1_gram57_checked : box8145_1_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram53_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram57_run box8145_1_gram57_left_eq box8145_1_gram57_right_eq box8145_1_gram58_checked box8145_1_gram61_checked

def box8145_1_gram53 : Tree 12 := .split 1 0xb465 1 5 (126506814609015) box8145_1_gram54 box8145_1_gram57
private theorem box8145_1_gram53_checked : box8145_1_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram53_run box8145_1_gram53_left_eq box8145_1_gram53_right_eq box8145_1_gram54_checked box8145_1_gram57_checked

def box8145_1_gram33 : Tree 12 := .split 0 0x0 5 6 (109603744591009) box8145_1_gram34 box8145_1_gram53
private theorem box8145_1_gram33_checked : box8145_1_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram33_run box8145_1_gram33_left_eq box8145_1_gram33_right_eq box8145_1_gram34_checked box8145_1_gram53_checked

private def box8145_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram32_right.bind (run row8145Orientation.signs 7 0x854282a686a47264a4524295a254))).map Grid.toRows)
private def box8145_1_gram62_run0 : Option (Grid 12) := box8145_1_gram62_run0Rows.map Grid.ofRows
private theorem box8145_1_gram62_run0_eq : (box8145_1_gram32_right.bind (run row8145Orientation.signs 7 0x854282a686a47264a4524295a254)) = box8145_1_gram62_run0 := by decide +kernel

private theorem box8145_1_gram62_run : box8145_1_gram32_right.bind (run row8145Orientation.signs 7 0x854282a686a47264a4524295a254) = box8145_1_gram62_run0 :=
  box8145_1_gram62_run0_eq

private def box8145_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram62_run0 0 0 1 5 (126506814609015) false).map Grid.toRows)
private def box8145_1_gram62_left : Option (Grid 12) := box8145_1_gram62_leftRows.map Grid.ofRows
private theorem box8145_1_gram62_left_eq : splitChild? row8145Orientation.signs box8145_1_gram62_run0 0 0 1 5 (126506814609015) false = box8145_1_gram62_left := by decide +kernel

private def box8145_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram62_run0 0 0 1 5 (126506814609015) true).map Grid.toRows)
private def box8145_1_gram62_right : Option (Grid 12) := box8145_1_gram62_rightRows.map Grid.ofRows
private theorem box8145_1_gram62_right_eq : splitChild? row8145Orientation.signs box8145_1_gram62_run0 0 0 1 5 (126506814609015) true = box8145_1_gram62_right := by decide +kernel

private def box8145_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram62_left.bind (run row8145Orientation.signs 20 0x21737143743243213210729821848152824121303210218481528241213032102184816582546541))).map Grid.toRows)
private def box8145_1_gram63_run0 : Option (Grid 12) := box8145_1_gram63_run0Rows.map Grid.ofRows
private theorem box8145_1_gram63_run0_eq : (box8145_1_gram62_left.bind (run row8145Orientation.signs 20 0x21737143743243213210729821848152824121303210218481528241213032102184816582546541)) = box8145_1_gram63_run0 := by decide +kernel

private theorem box8145_1_gram63_run : box8145_1_gram62_left.bind (run row8145Orientation.signs 20 0x21737143743243213210729821848152824121303210218481528241213032102184816582546541) = box8145_1_gram63_run0 :=
  box8145_1_gram63_run0_eq

def box8145_1_gram63 : Tree 12 := .close 20 0x21737143743243213210729821848152824121303210218481528241213032102184816582546541
private theorem box8145_1_gram63_checked : box8145_1_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram62_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram63_run (by decide +kernel)

private theorem box8145_1_gram64_run : box8145_1_gram62_right.bind (run row8145Orientation.signs 0 0x0) = box8145_1_gram62_right :=
  run_from_zero row8145Orientation.signs 0 box8145_1_gram62_right

private def box8145_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram62_right 0 0 5 6 (69957433468750) false).map Grid.toRows)
private def box8145_1_gram64_left : Option (Grid 12) := box8145_1_gram64_leftRows.map Grid.ofRows
private theorem box8145_1_gram64_left_eq : splitChild? row8145Orientation.signs box8145_1_gram62_right 0 0 5 6 (69957433468750) false = box8145_1_gram64_left := by decide +kernel

private def box8145_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram62_right 0 0 5 6 (69957433468750) true).map Grid.toRows)
private def box8145_1_gram64_right : Option (Grid 12) := box8145_1_gram64_rightRows.map Grid.ofRows
private theorem box8145_1_gram64_right_eq : splitChild? row8145Orientation.signs box8145_1_gram62_right 0 0 5 6 (69957433468750) true = box8145_1_gram64_right := by decide +kernel

private def box8145_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram64_left.bind (run row8145Orientation.signs 32 0x91549285825465a25492854282a6928586a482545492a452854282a69285a26586a4825465a25492a452854282a69285a26586a4825465a2a452854282a6a26586a465a2a45292a5a265))).map Grid.toRows)
private def box8145_1_gram65_run0 : Option (Grid 12) := box8145_1_gram65_run0Rows.map Grid.ofRows
private theorem box8145_1_gram65_run0_eq : (box8145_1_gram64_left.bind (run row8145Orientation.signs 32 0x91549285825465a25492854282a6928586a482545492a452854282a69285a26586a4825465a25492a452854282a69285a26586a4825465a2a452854282a6a26586a465a2a45292a5a265)) = box8145_1_gram65_run0 := by decide +kernel

private def box8145_1_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram65_run0.bind (run row8145Orientation.signs 5 0x91549285825465a25492))).map Grid.toRows)
private def box8145_1_gram65_run32 : Option (Grid 12) := box8145_1_gram65_run32Rows.map Grid.ofRows
private theorem box8145_1_gram65_run32_eq : (box8145_1_gram65_run0.bind (run row8145Orientation.signs 5 0x91549285825465a25492)) = box8145_1_gram65_run32 := by decide +kernel

private theorem box8145_1_gram65_run : box8145_1_gram64_left.bind (run row8145Orientation.signs 37 0x91549285825465a25492854282a6928586a482545492a452854282a69285a26586a4825465a25492a452854282a69285a26586a4825465a2a452854282a6a26586a465a2a45292a5a265) = box8145_1_gram65_run32 :=
  run_from_eq row8145Orientation.signs 32 5 0x91549285825465a25492854282a6928586a482545492a452854282a69285a26586a4825465a25492a452854282a69285a26586a4825465a2a452854282a6a26586a465a2a45292a5a265 box8145_1_gram65_run0_eq (box8145_1_gram65_run32_eq)

private def box8145_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram65_run32 0 0 1 5 (165516784780697) false).map Grid.toRows)
private def box8145_1_gram65_left : Option (Grid 12) := box8145_1_gram65_leftRows.map Grid.ofRows
private theorem box8145_1_gram65_left_eq : splitChild? row8145Orientation.signs box8145_1_gram65_run32 0 0 1 5 (165516784780697) false = box8145_1_gram65_left := by decide +kernel

private def box8145_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_1_gram65_run32 0 0 1 5 (165516784780697) true).map Grid.toRows)
private def box8145_1_gram65_right : Option (Grid 12) := box8145_1_gram65_rightRows.map Grid.ofRows
private theorem box8145_1_gram65_right_eq : splitChild? row8145Orientation.signs box8145_1_gram65_run32 0 0 1 5 (165516784780697) true = box8145_1_gram65_right := by decide +kernel

private def box8145_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram65_left.bind (run row8145Orientation.signs 17 0xa6828652853282415321213032102184819291522130321021a6a1659154a1525310))).map Grid.toRows)
private def box8145_1_gram66_run0 : Option (Grid 12) := box8145_1_gram66_run0Rows.map Grid.ofRows
private theorem box8145_1_gram66_run0_eq : (box8145_1_gram65_left.bind (run row8145Orientation.signs 17 0xa6828652853282415321213032102184819291522130321021a6a1659154a1525310)) = box8145_1_gram66_run0 := by decide +kernel

private theorem box8145_1_gram66_run : box8145_1_gram65_left.bind (run row8145Orientation.signs 17 0xa6828652853282415321213032102184819291522130321021a6a1659154a1525310) = box8145_1_gram66_run0 :=
  box8145_1_gram66_run0_eq

def box8145_1_gram66 : Tree 12 := .close 17 0xa6828652853282415321213032102184819291522130321021a6a1659154a1525310
private theorem box8145_1_gram66_checked : box8145_1_gram66.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram65_left = true :=
  Tree.checkToFrom_close_eq box8145_1_gram66_run (by decide +kernel)

private def box8145_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram65_right.bind (run row8145Orientation.signs 13 0xa162a1526152213032102184819291529142213032102195a165))).map Grid.toRows)
private def box8145_1_gram67_run0 : Option (Grid 12) := box8145_1_gram67_run0Rows.map Grid.ofRows
private theorem box8145_1_gram67_run0_eq : (box8145_1_gram65_right.bind (run row8145Orientation.signs 13 0xa162a1526152213032102184819291529142213032102195a165)) = box8145_1_gram67_run0 := by decide +kernel

private theorem box8145_1_gram67_run : box8145_1_gram65_right.bind (run row8145Orientation.signs 13 0xa162a1526152213032102184819291529142213032102195a165) = box8145_1_gram67_run0 :=
  box8145_1_gram67_run0_eq

def box8145_1_gram67 : Tree 12 := .close 13 0xa162a1526152213032102184819291529142213032102195a165
private theorem box8145_1_gram67_checked : box8145_1_gram67.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram67_run (by decide +kernel)

def box8145_1_gram65 : Tree 12 := .split 37 0x91549285825465a25492854282a6928586a482545492a452854282a69285a26586a4825465a25492a452854282a69285a26586a4825465a2a452854282a6a26586a465a2a45292a5a265 1 5 (165516784780697) box8145_1_gram66 box8145_1_gram67
private theorem box8145_1_gram65_checked : box8145_1_gram65.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box8145_1_gram65_run box8145_1_gram65_left_eq box8145_1_gram65_right_eq box8145_1_gram66_checked box8145_1_gram67_checked

private def box8145_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_1_gram64_right.bind (run row8145Orientation.signs 10 0x31202184819282a692548254915454b9b4658654))).map Grid.toRows)
private def box8145_1_gram68_run0 : Option (Grid 12) := box8145_1_gram68_run0Rows.map Grid.ofRows
private theorem box8145_1_gram68_run0_eq : (box8145_1_gram64_right.bind (run row8145Orientation.signs 10 0x31202184819282a692548254915454b9b4658654)) = box8145_1_gram68_run0 := by decide +kernel

private theorem box8145_1_gram68_run : box8145_1_gram64_right.bind (run row8145Orientation.signs 10 0x31202184819282a692548254915454b9b4658654) = box8145_1_gram68_run0 :=
  box8145_1_gram68_run0_eq

def box8145_1_gram68 : Tree 12 := .close 10 0x31202184819282a692548254915454b9b4658654
private theorem box8145_1_gram68_checked : box8145_1_gram68.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box8145_1_gram68_run (by decide +kernel)

def box8145_1_gram64 : Tree 12 := .split 0 0x0 5 6 (69957433468750) box8145_1_gram65 box8145_1_gram68
private theorem box8145_1_gram64_checked : box8145_1_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram62_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram64_run box8145_1_gram64_left_eq box8145_1_gram64_right_eq box8145_1_gram65_checked box8145_1_gram68_checked

def box8145_1_gram62 : Tree 12 := .split 7 0x854282a686a47264a4524295a254 1 5 (126506814609015) box8145_1_gram63 box8145_1_gram64
private theorem box8145_1_gram62_checked : box8145_1_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram62_run box8145_1_gram62_left_eq box8145_1_gram62_right_eq box8145_1_gram63_checked box8145_1_gram64_checked

def box8145_1_gram32 : Tree 12 := .split 2 0x85b9b5a9 4 5 (109603744591009) box8145_1_gram33 box8145_1_gram62
theorem box8145_1_gram32_checked : box8145_1_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_1_gram32_run box8145_1_gram32_left_eq box8145_1_gram32_right_eq box8145_1_gram33_checked box8145_1_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
