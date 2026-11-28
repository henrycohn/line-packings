module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box08.Bounds

/-! # Gram checks for row 29675 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram2_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_8_gram34_run0 : Option (Grid 12) := box29675_8_gram34_run0Rows.map Grid.ofRows
private theorem box29675_8_gram34_run0_eq : (box29675_8_gram2_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_8_gram34_run0 := by decide +kernel

private theorem box29675_8_gram34_run : box29675_8_gram2_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_8_gram34_run0 :=
  box29675_8_gram34_run0_eq

private def box29675_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram34_run0 0 0 1 8 (-68451477373796) false).map Grid.toRows)
private def box29675_8_gram34_left : Option (Grid 12) := box29675_8_gram34_leftRows.map Grid.ofRows
private theorem box29675_8_gram34_left_eq : splitChild? row29675Orientation.signs box29675_8_gram34_run0 0 0 1 8 (-68451477373796) false = box29675_8_gram34_left := by decide +kernel

private def box29675_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram34_run0 0 0 1 8 (-68451477373796) true).map Grid.toRows)
private def box29675_8_gram34_right : Option (Grid 12) := box29675_8_gram34_rightRows.map Grid.ofRows
private theorem box29675_8_gram34_right_eq : splitChild? row29675Orientation.signs box29675_8_gram34_run0 0 0 1 8 (-68451477373796) true = box29675_8_gram34_right := by decide +kernel

private def box29675_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram34_left.bind (run row29675Orientation.signs 6 0xa541a1747184b89154819081))).map Grid.toRows)
private def box29675_8_gram35_run0 : Option (Grid 12) := box29675_8_gram35_run0Rows.map Grid.ofRows
private theorem box29675_8_gram35_run0_eq : (box29675_8_gram34_left.bind (run row29675Orientation.signs 6 0xa541a1747184b89154819081)) = box29675_8_gram35_run0 := by decide +kernel

private theorem box29675_8_gram35_run : box29675_8_gram34_left.bind (run row29675Orientation.signs 6 0xa541a1747184b89154819081) = box29675_8_gram35_run0 :=
  box29675_8_gram35_run0_eq

private def box29675_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram35_run0 0 0 0 8 (159901880060471) false).map Grid.toRows)
private def box29675_8_gram35_left : Option (Grid 12) := box29675_8_gram35_leftRows.map Grid.ofRows
private theorem box29675_8_gram35_left_eq : splitChild? row29675Orientation.signs box29675_8_gram35_run0 0 0 0 8 (159901880060471) false = box29675_8_gram35_left := by decide +kernel

private def box29675_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram35_run0 0 0 0 8 (159901880060471) true).map Grid.toRows)
private def box29675_8_gram35_right : Option (Grid 12) := box29675_8_gram35_rightRows.map Grid.ofRows
private theorem box29675_8_gram35_right_eq : splitChild? row29675Orientation.signs box29675_8_gram35_run0 0 0 0 8 (159901880060471) true = box29675_8_gram35_right := by decide +kernel

private theorem box29675_8_gram36_run : box29675_8_gram35_left.bind (run row29675Orientation.signs 0 0x0) = box29675_8_gram35_left :=
  run_from_zero row29675Orientation.signs 0 box29675_8_gram35_left

private def box29675_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram35_left 0 0 1 8 (-91561698861648) false).map Grid.toRows)
private def box29675_8_gram36_left : Option (Grid 12) := box29675_8_gram36_leftRows.map Grid.ofRows
private theorem box29675_8_gram36_left_eq : splitChild? row29675Orientation.signs box29675_8_gram35_left 0 0 1 8 (-91561698861648) false = box29675_8_gram36_left := by decide +kernel

private def box29675_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram35_left 0 0 1 8 (-91561698861648) true).map Grid.toRows)
private def box29675_8_gram36_right : Option (Grid 12) := box29675_8_gram36_rightRows.map Grid.ofRows
private theorem box29675_8_gram36_right_eq : splitChild? row29675Orientation.signs box29675_8_gram35_left 0 0 1 8 (-91561698861648) true = box29675_8_gram36_right := by decide +kernel

private def box29675_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram36_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_8_gram37_run0 : Option (Grid 12) := box29675_8_gram37_run0Rows.map Grid.ofRows
private theorem box29675_8_gram37_run0_eq : (box29675_8_gram36_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_8_gram37_run0 := by decide +kernel

private theorem box29675_8_gram37_run : box29675_8_gram36_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_8_gram37_run0 :=
  box29675_8_gram37_run0_eq

def box29675_8_gram37 : Tree 12 := .close 1 0x8210
private theorem box29675_8_gram37_checked : box29675_8_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram37_run (by decide +kernel)

private def box29675_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram36_right.bind (run row29675Orientation.signs 2 0x95415481))).map Grid.toRows)
private def box29675_8_gram38_run0 : Option (Grid 12) := box29675_8_gram38_run0Rows.map Grid.ofRows
private theorem box29675_8_gram38_run0_eq : (box29675_8_gram36_right.bind (run row29675Orientation.signs 2 0x95415481)) = box29675_8_gram38_run0 := by decide +kernel

private theorem box29675_8_gram38_run : box29675_8_gram36_right.bind (run row29675Orientation.signs 2 0x95415481) = box29675_8_gram38_run0 :=
  box29675_8_gram38_run0_eq

private def box29675_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram38_run0 0 0 0 8 (137684445737168) false).map Grid.toRows)
private def box29675_8_gram38_left : Option (Grid 12) := box29675_8_gram38_leftRows.map Grid.ofRows
private theorem box29675_8_gram38_left_eq : splitChild? row29675Orientation.signs box29675_8_gram38_run0 0 0 0 8 (137684445737168) false = box29675_8_gram38_left := by decide +kernel

private def box29675_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram38_run0 0 0 0 8 (137684445737168) true).map Grid.toRows)
private def box29675_8_gram38_right : Option (Grid 12) := box29675_8_gram38_rightRows.map Grid.ofRows
private theorem box29675_8_gram38_right_eq : splitChild? row29675Orientation.signs box29675_8_gram38_run0 0 0 0 8 (137684445737168) true = box29675_8_gram38_right := by decide +kernel

private theorem box29675_8_gram39_run : box29675_8_gram38_left.bind (run row29675Orientation.signs 0 0x0) = box29675_8_gram38_left :=
  run_from_zero row29675Orientation.signs 0 box29675_8_gram38_left

private def box29675_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram38_left 0 0 1 8 (-80006588117722) false).map Grid.toRows)
private def box29675_8_gram39_left : Option (Grid 12) := box29675_8_gram39_leftRows.map Grid.ofRows
private theorem box29675_8_gram39_left_eq : splitChild? row29675Orientation.signs box29675_8_gram38_left 0 0 1 8 (-80006588117722) false = box29675_8_gram39_left := by decide +kernel

private def box29675_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram38_left 0 0 1 8 (-80006588117722) true).map Grid.toRows)
private def box29675_8_gram39_right : Option (Grid 12) := box29675_8_gram39_rightRows.map Grid.ofRows
private theorem box29675_8_gram39_right_eq : splitChild? row29675Orientation.signs box29675_8_gram38_left 0 0 1 8 (-80006588117722) true = box29675_8_gram39_right := by decide +kernel

private def box29675_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram39_left.bind (run row29675Orientation.signs 6 0x4350b485b185b89190815081))).map Grid.toRows)
private def box29675_8_gram40_run0 : Option (Grid 12) := box29675_8_gram40_run0Rows.map Grid.ofRows
private theorem box29675_8_gram40_run0_eq : (box29675_8_gram39_left.bind (run row29675Orientation.signs 6 0x4350b485b185b89190815081)) = box29675_8_gram40_run0 := by decide +kernel

private theorem box29675_8_gram40_run : box29675_8_gram39_left.bind (run row29675Orientation.signs 6 0x4350b485b185b89190815081) = box29675_8_gram40_run0 :=
  box29675_8_gram40_run0_eq

private def box29675_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram40_run0 0 0 0 8 (126575728575517) false).map Grid.toRows)
private def box29675_8_gram40_left : Option (Grid 12) := box29675_8_gram40_leftRows.map Grid.ofRows
private theorem box29675_8_gram40_left_eq : splitChild? row29675Orientation.signs box29675_8_gram40_run0 0 0 0 8 (126575728575517) false = box29675_8_gram40_left := by decide +kernel

private def box29675_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram40_run0 0 0 0 8 (126575728575517) true).map Grid.toRows)
private def box29675_8_gram40_right : Option (Grid 12) := box29675_8_gram40_rightRows.map Grid.ofRows
private theorem box29675_8_gram40_right_eq : splitChild? row29675Orientation.signs box29675_8_gram40_run0 0 0 0 8 (126575728575517) true = box29675_8_gram40_right := by decide +kernel

private def box29675_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram40_left.bind (run row29675Orientation.signs 19 0x6187718476814280a470ba408740b094423140316180618321836082a5326532438132808310))).map Grid.toRows)
private def box29675_8_gram41_run0 : Option (Grid 12) := box29675_8_gram41_run0Rows.map Grid.ofRows
private theorem box29675_8_gram41_run0_eq : (box29675_8_gram40_left.bind (run row29675Orientation.signs 19 0x6187718476814280a470ba408740b094423140316180618321836082a5326532438132808310)) = box29675_8_gram41_run0 := by decide +kernel

private theorem box29675_8_gram41_run : box29675_8_gram40_left.bind (run row29675Orientation.signs 19 0x6187718476814280a470ba408740b094423140316180618321836082a5326532438132808310) = box29675_8_gram41_run0 :=
  box29675_8_gram41_run0_eq

private def box29675_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram41_run0 0 0 1 8 (-85784143489685) false).map Grid.toRows)
private def box29675_8_gram41_left : Option (Grid 12) := box29675_8_gram41_leftRows.map Grid.ofRows
private theorem box29675_8_gram41_left_eq : splitChild? row29675Orientation.signs box29675_8_gram41_run0 0 0 1 8 (-85784143489685) false = box29675_8_gram41_left := by decide +kernel

private def box29675_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram41_run0 0 0 1 8 (-85784143489685) true).map Grid.toRows)
private def box29675_8_gram41_right : Option (Grid 12) := box29675_8_gram41_rightRows.map Grid.ofRows
private theorem box29675_8_gram41_right_eq : splitChild? row29675Orientation.signs box29675_8_gram41_run0 0 0 1 8 (-85784143489685) true = box29675_8_gram41_right := by decide +kernel

private def box29675_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram41_left.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075ba6465726472b052b78176816481504142314031b4a0ba40a5407540b7a6b485b185b094718461845283618364726432b8917681548153814381908150814081b851423121808310))).map Grid.toRows)
private def box29675_8_gram42_run0 : Option (Grid 12) := box29675_8_gram42_run0Rows.map Grid.ofRows
private theorem box29675_8_gram42_run0_eq : (box29675_8_gram41_left.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075ba6465726472b052b78176816481504142314031b4a0ba40a5407540b7a6b485b185b094718461845283618364726432b8917681548153814381908150814081b851423121808310)) = box29675_8_gram42_run0 := by decide +kernel

private def box29675_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram42_run0.bind (run row29675Orientation.signs 8 0x50a7a5b6a0b5b075ba6465726472b052))).map Grid.toRows)
private def box29675_8_gram42_run32 : Option (Grid 12) := box29675_8_gram42_run32Rows.map Grid.ofRows
private theorem box29675_8_gram42_run32_eq : (box29675_8_gram42_run0.bind (run row29675Orientation.signs 8 0x50a7a5b6a0b5b075ba6465726472b052)) = box29675_8_gram42_run32 := by decide +kernel

private theorem box29675_8_gram42_run : box29675_8_gram41_left.bind (run row29675Orientation.signs 40 0x50a7a5b6a0b5b075ba6465726472b052b78176816481504142314031b4a0ba40a5407540b7a6b485b185b094718461845283618364726432b8917681548153814381908150814081b851423121808310) = box29675_8_gram42_run32 :=
  run_from_eq row29675Orientation.signs 32 8 0x50a7a5b6a0b5b075ba6465726472b052b78176816481504142314031b4a0ba40a5407540b7a6b485b185b094718461845283618364726432b8917681548153814381908150814081b851423121808310 box29675_8_gram42_run0_eq (box29675_8_gram42_run32_eq)

def box29675_8_gram42 : Tree 12 := .close 40 0x50a7a5b6a0b5b075ba6465726472b052b78176816481504142314031b4a0ba40a5407540b7a6b485b185b094718461845283618364726432b8917681548153814381908150814081b851423121808310
private theorem box29675_8_gram42_checked : box29675_8_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram42_run (by decide +kernel)

private def box29675_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram41_right.bind (run row29675Orientation.signs 32 0xb452b281b8414231b4a052b621b6b275b175b075b09461846572768175a0b470b750b740a540754064a7a5b6b7a67184618465726472b0526432b78176815031b4a04280a470a4508740a5b6b7a6b09452836572b0527681534150414031ba40b485758471849481548143815081))).map Grid.toRows)
private def box29675_8_gram43_run0 : Option (Grid 12) := box29675_8_gram43_run0Rows.map Grid.ofRows
private theorem box29675_8_gram43_run0_eq : (box29675_8_gram41_right.bind (run row29675Orientation.signs 32 0xb452b281b8414231b4a052b621b6b275b175b075b09461846572768175a0b470b750b740a540754064a7a5b6b7a67184618465726472b0526432b78176815031b4a04280a470a4508740a5b6b7a6b09452836572b0527681534150414031ba40b485758471849481548143815081)) = box29675_8_gram43_run0 := by decide +kernel

private def box29675_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram43_run0.bind (run row29675Orientation.signs 23 0xb452b281b8414231b4a052b621b6b275b175b075b09461846572768175a0b470b750b740a540754064a7a5b6b7a6))).map Grid.toRows)
private def box29675_8_gram43_run32 : Option (Grid 12) := box29675_8_gram43_run32Rows.map Grid.ofRows
private theorem box29675_8_gram43_run32_eq : (box29675_8_gram43_run0.bind (run row29675Orientation.signs 23 0xb452b281b8414231b4a052b621b6b275b175b075b09461846572768175a0b470b750b740a540754064a7a5b6b7a6)) = box29675_8_gram43_run32 := by decide +kernel

private theorem box29675_8_gram43_run : box29675_8_gram41_right.bind (run row29675Orientation.signs 55 0xb452b281b8414231b4a052b621b6b275b175b075b09461846572768175a0b470b750b740a540754064a7a5b6b7a67184618465726472b0526432b78176815031b4a04280a470a4508740a5b6b7a6b09452836572b0527681534150414031ba40b485758471849481548143815081) = box29675_8_gram43_run32 :=
  run_from_eq row29675Orientation.signs 32 23 0xb452b281b8414231b4a052b621b6b275b175b075b09461846572768175a0b470b750b740a540754064a7a5b6b7a67184618465726472b0526432b78176815031b4a04280a470a4508740a5b6b7a6b09452836572b0527681534150414031ba40b485758471849481548143815081 box29675_8_gram43_run0_eq (box29675_8_gram43_run32_eq)

def box29675_8_gram43 : Tree 12 := .close 55 0xb452b281b8414231b4a052b621b6b275b175b075b09461846572768175a0b470b750b740a540754064a7a5b6b7a67184618465726472b0526432b78176815031b4a04280a470a4508740a5b6b7a6b09452836572b0527681534150414031ba40b485758471849481548143815081
private theorem box29675_8_gram43_checked : box29675_8_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram43_run (by decide +kernel)

def box29675_8_gram41 : Tree 12 := .split 19 0x6187718476814280a470ba408740b094423140316180618321836082a5326532438132808310 1 8 (-85784143489685) box29675_8_gram42 box29675_8_gram43
private theorem box29675_8_gram41_checked : box29675_8_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram41_run box29675_8_gram41_left_eq box29675_8_gram41_right_eq box29675_8_gram42_checked box29675_8_gram43_checked

private def box29675_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram40_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_8_gram44_run0 : Option (Grid 12) := box29675_8_gram44_run0Rows.map Grid.ofRows
private theorem box29675_8_gram44_run0_eq : (box29675_8_gram40_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_8_gram44_run0 := by decide +kernel

private theorem box29675_8_gram44_run : box29675_8_gram40_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_8_gram44_run0 :=
  box29675_8_gram44_run0_eq

def box29675_8_gram44 : Tree 12 := .close 1 0x8210
private theorem box29675_8_gram44_checked : box29675_8_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram44_run (by decide +kernel)

def box29675_8_gram40 : Tree 12 := .split 6 0x4350b485b185b89190815081 0 8 (126575728575517) box29675_8_gram41 box29675_8_gram44
private theorem box29675_8_gram40_checked : box29675_8_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram40_run box29675_8_gram40_left_eq box29675_8_gram40_right_eq box29675_8_gram41_checked box29675_8_gram44_checked

private def box29675_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram39_right.bind (run row29675Orientation.signs 6 0xa47053414031435043815081))).map Grid.toRows)
private def box29675_8_gram45_run0 : Option (Grid 12) := box29675_8_gram45_run0Rows.map Grid.ofRows
private theorem box29675_8_gram45_run0_eq : (box29675_8_gram39_right.bind (run row29675Orientation.signs 6 0xa47053414031435043815081)) = box29675_8_gram45_run0 := by decide +kernel

private theorem box29675_8_gram45_run : box29675_8_gram39_right.bind (run row29675Orientation.signs 6 0xa47053414031435043815081) = box29675_8_gram45_run0 :=
  box29675_8_gram45_run0_eq

private def box29675_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram45_run0 0 0 0 8 (126575728575517) false).map Grid.toRows)
private def box29675_8_gram45_left : Option (Grid 12) := box29675_8_gram45_leftRows.map Grid.ofRows
private theorem box29675_8_gram45_left_eq : splitChild? row29675Orientation.signs box29675_8_gram45_run0 0 0 0 8 (126575728575517) false = box29675_8_gram45_left := by decide +kernel

private def box29675_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram45_run0 0 0 0 8 (126575728575517) true).map Grid.toRows)
private def box29675_8_gram45_right : Option (Grid 12) := box29675_8_gram45_rightRows.map Grid.ofRows
private theorem box29675_8_gram45_right_eq : splitChild? row29675Orientation.signs box29675_8_gram45_run0 0 0 0 8 (126575728575517) true = box29675_8_gram45_right := by decide +kernel

private def box29675_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram45_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_8_gram46_run0 : Option (Grid 12) := box29675_8_gram46_run0Rows.map Grid.ofRows
private theorem box29675_8_gram46_run0_eq : (box29675_8_gram45_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_8_gram46_run0 := by decide +kernel

private theorem box29675_8_gram46_run : box29675_8_gram45_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_8_gram46_run0 :=
  box29675_8_gram46_run0_eq

private def box29675_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram46_run0 0 0 1 8 (-74229032745759) false).map Grid.toRows)
private def box29675_8_gram46_left : Option (Grid 12) := box29675_8_gram46_leftRows.map Grid.ofRows
private theorem box29675_8_gram46_left_eq : splitChild? row29675Orientation.signs box29675_8_gram46_run0 0 0 1 8 (-74229032745759) false = box29675_8_gram46_left := by decide +kernel

private def box29675_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram46_run0 0 0 1 8 (-74229032745759) true).map Grid.toRows)
private def box29675_8_gram46_right : Option (Grid 12) := box29675_8_gram46_rightRows.map Grid.ofRows
private theorem box29675_8_gram46_right_eq : splitChild? row29675Orientation.signs box29675_8_gram46_run0 0 0 1 8 (-74229032745759) true = box29675_8_gram46_right := by decide +kernel

private def box29675_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram46_left.bind (run row29675Orientation.signs 14 0xba40a940a4704250b0944031b4857584948154814381908150818310))).map Grid.toRows)
private def box29675_8_gram47_run0 : Option (Grid 12) := box29675_8_gram47_run0Rows.map Grid.ofRows
private theorem box29675_8_gram47_run0_eq : (box29675_8_gram46_left.bind (run row29675Orientation.signs 14 0xba40a940a4704250b0944031b4857584948154814381908150818310)) = box29675_8_gram47_run0 := by decide +kernel

private theorem box29675_8_gram47_run : box29675_8_gram46_left.bind (run row29675Orientation.signs 14 0xba40a940a4704250b0944031b4857584948154814381908150818310) = box29675_8_gram47_run0 :=
  box29675_8_gram47_run0_eq

private def box29675_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram47_run0 0 0 0 8 (121021369994691) false).map Grid.toRows)
private def box29675_8_gram47_left : Option (Grid 12) := box29675_8_gram47_leftRows.map Grid.ofRows
private theorem box29675_8_gram47_left_eq : splitChild? row29675Orientation.signs box29675_8_gram47_run0 0 0 0 8 (121021369994691) false = box29675_8_gram47_left := by decide +kernel

private def box29675_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram47_run0 0 0 0 8 (121021369994691) true).map Grid.toRows)
private def box29675_8_gram47_right : Option (Grid 12) := box29675_8_gram47_rightRows.map Grid.ofRows
private theorem box29675_8_gram47_right_eq : splitChild? row29675Orientation.signs box29675_8_gram47_run0 0 0 0 8 (121021369994691) true = box29675_8_gram47_right := by decide +kernel

private def box29675_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram47_left.bind (run row29675Orientation.signs 32 0x8274875475a37352528175a021808740a5b675842184a09370826572534175a076804280a9408740a5407540a5b6a0939083657265326032438140817680328087408310))).map Grid.toRows)
private def box29675_8_gram48_run0 : Option (Grid 12) := box29675_8_gram48_run0Rows.map Grid.ofRows
private theorem box29675_8_gram48_run0_eq : (box29675_8_gram47_left.bind (run row29675Orientation.signs 32 0x8274875475a37352528175a021808740a5b675842184a09370826572534175a076804280a9408740a5407540a5b6a0939083657265326032438140817680328087408310)) = box29675_8_gram48_run0 := by decide +kernel

private def box29675_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram48_run0.bind (run row29675Orientation.signs 2 0x82748754))).map Grid.toRows)
private def box29675_8_gram48_run32 : Option (Grid 12) := box29675_8_gram48_run32Rows.map Grid.ofRows
private theorem box29675_8_gram48_run32_eq : (box29675_8_gram48_run0.bind (run row29675Orientation.signs 2 0x82748754)) = box29675_8_gram48_run32 := by decide +kernel

private theorem box29675_8_gram48_run : box29675_8_gram47_left.bind (run row29675Orientation.signs 34 0x8274875475a37352528175a021808740a5b675842184a09370826572534175a076804280a9408740a5407540a5b6a0939083657265326032438140817680328087408310) = box29675_8_gram48_run32 :=
  run_from_eq row29675Orientation.signs 32 2 0x8274875475a37352528175a021808740a5b675842184a09370826572534175a076804280a9408740a5407540a5b6a0939083657265326032438140817680328087408310 box29675_8_gram48_run0_eq (box29675_8_gram48_run32_eq)

def box29675_8_gram48 : Tree 12 := .close 34 0x8274875475a37352528175a021808740a5b675842184a09370826572534175a076804280a9408740a5407540a5b6a0939083657265326032438140817680328087408310
private theorem box29675_8_gram48_checked : box29675_8_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram48_run (by decide +kernel)

private def box29675_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram47_right.bind (run row29675Orientation.signs 32 0x21b6b275b175618475a0b75064a7a5b6b7a66572643275a076804280a470a450ba408740a54075406187a5b6b485b185b0946572b89140317680a4708740758461837082b1526532603243819081508132806180218087408310))).map Grid.toRows)
private def box29675_8_gram49_run0 : Option (Grid 12) := box29675_8_gram49_run0Rows.map Grid.ofRows
private theorem box29675_8_gram49_run0_eq : (box29675_8_gram47_right.bind (run row29675Orientation.signs 32 0x21b6b275b175618475a0b75064a7a5b6b7a66572643275a076804280a470a450ba408740a54075406187a5b6b485b185b0946572b89140317680a4708740758461837082b1526532603243819081508132806180218087408310)) = box29675_8_gram49_run0 := by decide +kernel

private def box29675_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram49_run0.bind (run row29675Orientation.signs 13 0x21b6b275b175618475a0b75064a7a5b6b7a66572643275a07680))).map Grid.toRows)
private def box29675_8_gram49_run32 : Option (Grid 12) := box29675_8_gram49_run32Rows.map Grid.ofRows
private theorem box29675_8_gram49_run32_eq : (box29675_8_gram49_run0.bind (run row29675Orientation.signs 13 0x21b6b275b175618475a0b75064a7a5b6b7a66572643275a07680)) = box29675_8_gram49_run32 := by decide +kernel

private theorem box29675_8_gram49_run : box29675_8_gram47_right.bind (run row29675Orientation.signs 45 0x21b6b275b175618475a0b75064a7a5b6b7a66572643275a076804280a470a450ba408740a54075406187a5b6b485b185b0946572b89140317680a4708740758461837082b1526532603243819081508132806180218087408310) = box29675_8_gram49_run32 :=
  run_from_eq row29675Orientation.signs 32 13 0x21b6b275b175618475a0b75064a7a5b6b7a66572643275a076804280a470a450ba408740a54075406187a5b6b485b185b0946572b89140317680a4708740758461837082b1526532603243819081508132806180218087408310 box29675_8_gram49_run0_eq (box29675_8_gram49_run32_eq)

def box29675_8_gram49 : Tree 12 := .close 45 0x21b6b275b175618475a0b75064a7a5b6b7a66572643275a076804280a470a450ba408740a54075406187a5b6b485b185b0946572b89140317680a4708740758461837082b1526532603243819081508132806180218087408310
private theorem box29675_8_gram49_checked : box29675_8_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram49_run (by decide +kernel)

def box29675_8_gram47 : Tree 12 := .split 14 0xba40a940a4704250b0944031b4857584948154814381908150818310 0 8 (121021369994691) box29675_8_gram48 box29675_8_gram49
private theorem box29675_8_gram47_checked : box29675_8_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram47_run box29675_8_gram47_left_eq box29675_8_gram47_right_eq box29675_8_gram48_checked box29675_8_gram49_checked

private def box29675_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram46_right.bind (run row29675Orientation.signs 32 0x95b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a450a5b676a265729781a2757584718497a3a9817350ba40a8408740a5b67584a893a1437082657253417680a280a4704350ba40a940a8408740b094a8534081534140314350a540b485758465329581948154814381508132808310))).map Grid.toRows)
private def box29675_8_gram50_run0 : Option (Grid 12) := box29675_8_gram50_run0Rows.map Grid.ofRows
private theorem box29675_8_gram50_run0_eq : (box29675_8_gram46_right.bind (run row29675Orientation.signs 32 0x95b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a450a5b676a265729781a2757584718497a3a9817350ba40a8408740a5b67584a893a1437082657253417680a280a4704350ba40a940a8408740b094a8534081534140314350a540b485758465329581948154814381508132808310)) = box29675_8_gram50_run0 := by decide +kernel

private def box29675_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram50_run0.bind (run row29675Orientation.signs 26 0x95b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a450a5b676a265729781a2757584718497a3a9817350ba40a8408740))).map Grid.toRows)
private def box29675_8_gram50_run32 : Option (Grid 12) := box29675_8_gram50_run32Rows.map Grid.ofRows
private theorem box29675_8_gram50_run32_eq : (box29675_8_gram50_run0.bind (run row29675Orientation.signs 26 0x95b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a450a5b676a265729781a2757584718497a3a9817350ba40a8408740)) = box29675_8_gram50_run32 := by decide +kernel

private theorem box29675_8_gram50_run : box29675_8_gram46_right.bind (run row29675Orientation.signs 58 0x95b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a450a5b676a265729781a2757584718497a3a9817350ba40a8408740a5b67584a893a1437082657253417680a280a4704350ba40a940a8408740b094a8534081534140314350a540b485758465329581948154814381508132808310) = box29675_8_gram50_run32 :=
  run_from_eq row29675Orientation.signs 32 26 0x95b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a450a5b676a265729781a2757584718497a3a9817350ba40a8408740a5b67584a893a1437082657253417680a280a4704350ba40a940a8408740b094a8534081534140314350a540b485758465329581948154814381508132808310 box29675_8_gram50_run0_eq (box29675_8_gram50_run32_eq)

def box29675_8_gram50 : Tree 12 := .close 58 0x95b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a450a5b676a265729781a2757584718497a3a9817350ba40a8408740a5b67584a893a1437082657253417680a280a4704350ba40a940a8408740b094a8534081534140314350a540b485758465329581948154814381508132808310
private theorem box29675_8_gram50_checked : box29675_8_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram50_run (by decide +kernel)

def box29675_8_gram46 : Tree 12 := .split 1 0x6082 1 8 (-74229032745759) box29675_8_gram47 box29675_8_gram50
private theorem box29675_8_gram46_checked : box29675_8_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram46_run box29675_8_gram46_left_eq box29675_8_gram46_right_eq box29675_8_gram47_checked box29675_8_gram50_checked

private def box29675_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram45_right.bind (run row29675Orientation.signs 8 0x40317082653243819081328087408310))).map Grid.toRows)
private def box29675_8_gram51_run0 : Option (Grid 12) := box29675_8_gram51_run0Rows.map Grid.ofRows
private theorem box29675_8_gram51_run0_eq : (box29675_8_gram45_right.bind (run row29675Orientation.signs 8 0x40317082653243819081328087408310)) = box29675_8_gram51_run0 := by decide +kernel

private theorem box29675_8_gram51_run : box29675_8_gram45_right.bind (run row29675Orientation.signs 8 0x40317082653243819081328087408310) = box29675_8_gram51_run0 :=
  box29675_8_gram51_run0_eq

private def box29675_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram51_run0 0 0 1 8 (-74229032745759) false).map Grid.toRows)
private def box29675_8_gram51_left : Option (Grid 12) := box29675_8_gram51_leftRows.map Grid.ofRows
private theorem box29675_8_gram51_left_eq : splitChild? row29675Orientation.signs box29675_8_gram51_run0 0 0 1 8 (-74229032745759) false = box29675_8_gram51_left := by decide +kernel

private def box29675_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram51_run0 0 0 1 8 (-74229032745759) true).map Grid.toRows)
private def box29675_8_gram51_right : Option (Grid 12) := box29675_8_gram51_rightRows.map Grid.ofRows
private theorem box29675_8_gram51_right_eq : splitChild? row29675Orientation.signs box29675_8_gram51_run0 0 0 1 8 (-74229032745759) true = box29675_8_gram51_right := by decide +kernel

private def box29675_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram51_left.bind (run row29675Orientation.signs 30 0xa0b5b075a075b094708275a0a57087407540a5b6b7a66572b052763240317350ba407540b485b09452836532b8915481538143819081508132808310))).map Grid.toRows)
private def box29675_8_gram52_run0 : Option (Grid 12) := box29675_8_gram52_run0Rows.map Grid.ofRows
private theorem box29675_8_gram52_run0_eq : (box29675_8_gram51_left.bind (run row29675Orientation.signs 30 0xa0b5b075a075b094708275a0a57087407540a5b6b7a66572b052763240317350ba407540b485b09452836532b8915481538143819081508132808310)) = box29675_8_gram52_run0 := by decide +kernel

private theorem box29675_8_gram52_run : box29675_8_gram51_left.bind (run row29675Orientation.signs 30 0xa0b5b075a075b094708275a0a57087407540a5b6b7a66572b052763240317350ba407540b485b09452836532b8915481538143819081508132808310) = box29675_8_gram52_run0 :=
  box29675_8_gram52_run0_eq

def box29675_8_gram52 : Tree 12 := .close 30 0xa0b5b075a075b094708275a0a57087407540a5b6b7a66572b052763240317350ba407540b485b09452836532b8915481538143819081508132808310
private theorem box29675_8_gram52_checked : box29675_8_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram52_run (by decide +kernel)

private def box29675_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram51_right.bind (run row29675Orientation.signs 25 0x52b6b2756572b750b7a676a2a275a253ba40a540a5b665727632a4707350ba407540b09453414031b4857584548143815081))).map Grid.toRows)
private def box29675_8_gram53_run0 : Option (Grid 12) := box29675_8_gram53_run0Rows.map Grid.ofRows
private theorem box29675_8_gram53_run0_eq : (box29675_8_gram51_right.bind (run row29675Orientation.signs 25 0x52b6b2756572b750b7a676a2a275a253ba40a540a5b665727632a4707350ba407540b09453414031b4857584548143815081)) = box29675_8_gram53_run0 := by decide +kernel

private theorem box29675_8_gram53_run : box29675_8_gram51_right.bind (run row29675Orientation.signs 25 0x52b6b2756572b750b7a676a2a275a253ba40a540a5b665727632a4707350ba407540b09453414031b4857584548143815081) = box29675_8_gram53_run0 :=
  box29675_8_gram53_run0_eq

def box29675_8_gram53 : Tree 12 := .close 25 0x52b6b2756572b750b7a676a2a275a253ba40a540a5b665727632a4707350ba407540b09453414031b4857584548143815081
private theorem box29675_8_gram53_checked : box29675_8_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram53_run (by decide +kernel)

def box29675_8_gram51 : Tree 12 := .split 8 0x40317082653243819081328087408310 1 8 (-74229032745759) box29675_8_gram52 box29675_8_gram53
private theorem box29675_8_gram51_checked : box29675_8_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram51_run box29675_8_gram51_left_eq box29675_8_gram51_right_eq box29675_8_gram52_checked box29675_8_gram53_checked

def box29675_8_gram45 : Tree 12 := .split 6 0xa47053414031435043815081 0 8 (126575728575517) box29675_8_gram46 box29675_8_gram51
private theorem box29675_8_gram45_checked : box29675_8_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram45_run box29675_8_gram45_left_eq box29675_8_gram45_right_eq box29675_8_gram46_checked box29675_8_gram51_checked

def box29675_8_gram39 : Tree 12 := .split 0 0x0 1 8 (-80006588117722) box29675_8_gram40 box29675_8_gram45
private theorem box29675_8_gram39_checked : box29675_8_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram39_run box29675_8_gram39_left_eq box29675_8_gram39_right_eq box29675_8_gram40_checked box29675_8_gram45_checked

private def box29675_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram38_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_8_gram54_run0 : Option (Grid 12) := box29675_8_gram54_run0Rows.map Grid.ofRows
private theorem box29675_8_gram54_run0_eq : (box29675_8_gram38_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_8_gram54_run0 := by decide +kernel

private theorem box29675_8_gram54_run : box29675_8_gram38_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_8_gram54_run0 :=
  box29675_8_gram54_run0_eq

def box29675_8_gram54 : Tree 12 := .close 1 0x8210
private theorem box29675_8_gram54_checked : box29675_8_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram54_run (by decide +kernel)

def box29675_8_gram38 : Tree 12 := .split 2 0x95415481 0 8 (137684445737168) box29675_8_gram39 box29675_8_gram54
private theorem box29675_8_gram38_checked : box29675_8_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram38_run box29675_8_gram38_left_eq box29675_8_gram38_right_eq box29675_8_gram39_checked box29675_8_gram54_checked

def box29675_8_gram36 : Tree 12 := .split 0 0x0 1 8 (-91561698861648) box29675_8_gram37 box29675_8_gram38
private theorem box29675_8_gram36_checked : box29675_8_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram36_run box29675_8_gram36_left_eq box29675_8_gram36_right_eq box29675_8_gram37_checked box29675_8_gram38_checked

private def box29675_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram35_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_8_gram55_run0 : Option (Grid 12) := box29675_8_gram55_run0Rows.map Grid.ofRows
private theorem box29675_8_gram55_run0_eq : (box29675_8_gram35_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_8_gram55_run0 := by decide +kernel

private theorem box29675_8_gram55_run : box29675_8_gram35_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_8_gram55_run0 :=
  box29675_8_gram55_run0_eq

def box29675_8_gram55 : Tree 12 := .close 1 0x8210
private theorem box29675_8_gram55_checked : box29675_8_gram55.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram55_run (by decide +kernel)

def box29675_8_gram35 : Tree 12 := .split 6 0xa541a1747184b89154819081 0 8 (159901880060471) box29675_8_gram36 box29675_8_gram55
private theorem box29675_8_gram35_checked : box29675_8_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram35_run box29675_8_gram35_left_eq box29675_8_gram35_right_eq box29675_8_gram36_checked box29675_8_gram55_checked

private def box29675_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram34_right.bind (run row29675Orientation.signs 7 0x8154548181545481954181545481))).map Grid.toRows)
private def box29675_8_gram56_run0 : Option (Grid 12) := box29675_8_gram56_run0Rows.map Grid.ofRows
private theorem box29675_8_gram56_run0_eq : (box29675_8_gram34_right.bind (run row29675Orientation.signs 7 0x8154548181545481954181545481)) = box29675_8_gram56_run0 := by decide +kernel

private theorem box29675_8_gram56_run : box29675_8_gram34_right.bind (run row29675Orientation.signs 7 0x8154548181545481954181545481) = box29675_8_gram56_run0 :=
  box29675_8_gram56_run0_eq

private def box29675_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram56_run0 0 0 0 8 (140009619828096) false).map Grid.toRows)
private def box29675_8_gram56_left : Option (Grid 12) := box29675_8_gram56_leftRows.map Grid.ofRows
private theorem box29675_8_gram56_left_eq : splitChild? row29675Orientation.signs box29675_8_gram56_run0 0 0 0 8 (140009619828096) false = box29675_8_gram56_left := by decide +kernel

private def box29675_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram56_run0 0 0 0 8 (140009619828096) true).map Grid.toRows)
private def box29675_8_gram56_right : Option (Grid 12) := box29675_8_gram56_rightRows.map Grid.ofRows
private theorem box29675_8_gram56_right_eq : splitChild? row29675Orientation.signs box29675_8_gram56_run0 0 0 0 8 (140009619828096) true = box29675_8_gram56_right := by decide +kernel

private def box29675_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram56_left.bind (run row29675Orientation.signs 32 0x908150814031a4704350b485b0947584b7548154b89194815481534140314350b895b48575848154b891958154818154548143819081508181545481815460825481))).map Grid.toRows)
private def box29675_8_gram57_run0 : Option (Grid 12) := box29675_8_gram57_run0Rows.map Grid.ofRows
private theorem box29675_8_gram57_run0_eq : (box29675_8_gram56_left.bind (run row29675Orientation.signs 32 0x908150814031a4704350b485b0947584b7548154b89194815481534140314350b895b48575848154b891958154818154548143819081508181545481815460825481)) = box29675_8_gram57_run0 := by decide +kernel

private def box29675_8_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram57_run0.bind (run row29675Orientation.signs 1 0x9081))).map Grid.toRows)
private def box29675_8_gram57_run32 : Option (Grid 12) := box29675_8_gram57_run32Rows.map Grid.ofRows
private theorem box29675_8_gram57_run32_eq : (box29675_8_gram57_run0.bind (run row29675Orientation.signs 1 0x9081)) = box29675_8_gram57_run32 := by decide +kernel

private theorem box29675_8_gram57_run : box29675_8_gram56_left.bind (run row29675Orientation.signs 33 0x908150814031a4704350b485b0947584b7548154b89194815481534140314350b895b48575848154b891958154818154548143819081508181545481815460825481) = box29675_8_gram57_run32 :=
  run_from_eq row29675Orientation.signs 32 1 0x908150814031a4704350b485b0947584b7548154b89194815481534140314350b895b48575848154b891958154818154548143819081508181545481815460825481 box29675_8_gram57_run0_eq (box29675_8_gram57_run32_eq)

private def box29675_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram57_run32 0 0 0 8 (127738315620981) false).map Grid.toRows)
private def box29675_8_gram57_left : Option (Grid 12) := box29675_8_gram57_leftRows.map Grid.ofRows
private theorem box29675_8_gram57_left_eq : splitChild? row29675Orientation.signs box29675_8_gram57_run32 0 0 0 8 (127738315620981) false = box29675_8_gram57_left := by decide +kernel

private def box29675_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram57_run32 0 0 0 8 (127738315620981) true).map Grid.toRows)
private def box29675_8_gram57_right : Option (Grid 12) := box29675_8_gram57_rightRows.map Grid.ofRows
private theorem box29675_8_gram57_right_eq : splitChild? row29675Orientation.signs box29675_8_gram57_run32 0 0 0 8 (127738315620981) true = box29675_8_gram57_right := by decide +kernel

private def box29675_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram57_left.bind (run row29675Orientation.signs 26 0x50b7b7a6b0a4b094a0937681b470a470b750b450a94087407540b7a66185b0947184508461839083657240817680ba4087408310))).map Grid.toRows)
private def box29675_8_gram58_run0 : Option (Grid 12) := box29675_8_gram58_run0Rows.map Grid.ofRows
private theorem box29675_8_gram58_run0_eq : (box29675_8_gram57_left.bind (run row29675Orientation.signs 26 0x50b7b7a6b0a4b094a0937681b470a470b750b450a94087407540b7a66185b0947184508461839083657240817680ba4087408310)) = box29675_8_gram58_run0 := by decide +kernel

private theorem box29675_8_gram58_run : box29675_8_gram57_left.bind (run row29675Orientation.signs 26 0x50b7b7a6b0a4b094a0937681b470a470b750b450a94087407540b7a66185b0947184508461839083657240817680ba4087408310) = box29675_8_gram58_run0 :=
  box29675_8_gram58_run0_eq

def box29675_8_gram58 : Tree 12 := .close 26 0x50b7b7a6b0a4b094a0937681b470a470b750b450a94087407540b7a66185b0947184508461839083657240817680ba4087408310
private theorem box29675_8_gram58_checked : box29675_8_gram58.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram58_run (by decide +kernel)

private def box29675_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram57_right.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075b0946572768175a0a570b470b7508740a5407540a5b6b7a66185b094718487546572763240317350ba4075407584618370826532438190815081328087408310))).map Grid.toRows)
private def box29675_8_gram59_run0 : Option (Grid 12) := box29675_8_gram59_run0Rows.map Grid.ofRows
private theorem box29675_8_gram59_run0_eq : (box29675_8_gram57_right.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075b0946572768175a0a570b470b7508740a5407540a5b6b7a66185b094718487546572763240317350ba4075407584618370826532438190815081328087408310)) = box29675_8_gram59_run0 := by decide +kernel

private def box29675_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram59_run0.bind (run row29675Orientation.signs 4 0x50a7a5b6a0b5b075))).map Grid.toRows)
private def box29675_8_gram59_run32 : Option (Grid 12) := box29675_8_gram59_run32Rows.map Grid.ofRows
private theorem box29675_8_gram59_run32_eq : (box29675_8_gram59_run0.bind (run row29675Orientation.signs 4 0x50a7a5b6a0b5b075)) = box29675_8_gram59_run32 := by decide +kernel

private theorem box29675_8_gram59_run : box29675_8_gram57_right.bind (run row29675Orientation.signs 36 0x50a7a5b6a0b5b075b0946572768175a0a570b470b7508740a5407540a5b6b7a66185b094718487546572763240317350ba4075407584618370826532438190815081328087408310) = box29675_8_gram59_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0x50a7a5b6a0b5b075b0946572768175a0a570b470b7508740a5407540a5b6b7a66185b094718487546572763240317350ba4075407584618370826532438190815081328087408310 box29675_8_gram59_run0_eq (box29675_8_gram59_run32_eq)

def box29675_8_gram59 : Tree 12 := .close 36 0x50a7a5b6a0b5b075b0946572768175a0a570b470b7508740a5407540a5b6b7a66185b094718487546572763240317350ba4075407584618370826532438190815081328087408310
private theorem box29675_8_gram59_checked : box29675_8_gram59.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram59_run (by decide +kernel)

def box29675_8_gram57 : Tree 12 := .split 33 0x908150814031a4704350b485b0947584b7548154b89194815481534140314350b895b48575848154b891958154818154548143819081508181545481815460825481 0 8 (127738315620981) box29675_8_gram58 box29675_8_gram59
private theorem box29675_8_gram57_checked : box29675_8_gram57.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram57_run box29675_8_gram57_left_eq box29675_8_gram57_right_eq box29675_8_gram58_checked box29675_8_gram59_checked

private def box29675_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram56_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_8_gram60_run0 : Option (Grid 12) := box29675_8_gram60_run0Rows.map Grid.ofRows
private theorem box29675_8_gram60_run0_eq : (box29675_8_gram56_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_8_gram60_run0 := by decide +kernel

private theorem box29675_8_gram60_run : box29675_8_gram56_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_8_gram60_run0 :=
  box29675_8_gram60_run0_eq

def box29675_8_gram60 : Tree 12 := .close 1 0x8210
private theorem box29675_8_gram60_checked : box29675_8_gram60.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram60_run (by decide +kernel)

def box29675_8_gram56 : Tree 12 := .split 7 0x8154548181545481954181545481 0 8 (140009619828096) box29675_8_gram57 box29675_8_gram60
private theorem box29675_8_gram56_checked : box29675_8_gram56.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram56_run box29675_8_gram56_left_eq box29675_8_gram56_right_eq box29675_8_gram57_checked box29675_8_gram60_checked

def box29675_8_gram34 : Tree 12 := .split 1 0x8740 1 8 (-68451477373796) box29675_8_gram35 box29675_8_gram56
theorem box29675_8_gram34_checked : box29675_8_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram34_run box29675_8_gram34_left_eq box29675_8_gram34_right_eq box29675_8_gram35_checked box29675_8_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
