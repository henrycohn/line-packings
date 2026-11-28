module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds

/-! # Gram checks for row 27704 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram32_left.bind (run row27704Orientation.signs 1 0xb263))).map Grid.toRows)
private def box27704_15_gram33_run0 : Option (Grid 12) := box27704_15_gram33_run0Rows.map Grid.ofRows
private theorem box27704_15_gram33_run0_eq : (box27704_15_gram32_left.bind (run row27704Orientation.signs 1 0xb263)) = box27704_15_gram33_run0 := by decide +kernel

private theorem box27704_15_gram33_run : box27704_15_gram32_left.bind (run row27704Orientation.signs 1 0xb263) = box27704_15_gram33_run0 :=
  box27704_15_gram33_run0_eq

private def box27704_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram33_run0 0 0 0 8 (99733248854096) false).map Grid.toRows)
private def box27704_15_gram33_left : Option (Grid 12) := box27704_15_gram33_leftRows.map Grid.ofRows
private theorem box27704_15_gram33_left_eq : splitChild? row27704Orientation.signs box27704_15_gram33_run0 0 0 0 8 (99733248854096) false = box27704_15_gram33_left := by decide +kernel

private def box27704_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram33_run0 0 0 0 8 (99733248854096) true).map Grid.toRows)
private def box27704_15_gram33_right : Option (Grid 12) := box27704_15_gram33_rightRows.map Grid.ofRows
private theorem box27704_15_gram33_right_eq : splitChild? row27704Orientation.signs box27704_15_gram33_run0 0 0 0 8 (99733248854096) true = box27704_15_gram33_right := by decide +kernel

private def box27704_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram33_left.bind (run row27704Orientation.signs 9 0x408184904081849040818490908340818130))).map Grid.toRows)
private def box27704_15_gram34_run0 : Option (Grid 12) := box27704_15_gram34_run0Rows.map Grid.ofRows
private theorem box27704_15_gram34_run0_eq : (box27704_15_gram33_left.bind (run row27704Orientation.signs 9 0x408184904081849040818490908340818130)) = box27704_15_gram34_run0 := by decide +kernel

private theorem box27704_15_gram34_run : box27704_15_gram33_left.bind (run row27704Orientation.signs 9 0x408184904081849040818490908340818130) = box27704_15_gram34_run0 :=
  box27704_15_gram34_run0_eq

private def box27704_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram34_run0 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box27704_15_gram34_left : Option (Grid 12) := box27704_15_gram34_leftRows.map Grid.ofRows
private theorem box27704_15_gram34_left_eq : splitChild? row27704Orientation.signs box27704_15_gram34_run0 0 0 2 3 (45722174405493) false = box27704_15_gram34_left := by decide +kernel

private def box27704_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram34_run0 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box27704_15_gram34_right : Option (Grid 12) := box27704_15_gram34_rightRows.map Grid.ofRows
private theorem box27704_15_gram34_right_eq : splitChild? row27704Orientation.signs box27704_15_gram34_run0 0 0 2 3 (45722174405493) true = box27704_15_gram34_right := by decide +kernel

private def box27704_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram34_left.bind (run row27704Orientation.signs 15 0xa1b5ba32a032a381a1b5ba32b132b032b481a381a287b263b13282302130))).map Grid.toRows)
private def box27704_15_gram35_run0 : Option (Grid 12) := box27704_15_gram35_run0Rows.map Grid.ofRows
private theorem box27704_15_gram35_run0_eq : (box27704_15_gram34_left.bind (run row27704Orientation.signs 15 0xa1b5ba32a032a381a1b5ba32b132b032b481a381a287b263b13282302130)) = box27704_15_gram35_run0 := by decide +kernel

private theorem box27704_15_gram35_run : box27704_15_gram34_left.bind (run row27704Orientation.signs 15 0xa1b5ba32a032a381a1b5ba32b132b032b481a381a287b263b13282302130) = box27704_15_gram35_run0 :=
  box27704_15_gram35_run0_eq

private def box27704_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram35_run0 0 0 0 8 (88736687974562) false).map Grid.toRows)
private def box27704_15_gram35_left : Option (Grid 12) := box27704_15_gram35_leftRows.map Grid.ofRows
private theorem box27704_15_gram35_left_eq : splitChild? row27704Orientation.signs box27704_15_gram35_run0 0 0 0 8 (88736687974562) false = box27704_15_gram35_left := by decide +kernel

private def box27704_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram35_run0 0 0 0 8 (88736687974562) true).map Grid.toRows)
private def box27704_15_gram35_right : Option (Grid 12) := box27704_15_gram35_rightRows.map Grid.ofRows
private theorem box27704_15_gram35_right_eq : splitChild? row27704Orientation.signs box27704_15_gram35_run0 0 0 0 8 (88736687974562) true = box27704_15_gram35_right := by decide +kernel

private def box27704_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram35_left.bind (run row27704Orientation.signs 32 0x85b285325281854154b050a852b3b482a081b451854152b08490b0a850a8a1b5ba3254a1a08140818541a287a1b5a382ba3254a1a481a3814281849082308130))).map Grid.toRows)
private def box27704_15_gram36_run0 : Option (Grid 12) := box27704_15_gram36_run0Rows.map Grid.ofRows
private theorem box27704_15_gram36_run0_eq : (box27704_15_gram35_left.bind (run row27704Orientation.signs 32 0x85b285325281854154b050a852b3b482a081b451854152b08490b0a850a8a1b5ba3254a1a08140818541a287a1b5a382ba3254a1a481a3814281849082308130)) = box27704_15_gram36_run0 := by decide +kernel

private theorem box27704_15_gram36_run : box27704_15_gram35_left.bind (run row27704Orientation.signs 32 0x85b285325281854154b050a852b3b482a081b451854152b08490b0a850a8a1b5ba3254a1a08140818541a287a1b5a382ba3254a1a481a3814281849082308130) = box27704_15_gram36_run0 :=
  box27704_15_gram36_run0_eq

def box27704_15_gram36 : Tree 12 := .close 32 0x85b285325281854154b050a852b3b482a081b451854152b08490b0a850a8a1b5ba3254a1a08140818541a287a1b5a382ba3254a1a481a3814281849082308130
private theorem box27704_15_gram36_checked : box27704_15_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram36_run (by decide +kernel)

private def box27704_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram35_right.bind (run row27704Orientation.signs 32 0x42a7a2b5ba8552b385b28532a481528142818541534154b0849050a852b3b482a0814081b451854152b084904310b0a850a842a7a1b5ba3254a1a481a0814081a2b8a1b59083ba32a38185318490438082308130))).map Grid.toRows)
private def box27704_15_gram37_run0 : Option (Grid 12) := box27704_15_gram37_run0Rows.map Grid.ofRows
private theorem box27704_15_gram37_run0_eq : (box27704_15_gram35_right.bind (run row27704Orientation.signs 32 0x42a7a2b5ba8552b385b28532a481528142818541534154b0849050a852b3b482a0814081b451854152b084904310b0a850a842a7a1b5ba3254a1a481a0814081a2b8a1b59083ba32a38185318490438082308130)) = box27704_15_gram37_run0 := by decide +kernel

private def box27704_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram37_run0.bind (run row27704Orientation.signs 10 0x42a7a2b5ba8552b385b28532a481528142818541))).map Grid.toRows)
private def box27704_15_gram37_run32 : Option (Grid 12) := box27704_15_gram37_run32Rows.map Grid.ofRows
private theorem box27704_15_gram37_run32_eq : (box27704_15_gram37_run0.bind (run row27704Orientation.signs 10 0x42a7a2b5ba8552b385b28532a481528142818541)) = box27704_15_gram37_run32 := by decide +kernel

private theorem box27704_15_gram37_run : box27704_15_gram35_right.bind (run row27704Orientation.signs 42 0x42a7a2b5ba8552b385b28532a481528142818541534154b0849050a852b3b482a0814081b451854152b084904310b0a850a842a7a1b5ba3254a1a481a0814081a2b8a1b59083ba32a38185318490438082308130) = box27704_15_gram37_run32 :=
  run_from_eq row27704Orientation.signs 32 10 0x42a7a2b5ba8552b385b28532a481528142818541534154b0849050a852b3b482a0814081b451854152b084904310b0a850a842a7a1b5ba3254a1a481a0814081a2b8a1b59083ba32a38185318490438082308130 box27704_15_gram37_run0_eq (box27704_15_gram37_run32_eq)

def box27704_15_gram37 : Tree 12 := .close 42 0x42a7a2b5ba8552b385b28532a481528142818541534154b0849050a852b3b482a0814081b451854152b084904310b0a850a842a7a1b5ba3254a1a481a0814081a2b8a1b59083ba32a38185318490438082308130
private theorem box27704_15_gram37_checked : box27704_15_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram37_run (by decide +kernel)

def box27704_15_gram35 : Tree 12 := .split 15 0xa1b5ba32a032a381a1b5ba32b132b032b481a381a287b263b13282302130 0 8 (88736687974562) box27704_15_gram36 box27704_15_gram37
private theorem box27704_15_gram35_checked : box27704_15_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram35_run box27704_15_gram35_left_eq box27704_15_gram35_right_eq box27704_15_gram36_checked box27704_15_gram37_checked

private def box27704_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram34_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_15_gram38_run0 : Option (Grid 12) := box27704_15_gram38_run0Rows.map Grid.ofRows
private theorem box27704_15_gram38_run0_eq : (box27704_15_gram34_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_15_gram38_run0 := by decide +kernel

private theorem box27704_15_gram38_run : box27704_15_gram34_right.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_15_gram38_run0 :=
  box27704_15_gram38_run0_eq

private def box27704_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram38_run0 0 0 0 8 (88736687974562) false).map Grid.toRows)
private def box27704_15_gram38_left : Option (Grid 12) := box27704_15_gram38_leftRows.map Grid.ofRows
private theorem box27704_15_gram38_left_eq : splitChild? row27704Orientation.signs box27704_15_gram38_run0 0 0 0 8 (88736687974562) false = box27704_15_gram38_left := by decide +kernel

private def box27704_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram38_run0 0 0 0 8 (88736687974562) true).map Grid.toRows)
private def box27704_15_gram38_right : Option (Grid 12) := box27704_15_gram38_rightRows.map Grid.ofRows
private theorem box27704_15_gram38_right_eq : splitChild? row27704Orientation.signs box27704_15_gram38_run0 0 0 0 8 (88736687974562) true = box27704_15_gram38_right := by decide +kernel

private def box27704_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram38_left.bind (run row27704Orientation.signs 8 0x42a7a481a2814281a1b5b18282308130))).map Grid.toRows)
private def box27704_15_gram39_run0 : Option (Grid 12) := box27704_15_gram39_run0Rows.map Grid.ofRows
private theorem box27704_15_gram39_run0_eq : (box27704_15_gram38_left.bind (run row27704Orientation.signs 8 0x42a7a481a2814281a1b5b18282308130)) = box27704_15_gram39_run0 := by decide +kernel

private theorem box27704_15_gram39_run : box27704_15_gram38_left.bind (run row27704Orientation.signs 8 0x42a7a481a2814281a1b5b18282308130) = box27704_15_gram39_run0 :=
  box27704_15_gram39_run0_eq

def box27704_15_gram39 : Tree 12 := .close 8 0x42a7a481a2814281a1b5b18282308130
private theorem box27704_15_gram39_checked : box27704_15_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram39_run (by decide +kernel)

private def box27704_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram38_right.bind (run row27704Orientation.signs 13 0x842184902180824042a79083a481a28142814081849082308130))).map Grid.toRows)
private def box27704_15_gram40_run0 : Option (Grid 12) := box27704_15_gram40_run0Rows.map Grid.ofRows
private theorem box27704_15_gram40_run0_eq : (box27704_15_gram38_right.bind (run row27704Orientation.signs 13 0x842184902180824042a79083a481a28142814081849082308130)) = box27704_15_gram40_run0 := by decide +kernel

private theorem box27704_15_gram40_run : box27704_15_gram38_right.bind (run row27704Orientation.signs 13 0x842184902180824042a79083a481a28142814081849082308130) = box27704_15_gram40_run0 :=
  box27704_15_gram40_run0_eq

def box27704_15_gram40 : Tree 12 := .close 13 0x842184902180824042a79083a481a28142814081849082308130
private theorem box27704_15_gram40_checked : box27704_15_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram40_run (by decide +kernel)

def box27704_15_gram38 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (88736687974562) box27704_15_gram39 box27704_15_gram40
private theorem box27704_15_gram38_checked : box27704_15_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram38_run box27704_15_gram38_left_eq box27704_15_gram38_right_eq box27704_15_gram39_checked box27704_15_gram40_checked

def box27704_15_gram34 : Tree 12 := .split 9 0x408184904081849040818490908340818130 2 3 (45722174405493) box27704_15_gram35 box27704_15_gram38
private theorem box27704_15_gram34_checked : box27704_15_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram34_run box27704_15_gram34_left_eq box27704_15_gram34_right_eq box27704_15_gram35_checked box27704_15_gram38_checked

private def box27704_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram33_right.bind (run row27704Orientation.signs 2 0x90838130))).map Grid.toRows)
private def box27704_15_gram41_run0 : Option (Grid 12) := box27704_15_gram41_run0Rows.map Grid.ofRows
private theorem box27704_15_gram41_run0_eq : (box27704_15_gram33_right.bind (run row27704Orientation.signs 2 0x90838130)) = box27704_15_gram41_run0 := by decide +kernel

private theorem box27704_15_gram41_run : box27704_15_gram33_right.bind (run row27704Orientation.signs 2 0x90838130) = box27704_15_gram41_run0 :=
  box27704_15_gram41_run0_eq

private def box27704_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram41_run0 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box27704_15_gram41_left : Option (Grid 12) := box27704_15_gram41_leftRows.map Grid.ofRows
private theorem box27704_15_gram41_left_eq : splitChild? row27704Orientation.signs box27704_15_gram41_run0 0 0 2 3 (45722174405493) false = box27704_15_gram41_left := by decide +kernel

private def box27704_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram41_run0 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box27704_15_gram41_right : Option (Grid 12) := box27704_15_gram41_rightRows.map Grid.ofRows
private theorem box27704_15_gram41_right_eq : splitChild? row27704Orientation.signs box27704_15_gram41_run0 0 0 2 3 (45722174405493) true = box27704_15_gram41_right := by decide +kernel

private def box27704_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram41_left.bind (run row27704Orientation.signs 7 0xa1b5b032ba81b481b263b1322130))).map Grid.toRows)
private def box27704_15_gram42_run0 : Option (Grid 12) := box27704_15_gram42_run0Rows.map Grid.ofRows
private theorem box27704_15_gram42_run0_eq : (box27704_15_gram41_left.bind (run row27704Orientation.signs 7 0xa1b5b032ba81b481b263b1322130)) = box27704_15_gram42_run0 := by decide +kernel

private theorem box27704_15_gram42_run : box27704_15_gram41_left.bind (run row27704Orientation.signs 7 0xa1b5b032ba81b481b263b1322130) = box27704_15_gram42_run0 :=
  box27704_15_gram42_run0_eq

private def box27704_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram42_run0 0 0 0 8 (110729809733630) false).map Grid.toRows)
private def box27704_15_gram42_left : Option (Grid 12) := box27704_15_gram42_leftRows.map Grid.ofRows
private theorem box27704_15_gram42_left_eq : splitChild? row27704Orientation.signs box27704_15_gram42_run0 0 0 0 8 (110729809733630) false = box27704_15_gram42_left := by decide +kernel

private def box27704_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram42_run0 0 0 0 8 (110729809733630) true).map Grid.toRows)
private def box27704_15_gram42_right : Option (Grid 12) := box27704_15_gram42_rightRows.map Grid.ofRows
private theorem box27704_15_gram42_right_eq : splitChild? row27704Orientation.signs box27704_15_gram42_run0 0 0 0 8 (110729809733630) true = box27704_15_gram42_right := by decide +kernel

private def box27704_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram42_left.bind (run row27704Orientation.signs 32 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310b0a842a7a1b570949784b482ba3285325032a481a0814081b4518490a38042a7a287a1b552b3ba3254a1a481a0814081874152b08490a38050a9a2b8b0a8a287a1b5ba32a981a381a0814081874184909510a2b8a1b5ba3250b1a38140819180a287a1b5b7849083b4827382b1827182a0914281874195318490918082308130))).map Grid.toRows)
private def box27704_15_gram43_run0 : Option (Grid 12) := box27704_15_gram43_run0Rows.map Grid.ofRows
private theorem box27704_15_gram43_run0_eq : (box27704_15_gram42_left.bind (run row27704Orientation.signs 32 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310b0a842a7a1b570949784b482ba3285325032a481a0814081b4518490a38042a7a287a1b552b3ba3254a1a481a0814081874152b08490a38050a9a2b8b0a8a287a1b5ba32a981a381a0814081874184909510a2b8a1b5ba3250b1a38140819180a287a1b5b7849083b4827382b1827182a0914281874195318490918082308130)) = box27704_15_gram43_run0 := by decide +kernel

private def box27704_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram43_run0.bind (run row27704Orientation.signs 32 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310b0a842a7a1b570949784b482ba3285325032a481a0814081b4518490a38042a7a287a1b552b3ba3254a1a481a0814081874152b08490a38050a9a2b8b0a8a287))).map Grid.toRows)
private def box27704_15_gram43_run32 : Option (Grid 12) := box27704_15_gram43_run32Rows.map Grid.ofRows
private theorem box27704_15_gram43_run32_eq : (box27704_15_gram43_run0.bind (run row27704Orientation.signs 32 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310b0a842a7a1b570949784b482ba3285325032a481a0814081b4518490a38042a7a287a1b552b3ba3254a1a481a0814081874152b08490a38050a9a2b8b0a8a287)) = box27704_15_gram43_run32 := by decide +kernel

private def box27704_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram43_run32.bind (run row27704Orientation.signs 32 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310))).map Grid.toRows)
private def box27704_15_gram43_run64 : Option (Grid 12) := box27704_15_gram43_run64Rows.map Grid.ofRows
private theorem box27704_15_gram43_run64_eq : (box27704_15_gram43_run32.bind (run row27704Orientation.signs 32 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310)) = box27704_15_gram43_run64 := by decide +kernel

private def box27704_15_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram43_run64.bind (run row27704Orientation.signs 30 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490))).map Grid.toRows)
private def box27704_15_gram43_run96 : Option (Grid 12) := box27704_15_gram43_run96Rows.map Grid.ofRows
private theorem box27704_15_gram43_run96_eq : (box27704_15_gram43_run64.bind (run row27704Orientation.signs 30 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490)) = box27704_15_gram43_run96 := by decide +kernel

private theorem box27704_15_gram43_run : box27704_15_gram42_left.bind (run row27704Orientation.signs 126 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310b0a842a7a1b570949784b482ba3285325032a481a0814081b4518490a38042a7a287a1b552b3ba3254a1a481a0814081874152b08490a38050a9a2b8b0a8a287a1b5ba32a981a381a0814081874184909510a2b8a1b5ba3250b1a38140819180a287a1b5b7849083b4827382b1827182a0914281874195318490918082308130) = box27704_15_gram43_run96 :=
  run_from_eq row27704Orientation.signs 32 94 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310b0a842a7a1b570949784b482ba3285325032a481a0814081b4518490a38042a7a287a1b552b3ba3254a1a481a0814081874152b08490a38050a9a2b8b0a8a287a1b5ba32a981a381a0814081874184909510a2b8a1b5ba3250b1a38140819180a287a1b5b7849083b4827382b1827182a0914281874195318490918082308130 box27704_15_gram43_run0_eq (run_from_eq row27704Orientation.signs 32 62 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310b0a842a7a1b570949784b482ba3285325032a481a0814081b4518490a38042a7a287a1b552b3ba3254a1a481a0814081874152b08490a38050a9a2b8b0a8a287 box27704_15_gram43_run32_eq (run_from_eq row27704Orientation.signs 32 30 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310 box27704_15_gram43_run64_eq (box27704_15_gram43_run96_eq)))

def box27704_15_gram43 : Tree 12 := .close 126 0xb362b3525341b240b420431052b8b0a842b752a7a287a2b582b5b7a5b4a5ba8552b385b2b482ba32753287a1a481a08140818541534154b0a4908490a380b45073204310b0a852a742a7a287a1b587a571a4709452b3b482ba32b732853275325032a4815281a08140818541534154b0a4908490a380438073204310b0a842a7a1b570949784b482ba3285325032a481a0814081b4518490a38042a7a287a1b552b3ba3254a1a481a0814081874152b08490a38050a9a2b8b0a8a287a1b5ba32a981a381a0814081874184909510a2b8a1b5ba3250b1a38140819180a287a1b5b7849083b4827382b1827182a0914281874195318490918082308130
private theorem box27704_15_gram43_checked : box27704_15_gram43.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram43_run (by decide +kernel)

private def box27704_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram42_right.bind (run row27704Orientation.signs 7 0x70949784ba814081b18282308130))).map Grid.toRows)
private def box27704_15_gram44_run0 : Option (Grid 12) := box27704_15_gram44_run0Rows.map Grid.ofRows
private theorem box27704_15_gram44_run0_eq : (box27704_15_gram42_right.bind (run row27704Orientation.signs 7 0x70949784ba814081b18282308130)) = box27704_15_gram44_run0 := by decide +kernel

private theorem box27704_15_gram44_run : box27704_15_gram42_right.bind (run row27704Orientation.signs 7 0x70949784ba814081b18282308130) = box27704_15_gram44_run0 :=
  box27704_15_gram44_run0_eq

private def box27704_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram44_run0 0 0 2 3 (37799273179547) false).map Grid.toRows)
private def box27704_15_gram44_left : Option (Grid 12) := box27704_15_gram44_leftRows.map Grid.ofRows
private theorem box27704_15_gram44_left_eq : splitChild? row27704Orientation.signs box27704_15_gram44_run0 0 0 2 3 (37799273179547) false = box27704_15_gram44_left := by decide +kernel

private def box27704_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram44_run0 0 0 2 3 (37799273179547) true).map Grid.toRows)
private def box27704_15_gram44_right : Option (Grid 12) := box27704_15_gram44_rightRows.map Grid.ofRows
private theorem box27704_15_gram44_right_eq : splitChild? row27704Orientation.signs box27704_15_gram44_run0 0 0 2 3 (37799273179547) true = box27704_15_gram44_right := by decide +kernel

private def box27704_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram44_left.bind (run row27704Orientation.signs 29 0x85b2854152a7a2b552b3756354a152b6a1b5b1a565b3b382b182ba327632a481a381a287a1b5b2637692b3827382b18292308230523021307320))).map Grid.toRows)
private def box27704_15_gram45_run0 : Option (Grid 12) := box27704_15_gram45_run0Rows.map Grid.ofRows
private theorem box27704_15_gram45_run0_eq : (box27704_15_gram44_left.bind (run row27704Orientation.signs 29 0x85b2854152a7a2b552b3756354a152b6a1b5b1a565b3b382b182ba327632a481a381a287a1b5b2637692b3827382b18292308230523021307320)) = box27704_15_gram45_run0 := by decide +kernel

private theorem box27704_15_gram45_run : box27704_15_gram44_left.bind (run row27704Orientation.signs 29 0x85b2854152a7a2b552b3756354a152b6a1b5b1a565b3b382b182ba327632a481a381a287a1b5b2637692b3827382b18292308230523021307320) = box27704_15_gram45_run0 :=
  box27704_15_gram45_run0_eq

def box27704_15_gram45 : Tree 12 := .close 29 0x85b2854152a7a2b552b3756354a152b6a1b5b1a565b3b382b182ba327632a481a381a287a1b5b2637692b3827382b18292308230523021307320
private theorem box27704_15_gram45_checked : box27704_15_gram45.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram45_run (by decide +kernel)

private def box27704_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram44_right.bind (run row27704Orientation.signs 9 0x42a7a274a481a281a1b5b182428182302130))).map Grid.toRows)
private def box27704_15_gram46_run0 : Option (Grid 12) := box27704_15_gram46_run0Rows.map Grid.ofRows
private theorem box27704_15_gram46_run0_eq : (box27704_15_gram44_right.bind (run row27704Orientation.signs 9 0x42a7a274a481a281a1b5b182428182302130)) = box27704_15_gram46_run0 := by decide +kernel

private theorem box27704_15_gram46_run : box27704_15_gram44_right.bind (run row27704Orientation.signs 9 0x42a7a274a481a281a1b5b182428182302130) = box27704_15_gram46_run0 :=
  box27704_15_gram46_run0_eq

def box27704_15_gram46 : Tree 12 := .close 9 0x42a7a274a481a281a1b5b182428182302130
private theorem box27704_15_gram46_checked : box27704_15_gram46.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram46_run (by decide +kernel)

def box27704_15_gram44 : Tree 12 := .split 7 0x70949784ba814081b18282308130 2 3 (37799273179547) box27704_15_gram45 box27704_15_gram46
private theorem box27704_15_gram44_checked : box27704_15_gram44.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram42_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram44_run box27704_15_gram44_left_eq box27704_15_gram44_right_eq box27704_15_gram45_checked box27704_15_gram46_checked

def box27704_15_gram42 : Tree 12 := .split 7 0xa1b5b032ba81b481b263b1322130 0 8 (110729809733630) box27704_15_gram43 box27704_15_gram44
private theorem box27704_15_gram42_checked : box27704_15_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram42_run box27704_15_gram42_left_eq box27704_15_gram42_right_eq box27704_15_gram43_checked box27704_15_gram44_checked

private def box27704_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram41_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132b26382302130))).map Grid.toRows)
private def box27704_15_gram47_run0 : Option (Grid 12) := box27704_15_gram47_run0Rows.map Grid.ofRows
private theorem box27704_15_gram47_run0_eq : (box27704_15_gram41_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132b26382302130)) = box27704_15_gram47_run0 := by decide +kernel

private theorem box27704_15_gram47_run : box27704_15_gram41_right.bind (run row27704Orientation.signs 9 0x42a7a481a281a1b5ba81b132b26382302130) = box27704_15_gram47_run0 :=
  box27704_15_gram47_run0_eq

private def box27704_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram47_run0 0 0 0 8 (110729809733630) false).map Grid.toRows)
private def box27704_15_gram47_left : Option (Grid 12) := box27704_15_gram47_leftRows.map Grid.ofRows
private theorem box27704_15_gram47_left_eq : splitChild? row27704Orientation.signs box27704_15_gram47_run0 0 0 0 8 (110729809733630) false = box27704_15_gram47_left := by decide +kernel

private def box27704_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram47_run0 0 0 0 8 (110729809733630) true).map Grid.toRows)
private def box27704_15_gram47_right : Option (Grid 12) := box27704_15_gram47_rightRows.map Grid.ofRows
private theorem box27704_15_gram47_right_eq : splitChild? row27704Orientation.signs box27704_15_gram47_run0 0 0 0 8 (110729809733630) true = box27704_15_gram47_right := by decide +kernel

private def box27704_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram47_left.bind (run row27704Orientation.signs 16 0x842082a742a78742a48142814081849042a79083a481a2814081849082308130))).map Grid.toRows)
private def box27704_15_gram48_run0 : Option (Grid 12) := box27704_15_gram48_run0Rows.map Grid.ofRows
private theorem box27704_15_gram48_run0_eq : (box27704_15_gram47_left.bind (run row27704Orientation.signs 16 0x842082a742a78742a48142814081849042a79083a481a2814081849082308130)) = box27704_15_gram48_run0 := by decide +kernel

private theorem box27704_15_gram48_run : box27704_15_gram47_left.bind (run row27704Orientation.signs 16 0x842082a742a78742a48142814081849042a79083a481a2814081849082308130) = box27704_15_gram48_run0 :=
  box27704_15_gram48_run0_eq

def box27704_15_gram48 : Tree 12 := .close 16 0x842082a742a78742a48142814081849042a79083a481a2814081849082308130
private theorem box27704_15_gram48_checked : box27704_15_gram48.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram48_run (by decide +kernel)

private def box27704_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram47_right.bind (run row27704Orientation.signs 21 0x80a4a084a082a472a28142812184a274a472a08142a7a274a472a091a481a28142814081918082308130))).map Grid.toRows)
private def box27704_15_gram49_run0 : Option (Grid 12) := box27704_15_gram49_run0Rows.map Grid.ofRows
private theorem box27704_15_gram49_run0_eq : (box27704_15_gram47_right.bind (run row27704Orientation.signs 21 0x80a4a084a082a472a28142812184a274a472a08142a7a274a472a091a481a28142814081918082308130)) = box27704_15_gram49_run0 := by decide +kernel

private theorem box27704_15_gram49_run : box27704_15_gram47_right.bind (run row27704Orientation.signs 21 0x80a4a084a082a472a28142812184a274a472a08142a7a274a472a091a481a28142814081918082308130) = box27704_15_gram49_run0 :=
  box27704_15_gram49_run0_eq

def box27704_15_gram49 : Tree 12 := .close 21 0x80a4a084a082a472a28142812184a274a472a08142a7a274a472a091a481a28142814081918082308130
private theorem box27704_15_gram49_checked : box27704_15_gram49.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram49_run (by decide +kernel)

def box27704_15_gram47 : Tree 12 := .split 9 0x42a7a481a281a1b5ba81b132b26382302130 0 8 (110729809733630) box27704_15_gram48 box27704_15_gram49
private theorem box27704_15_gram47_checked : box27704_15_gram47.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram47_run box27704_15_gram47_left_eq box27704_15_gram47_right_eq box27704_15_gram48_checked box27704_15_gram49_checked

def box27704_15_gram41 : Tree 12 := .split 2 0x90838130 2 3 (45722174405493) box27704_15_gram42 box27704_15_gram47
private theorem box27704_15_gram41_checked : box27704_15_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram41_run box27704_15_gram41_left_eq box27704_15_gram41_right_eq box27704_15_gram42_checked box27704_15_gram47_checked

def box27704_15_gram33 : Tree 12 := .split 1 0xb263 0 8 (99733248854096) box27704_15_gram34 box27704_15_gram41
theorem box27704_15_gram33_checked : box27704_15_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram33_run box27704_15_gram33_left_eq box27704_15_gram33_right_eq box27704_15_gram34_checked box27704_15_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
