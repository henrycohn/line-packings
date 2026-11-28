module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box06.Bounds

/-! # Gram checks for row 11986 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram0_left.bind (run row11986Orientation.signs 2 0x50a3a320))).map Grid.toRows)
private def box11986_6_gram1_run0 : Option (Grid 12) := box11986_6_gram1_run0Rows.map Grid.ofRows
private theorem box11986_6_gram1_run0_eq : (box11986_6_gram0_left.bind (run row11986Orientation.signs 2 0x50a3a320)) = box11986_6_gram1_run0 := by decide +kernel

private theorem box11986_6_gram1_run : box11986_6_gram0_left.bind (run row11986Orientation.signs 2 0x50a3a320) = box11986_6_gram1_run0 :=
  box11986_6_gram1_run0_eq

private def box11986_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram1_run0 0 0 0 10 (-15819643141221) false).map Grid.toRows)
private def box11986_6_gram1_left : Option (Grid 12) := box11986_6_gram1_leftRows.map Grid.ofRows
private theorem box11986_6_gram1_left_eq : splitChild? row11986Orientation.signs box11986_6_gram1_run0 0 0 0 10 (-15819643141221) false = box11986_6_gram1_left := by decide +kernel

private def box11986_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram1_run0 0 0 0 10 (-15819643141221) true).map Grid.toRows)
private def box11986_6_gram1_right : Option (Grid 12) := box11986_6_gram1_rightRows.map Grid.ofRows
private theorem box11986_6_gram1_right_eq : splitChild? row11986Orientation.signs box11986_6_gram1_run0 0 0 0 10 (-15819643141221) true = box11986_6_gram1_right := by decide +kernel

private def box11986_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320))).map Grid.toRows)
private def box11986_6_gram2_run0 : Option (Grid 12) := box11986_6_gram2_run0Rows.map Grid.ofRows
private theorem box11986_6_gram2_run0_eq : (box11986_6_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320)) = box11986_6_gram2_run0 := by decide +kernel

private theorem box11986_6_gram2_run : box11986_6_gram1_left.bind (run row11986Orientation.signs 5 0xa320321021a0a130a320) = box11986_6_gram2_run0 :=
  box11986_6_gram2_run0_eq

def box11986_6_gram2 : Tree 12 := .close 5 0xa320321021a0a130a320
private theorem box11986_6_gram2_checked : box11986_6_gram2.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram2_run (by decide +kernel)

private theorem box11986_6_gram3_run : box11986_6_gram1_right.bind (run row11986Orientation.signs 0 0x0) = box11986_6_gram1_right :=
  run_from_zero row11986Orientation.signs 0 box11986_6_gram1_right

private def box11986_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram1_right 0 0 0 5 (84729878834668) false).map Grid.toRows)
private def box11986_6_gram3_left : Option (Grid 12) := box11986_6_gram3_leftRows.map Grid.ofRows
private theorem box11986_6_gram3_left_eq : splitChild? row11986Orientation.signs box11986_6_gram1_right 0 0 0 5 (84729878834668) false = box11986_6_gram3_left := by decide +kernel

private def box11986_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram1_right 0 0 0 5 (84729878834668) true).map Grid.toRows)
private def box11986_6_gram3_right : Option (Grid 12) := box11986_6_gram3_rightRows.map Grid.ofRows
private theorem box11986_6_gram3_right_eq : splitChild? row11986Orientation.signs box11986_6_gram1_right 0 0 0 5 (84729878834668) true = box11986_6_gram3_right := by decide +kernel

private def box11986_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram3_left.bind (run row11986Orientation.signs 15 0x105351722150723051302130321050737053703221303210708521505130))).map Grid.toRows)
private def box11986_6_gram4_run0 : Option (Grid 12) := box11986_6_gram4_run0Rows.map Grid.ofRows
private theorem box11986_6_gram4_run0_eq : (box11986_6_gram3_left.bind (run row11986Orientation.signs 15 0x105351722150723051302130321050737053703221303210708521505130)) = box11986_6_gram4_run0 := by decide +kernel

private theorem box11986_6_gram4_run : box11986_6_gram3_left.bind (run row11986Orientation.signs 15 0x105351722150723051302130321050737053703221303210708521505130) = box11986_6_gram4_run0 :=
  box11986_6_gram4_run0_eq

def box11986_6_gram4 : Tree 12 := .close 15 0x105351722150723051302130321050737053703221303210708521505130
private theorem box11986_6_gram4_checked : box11986_6_gram4.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram4_run (by decide +kernel)

private def box11986_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram3_right.bind (run row11986Orientation.signs 5 0xa37550a3a783a053a350))).map Grid.toRows)
private def box11986_6_gram5_run0 : Option (Grid 12) := box11986_6_gram5_run0Rows.map Grid.ofRows
private theorem box11986_6_gram5_run0_eq : (box11986_6_gram3_right.bind (run row11986Orientation.signs 5 0xa37550a3a783a053a350)) = box11986_6_gram5_run0 := by decide +kernel

private theorem box11986_6_gram5_run : box11986_6_gram3_right.bind (run row11986Orientation.signs 5 0xa37550a3a783a053a350) = box11986_6_gram5_run0 :=
  box11986_6_gram5_run0_eq

private def box11986_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram5_run0 0 0 0 10 (23874509436769) false).map Grid.toRows)
private def box11986_6_gram5_left : Option (Grid 12) := box11986_6_gram5_leftRows.map Grid.ofRows
private theorem box11986_6_gram5_left_eq : splitChild? row11986Orientation.signs box11986_6_gram5_run0 0 0 0 10 (23874509436769) false = box11986_6_gram5_left := by decide +kernel

private def box11986_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram5_run0 0 0 0 10 (23874509436769) true).map Grid.toRows)
private def box11986_6_gram5_right : Option (Grid 12) := box11986_6_gram5_rightRows.map Grid.ofRows
private theorem box11986_6_gram5_right_eq : splitChild? row11986Orientation.signs box11986_6_gram5_run0 0 0 0 10 (23874509436769) true = box11986_6_gram5_right := by decide +kernel

private def box11986_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram5_left.bind (run row11986Orientation.signs 15 0x304143a0a041403143a0a130a3204310a25340a1a04132a0a350a250a130))).map Grid.toRows)
private def box11986_6_gram6_run0 : Option (Grid 12) := box11986_6_gram6_run0Rows.map Grid.ofRows
private theorem box11986_6_gram6_run0_eq : (box11986_6_gram5_left.bind (run row11986Orientation.signs 15 0x304143a0a041403143a0a130a3204310a25340a1a04132a0a350a250a130)) = box11986_6_gram6_run0 := by decide +kernel

private theorem box11986_6_gram6_run : box11986_6_gram5_left.bind (run row11986Orientation.signs 15 0x304143a0a041403143a0a130a3204310a25340a1a04132a0a350a250a130) = box11986_6_gram6_run0 :=
  box11986_6_gram6_run0_eq

def box11986_6_gram6 : Tree 12 := .close 15 0x304143a0a041403143a0a130a3204310a25340a1a04132a0a350a250a130
private theorem box11986_6_gram6_checked : box11986_6_gram6.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram6_run (by decide +kernel)

private def box11986_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram5_right.bind (run row11986Orientation.signs 19 0x7285a253825391725132927132a021a021304310728591a4a253825340a182a032a0a250a130))).map Grid.toRows)
private def box11986_6_gram7_run0 : Option (Grid 12) := box11986_6_gram7_run0Rows.map Grid.ofRows
private theorem box11986_6_gram7_run0_eq : (box11986_6_gram5_right.bind (run row11986Orientation.signs 19 0x7285a253825391725132927132a021a021304310728591a4a253825340a182a032a0a250a130)) = box11986_6_gram7_run0 := by decide +kernel

private theorem box11986_6_gram7_run : box11986_6_gram5_right.bind (run row11986Orientation.signs 19 0x7285a253825391725132927132a021a021304310728591a4a253825340a182a032a0a250a130) = box11986_6_gram7_run0 :=
  box11986_6_gram7_run0_eq

private def box11986_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram7_run0 0 0 0 5 (114505885728812) false).map Grid.toRows)
private def box11986_6_gram7_left : Option (Grid 12) := box11986_6_gram7_leftRows.map Grid.ofRows
private theorem box11986_6_gram7_left_eq : splitChild? row11986Orientation.signs box11986_6_gram7_run0 0 0 0 5 (114505885728812) false = box11986_6_gram7_left := by decide +kernel

private def box11986_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram7_run0 0 0 0 5 (114505885728812) true).map Grid.toRows)
private def box11986_6_gram7_right : Option (Grid 12) := box11986_6_gram7_rightRows.map Grid.ofRows
private theorem box11986_6_gram7_right_eq : splitChild? row11986Orientation.signs box11986_6_gram7_run0 0 0 0 5 (114505885728812) true = box11986_6_gram7_right := by decide +kernel

private def box11986_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram7_left.bind (run row11986Orientation.signs 32 0xa2b7b2967285a753a2538253b962b971b2719271a34143a032a0b180a340a14021304310b0a8b276a87581949184a7538453a25376b291729271a341403184a043a032a08170a140b130713021304310b0a8b27672858073a25382538153705370a2403143a032a0a350a2505130))).map Grid.toRows)
private def box11986_6_gram8_run0 : Option (Grid 12) := box11986_6_gram8_run0Rows.map Grid.ofRows
private theorem box11986_6_gram8_run0_eq : (box11986_6_gram7_left.bind (run row11986Orientation.signs 32 0xa2b7b2967285a753a2538253b962b971b2719271a34143a032a0b180a340a14021304310b0a8b276a87581949184a7538453a25376b291729271a341403184a043a032a08170a140b130713021304310b0a8b27672858073a25382538153705370a2403143a032a0a350a2505130)) = box11986_6_gram8_run0 := by decide +kernel

private def box11986_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram8_run0.bind (run row11986Orientation.signs 23 0xa2b7b2967285a753a2538253b962b971b2719271a34143a032a0b180a340a14021304310b0a8b276a87581949184))).map Grid.toRows)
private def box11986_6_gram8_run32 : Option (Grid 12) := box11986_6_gram8_run32Rows.map Grid.ofRows
private theorem box11986_6_gram8_run32_eq : (box11986_6_gram8_run0.bind (run row11986Orientation.signs 23 0xa2b7b2967285a753a2538253b962b971b2719271a34143a032a0b180a340a14021304310b0a8b276a87581949184)) = box11986_6_gram8_run32 := by decide +kernel

private theorem box11986_6_gram8_run : box11986_6_gram7_left.bind (run row11986Orientation.signs 55 0xa2b7b2967285a753a2538253b962b971b2719271a34143a032a0b180a340a14021304310b0a8b276a87581949184a7538453a25376b291729271a341403184a043a032a08170a140b130713021304310b0a8b27672858073a25382538153705370a2403143a032a0a350a2505130) = box11986_6_gram8_run32 :=
  run_from_eq row11986Orientation.signs 32 23 0xa2b7b2967285a753a2538253b962b971b2719271a34143a032a0b180a340a14021304310b0a8b276a87581949184a7538453a25376b291729271a341403184a043a032a08170a140b130713021304310b0a8b27672858073a25382538153705370a2403143a032a0a350a2505130 box11986_6_gram8_run0_eq (box11986_6_gram8_run32_eq)

def box11986_6_gram8 : Tree 12 := .close 55 0xa2b7b2967285a753a2538253b962b971b2719271a34143a032a0b180a340a14021304310b0a8b276a87581949184a7538453a25376b291729271a341403184a043a032a08170a140b130713021304310b0a8b27672858073a25382538153705370a2403143a032a0a350a2505130
private theorem box11986_6_gram8_checked : box11986_6_gram8.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box11986_6_gram8_run (by decide +kernel)

private def box11986_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_gram7_right.bind (run row11986Orientation.signs 21 0x9721217071202197728591a4a194a9838253705370a29372917271329271a94132a0a350a25021505130))).map Grid.toRows)
private def box11986_6_gram9_run0 : Option (Grid 12) := box11986_6_gram9_run0Rows.map Grid.ofRows
private theorem box11986_6_gram9_run0_eq : (box11986_6_gram7_right.bind (run row11986Orientation.signs 21 0x9721217071202197728591a4a194a9838253705370a29372917271329271a94132a0a350a25021505130)) = box11986_6_gram9_run0 := by decide +kernel

private theorem box11986_6_gram9_run : box11986_6_gram7_right.bind (run row11986Orientation.signs 21 0x9721217071202197728591a4a194a9838253705370a29372917271329271a94132a0a350a25021505130) = box11986_6_gram9_run0 :=
  box11986_6_gram9_run0_eq

def box11986_6_gram9 : Tree 12 := .close 21 0x9721217071202197728591a4a194a9838253705370a29372917271329271a94132a0a350a25021505130
private theorem box11986_6_gram9_checked : box11986_6_gram9.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11986_6_gram9_run (by decide +kernel)

def box11986_6_gram7 : Tree 12 := .split 19 0x7285a253825391725132927132a021a021304310728591a4a253825340a182a032a0a250a130 0 5 (114505885728812) box11986_6_gram8 box11986_6_gram9
private theorem box11986_6_gram7_checked : box11986_6_gram7.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram7_run box11986_6_gram7_left_eq box11986_6_gram7_right_eq box11986_6_gram8_checked box11986_6_gram9_checked

def box11986_6_gram5 : Tree 12 := .split 5 0xa37550a3a783a053a350 0 10 (23874509436769) box11986_6_gram6 box11986_6_gram7
private theorem box11986_6_gram5_checked : box11986_6_gram5.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram5_run box11986_6_gram5_left_eq box11986_6_gram5_right_eq box11986_6_gram6_checked box11986_6_gram7_checked

def box11986_6_gram3 : Tree 12 := .split 0 0x0 0 5 (84729878834668) box11986_6_gram4 box11986_6_gram5
private theorem box11986_6_gram3_checked : box11986_6_gram3.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11986_6_gram3_run box11986_6_gram3_left_eq box11986_6_gram3_right_eq box11986_6_gram4_checked box11986_6_gram5_checked

def box11986_6_gram1 : Tree 12 := .split 2 0x50a3a320 0 10 (-15819643141221) box11986_6_gram2 box11986_6_gram3
theorem box11986_6_gram1_checked : box11986_6_gram1.checkToFrom row11986Orientation.signs (fun _ => false) box11986_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11986_6_gram1_run box11986_6_gram1_left_eq box11986_6_gram1_right_eq box11986_6_gram2_checked box11986_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
