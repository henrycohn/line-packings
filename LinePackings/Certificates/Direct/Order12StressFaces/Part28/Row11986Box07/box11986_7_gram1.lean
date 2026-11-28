module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box07.Bounds

/-! # Gram checks for row 11986 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram0_left.bind (run row11986Orientation.signs 3 0x50a3a783a320))).map Grid.toRows)
private def box11986_7_gram1_run0 : Option (Grid 12) := box11986_7_gram1_run0Rows.map Grid.ofRows
private theorem box11986_7_gram1_run0_eq : (box11986_7_gram0_left.bind (run row11986Orientation.signs 3 0x50a3a783a320)) = box11986_7_gram1_run0 := by decide +kernel

private theorem box11986_7_gram1_run : box11986_7_gram0_left.bind (run row11986Orientation.signs 3 0x50a3a783a320) = box11986_7_gram1_run0 :=
  box11986_7_gram1_run0_eq

private def box11986_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram1_run0 0 0 0 10 (-14366523785975) false).map Grid.toRows)
private def box11986_7_gram1_left : Option (Grid 12) := box11986_7_gram1_leftRows.map Grid.ofRows
private theorem box11986_7_gram1_left_eq : splitChild? row11986Orientation.signs box11986_7_gram1_run0 0 0 0 10 (-14366523785975) false = box11986_7_gram1_left := by decide +kernel

private def box11986_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram1_run0 0 0 0 10 (-14366523785975) true).map Grid.toRows)
private def box11986_7_gram1_right : Option (Grid 12) := box11986_7_gram1_rightRows.map Grid.ofRows
private theorem box11986_7_gram1_right_eq : splitChild? row11986Orientation.signs box11986_7_gram1_run0 0 0 0 10 (-14366523785975) true = box11986_7_gram1_right := by decide +kernel

private def box11986_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram1_left.bind (run row11986Orientation.signs 7 0xa573a753a320321021a0a130a320))).map Grid.toRows)
private def box11986_7_gram2_run0 : Option (Grid 12) := box11986_7_gram2_run0Rows.map Grid.ofRows
private theorem box11986_7_gram2_run0_eq : (box11986_7_gram1_left.bind (run row11986Orientation.signs 7 0xa573a753a320321021a0a130a320)) = box11986_7_gram2_run0 := by decide +kernel

private theorem box11986_7_gram2_run : box11986_7_gram1_left.bind (run row11986Orientation.signs 7 0xa573a753a320321021a0a130a320) = box11986_7_gram2_run0 :=
  box11986_7_gram2_run0_eq

def box11986_7_gram2 : Tree 12 := .close 7 0xa573a753a320321021a0a130a320
private theorem box11986_7_gram2_checked : box11986_7_gram2.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram2_run (by decide +kernel)

private theorem box11986_7_gram3_run : box11986_7_gram1_right.bind (run row11986Orientation.signs 0 0x0) = box11986_7_gram1_right :=
  run_from_zero row11986Orientation.signs 0 box11986_7_gram1_right

private def box11986_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram1_right 0 0 0 5 (85574525886513) false).map Grid.toRows)
private def box11986_7_gram3_left : Option (Grid 12) := box11986_7_gram3_leftRows.map Grid.ofRows
private theorem box11986_7_gram3_left_eq : splitChild? row11986Orientation.signs box11986_7_gram1_right 0 0 0 5 (85574525886513) false = box11986_7_gram3_left := by decide +kernel

private def box11986_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram1_right 0 0 0 5 (85574525886513) true).map Grid.toRows)
private def box11986_7_gram3_right : Option (Grid 12) := box11986_7_gram3_rightRows.map Grid.ofRows
private theorem box11986_7_gram3_right_eq : splitChild? row11986Orientation.signs box11986_7_gram1_right 0 0 0 5 (85574525886513) true = box11986_7_gram3_right := by decide +kernel

private def box11986_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram3_left.bind (run row11986Orientation.signs 13 0x3210327521507230513021305073705370323210708521505130))).map Grid.toRows)
private def box11986_7_gram4_run0 : Option (Grid 12) := box11986_7_gram4_run0Rows.map Grid.ofRows
private theorem box11986_7_gram4_run0_eq : (box11986_7_gram3_left.bind (run row11986Orientation.signs 13 0x3210327521507230513021305073705370323210708521505130)) = box11986_7_gram4_run0 := by decide +kernel

private theorem box11986_7_gram4_run : box11986_7_gram3_left.bind (run row11986Orientation.signs 13 0x3210327521507230513021305073705370323210708521505130) = box11986_7_gram4_run0 :=
  box11986_7_gram4_run0_eq

def box11986_7_gram4 : Tree 12 := .close 13 0x3210327521507230513021305073705370323210708521505130
private theorem box11986_7_gram4_checked : box11986_7_gram4.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram4_run (by decide +kernel)

private def box11986_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram3_right.bind (run row11986Orientation.signs 5 0xa375a783a0537053a350))).map Grid.toRows)
private def box11986_7_gram5_run0 : Option (Grid 12) := box11986_7_gram5_run0Rows.map Grid.ofRows
private theorem box11986_7_gram5_run0_eq : (box11986_7_gram3_right.bind (run row11986Orientation.signs 5 0xa375a783a0537053a350)) = box11986_7_gram5_run0 := by decide +kernel

private theorem box11986_7_gram5_run : box11986_7_gram3_right.bind (run row11986Orientation.signs 5 0xa375a783a0537053a350) = box11986_7_gram5_run0 :=
  box11986_7_gram5_run0_eq

private def box11986_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram5_run0 0 0 0 10 (25673064200045) false).map Grid.toRows)
private def box11986_7_gram5_left : Option (Grid 12) := box11986_7_gram5_leftRows.map Grid.ofRows
private theorem box11986_7_gram5_left_eq : splitChild? row11986Orientation.signs box11986_7_gram5_run0 0 0 0 10 (25673064200045) false = box11986_7_gram5_left := by decide +kernel

private def box11986_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram5_run0 0 0 0 10 (25673064200045) true).map Grid.toRows)
private def box11986_7_gram5_right : Option (Grid 12) := box11986_7_gram5_rightRows.map Grid.ofRows
private theorem box11986_7_gram5_right_eq : splitChild? row11986Orientation.signs box11986_7_gram5_run0 0 0 0 10 (25673064200045) true = box11986_7_gram5_right := by decide +kernel

private def box11986_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram5_left.bind (run row11986Orientation.signs 32 0x219792b691a4a194a9829172b971b2719271b180817071302130b0a8728591a480a3a25382538153705370a2a04182a032a0a980a850a350a250a130513080a350a3a041a130a320))).map Grid.toRows)
private def box11986_7_gram6_run0 : Option (Grid 12) := box11986_7_gram6_run0Rows.map Grid.ofRows
private theorem box11986_7_gram6_run0_eq : (box11986_7_gram5_left.bind (run row11986Orientation.signs 32 0x219792b691a4a194a9829172b971b2719271b180817071302130b0a8728591a480a3a25382538153705370a2a04182a032a0a980a850a350a250a130513080a350a3a041a130a320)) = box11986_7_gram6_run0 := by decide +kernel

private def box11986_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram6_run0.bind (run row11986Orientation.signs 4 0x219792b691a4a194))).map Grid.toRows)
private def box11986_7_gram6_run32 : Option (Grid 12) := box11986_7_gram6_run32Rows.map Grid.ofRows
private theorem box11986_7_gram6_run32_eq : (box11986_7_gram6_run0.bind (run row11986Orientation.signs 4 0x219792b691a4a194)) = box11986_7_gram6_run32 := by decide +kernel

private theorem box11986_7_gram6_run : box11986_7_gram5_left.bind (run row11986Orientation.signs 36 0x219792b691a4a194a9829172b971b2719271b180817071302130b0a8728591a480a3a25382538153705370a2a04182a032a0a980a850a350a250a130513080a350a3a041a130a320) = box11986_7_gram6_run32 :=
  run_from_eq row11986Orientation.signs 32 4 0x219792b691a4a194a9829172b971b2719271b180817071302130b0a8728591a480a3a25382538153705370a2a04182a032a0a980a850a350a250a130513080a350a3a041a130a320 box11986_7_gram6_run0_eq (box11986_7_gram6_run32_eq)

def box11986_7_gram6 : Tree 12 := .close 36 0x219792b691a4a194a9829172b971b2719271b180817071302130b0a8728591a480a3a25382538153705370a2a04182a032a0a980a850a350a250a130513080a350a3a041a130a320
private theorem box11986_7_gram6_checked : box11986_7_gram6.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram6_run (by decide +kernel)

private def box11986_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram5_right.bind (run row11986Orientation.signs 32 0x84318490813043988194809493729172907290529271403184a043a032a095802130431072859184908480a38453a253825381539582713251329271403184a043a032a021a0a340213043108194a25382539172403184a043a032a043107285a25382539041403143a032a02130431091a480a3a25340a182a032a0a250a130))).map Grid.toRows)
private def box11986_7_gram7_run0 : Option (Grid 12) := box11986_7_gram7_run0Rows.map Grid.ofRows
private theorem box11986_7_gram7_run0_eq : (box11986_7_gram5_right.bind (run row11986Orientation.signs 32 0x84318490813043988194809493729172907290529271403184a043a032a095802130431072859184908480a38453a253825381539582713251329271403184a043a032a021a0a340213043108194a25382539172403184a043a032a043107285a25382539041403143a032a02130431091a480a3a25340a182a032a0a250a130)) = box11986_7_gram7_run0 := by decide +kernel

private def box11986_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram7_run0.bind (run row11986Orientation.signs 32 0x84318490813043988194809493729172907290529271403184a043a032a095802130431072859184908480a38453a253825381539582713251329271403184a0))).map Grid.toRows)
private def box11986_7_gram7_run32 : Option (Grid 12) := box11986_7_gram7_run32Rows.map Grid.ofRows
private theorem box11986_7_gram7_run32_eq : (box11986_7_gram7_run0.bind (run row11986Orientation.signs 32 0x84318490813043988194809493729172907290529271403184a043a032a095802130431072859184908480a38453a253825381539582713251329271403184a0)) = box11986_7_gram7_run32 := by decide +kernel

private theorem box11986_7_gram7_run : box11986_7_gram5_right.bind (run row11986Orientation.signs 64 0x84318490813043988194809493729172907290529271403184a043a032a095802130431072859184908480a38453a253825381539582713251329271403184a043a032a021a0a340213043108194a25382539172403184a043a032a043107285a25382539041403143a032a02130431091a480a3a25340a182a032a0a250a130) = box11986_7_gram7_run32 :=
  run_from_eq row11986Orientation.signs 32 32 0x84318490813043988194809493729172907290529271403184a043a032a095802130431072859184908480a38453a253825381539582713251329271403184a043a032a021a0a340213043108194a25382539172403184a043a032a043107285a25382539041403143a032a02130431091a480a3a25340a182a032a0a250a130 box11986_7_gram7_run0_eq (box11986_7_gram7_run32_eq)

def box11986_7_gram7 : Tree 12 := .close 64 0x84318490813043988194809493729172907290529271403184a043a032a095802130431072859184908480a38453a253825381539582713251329271403184a043a032a021a0a340213043108194a25382539172403184a043a032a043107285a25382539041403143a032a02130431091a480a3a25340a182a032a0a250a130
private theorem box11986_7_gram7_checked : box11986_7_gram7.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box11986_7_gram7_run (by decide +kernel)

def box11986_7_gram5 : Tree 12 := .split 5 0xa375a783a0537053a350 0 10 (25673064200045) box11986_7_gram6 box11986_7_gram7
private theorem box11986_7_gram5_checked : box11986_7_gram5.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram5_run box11986_7_gram5_left_eq box11986_7_gram5_right_eq box11986_7_gram6_checked box11986_7_gram7_checked

def box11986_7_gram3 : Tree 12 := .split 0 0x0 0 5 (85574525886513) box11986_7_gram4 box11986_7_gram5
private theorem box11986_7_gram3_checked : box11986_7_gram3.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram3_run box11986_7_gram3_left_eq box11986_7_gram3_right_eq box11986_7_gram4_checked box11986_7_gram5_checked

def box11986_7_gram1 : Tree 12 := .split 3 0x50a3a783a320 0 10 (-14366523785975) box11986_7_gram2 box11986_7_gram3
theorem box11986_7_gram1_checked : box11986_7_gram1.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11986_7_gram1_run box11986_7_gram1_left_eq box11986_7_gram1_right_eq box11986_7_gram2_checked box11986_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
