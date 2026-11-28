module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.Bounds

/-! # Gram checks for row 11986 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_8_gram1_run : box11986_8_gram0_left.bind (run row11986Orientation.signs 0 0x0) = box11986_8_gram0_left :=
  run_from_zero row11986Orientation.signs 0 box11986_8_gram0_left

private def box11986_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram0_left 0 0 0 10 (-12893113914058) false).map Grid.toRows)
private def box11986_8_gram1_left : Option (Grid 12) := box11986_8_gram1_leftRows.map Grid.ofRows
private theorem box11986_8_gram1_left_eq : splitChild? row11986Orientation.signs box11986_8_gram0_left 0 0 0 10 (-12893113914058) false = box11986_8_gram1_left := by decide +kernel

private def box11986_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram0_left 0 0 0 10 (-12893113914058) true).map Grid.toRows)
private def box11986_8_gram1_right : Option (Grid 12) := box11986_8_gram1_rightRows.map Grid.ofRows
private theorem box11986_8_gram1_right_eq : splitChild? row11986Orientation.signs box11986_8_gram0_left 0 0 0 10 (-12893113914058) true = box11986_8_gram1_right := by decide +kernel

private def box11986_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram1_left.bind (run row11986Orientation.signs 10 0xa320321021a0a1302130a3203210a0b8b0a8a850))).map Grid.toRows)
private def box11986_8_gram2_run0 : Option (Grid 12) := box11986_8_gram2_run0Rows.map Grid.ofRows
private theorem box11986_8_gram2_run0_eq : (box11986_8_gram1_left.bind (run row11986Orientation.signs 10 0xa320321021a0a1302130a3203210a0b8b0a8a850)) = box11986_8_gram2_run0 := by decide +kernel

private theorem box11986_8_gram2_run : box11986_8_gram1_left.bind (run row11986Orientation.signs 10 0xa320321021a0a1302130a3203210a0b8b0a8a850) = box11986_8_gram2_run0 :=
  box11986_8_gram2_run0_eq

def box11986_8_gram2 : Tree 12 := .close 10 0xa320321021a0a1302130a3203210a0b8b0a8a850
private theorem box11986_8_gram2_checked : box11986_8_gram2.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram2_run (by decide +kernel)

private theorem box11986_8_gram3_run : box11986_8_gram1_right.bind (run row11986Orientation.signs 0 0x0) = box11986_8_gram1_right :=
  run_from_zero row11986Orientation.signs 0 box11986_8_gram1_right

private def box11986_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram1_right 0 0 0 5 (86439987307568) false).map Grid.toRows)
private def box11986_8_gram3_left : Option (Grid 12) := box11986_8_gram3_leftRows.map Grid.ofRows
private theorem box11986_8_gram3_left_eq : splitChild? row11986Orientation.signs box11986_8_gram1_right 0 0 0 5 (86439987307568) false = box11986_8_gram3_left := by decide +kernel

private def box11986_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram1_right 0 0 0 5 (86439987307568) true).map Grid.toRows)
private def box11986_8_gram3_right : Option (Grid 12) := box11986_8_gram3_rightRows.map Grid.ofRows
private theorem box11986_8_gram3_right_eq : splitChild? row11986Orientation.signs box11986_8_gram1_right 0 0 0 5 (86439987307568) true = box11986_8_gram3_right := by decide +kernel

private def box11986_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram3_left.bind (run row11986Orientation.signs 8 0x31203275215072305130705370858053))).map Grid.toRows)
private def box11986_8_gram4_run0 : Option (Grid 12) := box11986_8_gram4_run0Rows.map Grid.ofRows
private theorem box11986_8_gram4_run0_eq : (box11986_8_gram3_left.bind (run row11986Orientation.signs 8 0x31203275215072305130705370858053)) = box11986_8_gram4_run0 := by decide +kernel

private theorem box11986_8_gram4_run : box11986_8_gram3_left.bind (run row11986Orientation.signs 8 0x31203275215072305130705370858053) = box11986_8_gram4_run0 :=
  box11986_8_gram4_run0_eq

def box11986_8_gram4 : Tree 12 := .close 8 0x31203275215072305130705370858053
private theorem box11986_8_gram4_checked : box11986_8_gram4.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram4_run (by decide +kernel)

private def box11986_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram3_right.bind (run row11986Orientation.signs 7 0xa350a37550a3a783a0537053a350))).map Grid.toRows)
private def box11986_8_gram5_run0 : Option (Grid 12) := box11986_8_gram5_run0Rows.map Grid.ofRows
private theorem box11986_8_gram5_run0_eq : (box11986_8_gram3_right.bind (run row11986Orientation.signs 7 0xa350a37550a3a783a0537053a350)) = box11986_8_gram5_run0 := by decide +kernel

private theorem box11986_8_gram5_run : box11986_8_gram3_right.bind (run row11986Orientation.signs 7 0xa350a37550a3a783a0537053a350) = box11986_8_gram5_run0 :=
  box11986_8_gram5_run0_eq

private def box11986_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram5_run0 0 0 0 10 (27520578391231) false).map Grid.toRows)
private def box11986_8_gram5_left : Option (Grid 12) := box11986_8_gram5_leftRows.map Grid.ofRows
private theorem box11986_8_gram5_left_eq : splitChild? row11986Orientation.signs box11986_8_gram5_run0 0 0 0 10 (27520578391231) false = box11986_8_gram5_left := by decide +kernel

private def box11986_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram5_run0 0 0 0 10 (27520578391231) true).map Grid.toRows)
private def box11986_8_gram5_right : Option (Grid 12) := box11986_8_gram5_rightRows.map Grid.ofRows
private theorem box11986_8_gram5_right_eq : splitChild? row11986Orientation.signs box11986_8_gram5_run0 0 0 0 10 (27520578391231) true = box11986_8_gram5_right := by decide +kernel

private def box11986_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram5_left.bind (run row11986Orientation.signs 15 0x304143a0a041403143a0a1304310a041403143a0a350a13040a1a041a130))).map Grid.toRows)
private def box11986_8_gram6_run0 : Option (Grid 12) := box11986_8_gram6_run0Rows.map Grid.ofRows
private theorem box11986_8_gram6_run0_eq : (box11986_8_gram5_left.bind (run row11986Orientation.signs 15 0x304143a0a041403143a0a1304310a041403143a0a350a13040a1a041a130)) = box11986_8_gram6_run0 := by decide +kernel

private theorem box11986_8_gram6_run : box11986_8_gram5_left.bind (run row11986Orientation.signs 15 0x304143a0a041403143a0a1304310a041403143a0a350a13040a1a041a130) = box11986_8_gram6_run0 :=
  box11986_8_gram6_run0_eq

def box11986_8_gram6 : Tree 12 := .close 15 0x304143a0a041403143a0a1304310a041403143a0a350a13040a1a041a130
private theorem box11986_8_gram6_checked : box11986_8_gram6.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram6_run (by decide +kernel)

private def box11986_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram5_right.bind (run row11986Orientation.signs 32 0x84318490813043988194809480a39372907290529271403184a032a09580a3402130431043987285a8759184908480a3a7538453a25382538153514393729172713292719031403184a054a043a032a0a340213043107285a87581949384918480a350a3a7538453a25382538153917271325132403184a043a032a021a0a340a14021304310a253403143a032a043107285a2538253403143a032a0431080a3a25340a182a032a0a250a130))).map Grid.toRows)
private def box11986_8_gram7_run0 : Option (Grid 12) := box11986_8_gram7_run0Rows.map Grid.ofRows
private theorem box11986_8_gram7_run0_eq : (box11986_8_gram5_right.bind (run row11986Orientation.signs 32 0x84318490813043988194809480a39372907290529271403184a032a09580a3402130431043987285a8759184908480a3a7538453a25382538153514393729172713292719031403184a054a043a032a0a340213043107285a87581949384918480a350a3a7538453a25382538153917271325132403184a043a032a021a0a340a14021304310a253403143a032a043107285a2538253403143a032a0431080a3a25340a182a032a0a250a130)) = box11986_8_gram7_run0 := by decide +kernel

private def box11986_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram7_run0.bind (run row11986Orientation.signs 32 0x84318490813043988194809480a39372907290529271403184a032a09580a3402130431043987285a8759184908480a3a7538453a25382538153514393729172713292719031403184a054a043a032a0a340213043107285a87581949384918480a350a3a7538453a2538253))).map Grid.toRows)
private def box11986_8_gram7_run32 : Option (Grid 12) := box11986_8_gram7_run32Rows.map Grid.ofRows
private theorem box11986_8_gram7_run32_eq : (box11986_8_gram7_run0.bind (run row11986Orientation.signs 32 0x84318490813043988194809480a39372907290529271403184a032a09580a3402130431043987285a8759184908480a3a7538453a25382538153514393729172713292719031403184a054a043a032a0a340213043107285a87581949384918480a350a3a7538453a2538253)) = box11986_8_gram7_run32 := by decide +kernel

private def box11986_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram7_run32.bind (run row11986Orientation.signs 22 0x84318490813043988194809480a39372907290529271403184a032a09580a3402130431043987285a8759184))).map Grid.toRows)
private def box11986_8_gram7_run64 : Option (Grid 12) := box11986_8_gram7_run64Rows.map Grid.ofRows
private theorem box11986_8_gram7_run64_eq : (box11986_8_gram7_run32.bind (run row11986Orientation.signs 22 0x84318490813043988194809480a39372907290529271403184a032a09580a3402130431043987285a8759184)) = box11986_8_gram7_run64 := by decide +kernel

private theorem box11986_8_gram7_run : box11986_8_gram5_right.bind (run row11986Orientation.signs 86 0x84318490813043988194809480a39372907290529271403184a032a09580a3402130431043987285a8759184908480a3a7538453a25382538153514393729172713292719031403184a054a043a032a0a340213043107285a87581949384918480a350a3a7538453a25382538153917271325132403184a043a032a021a0a340a14021304310a253403143a032a043107285a2538253403143a032a0431080a3a25340a182a032a0a250a130) = box11986_8_gram7_run64 :=
  run_from_eq row11986Orientation.signs 32 54 0x84318490813043988194809480a39372907290529271403184a032a09580a3402130431043987285a8759184908480a3a7538453a25382538153514393729172713292719031403184a054a043a032a0a340213043107285a87581949384918480a350a3a7538453a25382538153917271325132403184a043a032a021a0a340a14021304310a253403143a032a043107285a2538253403143a032a0431080a3a25340a182a032a0a250a130 box11986_8_gram7_run0_eq (run_from_eq row11986Orientation.signs 32 22 0x84318490813043988194809480a39372907290529271403184a032a09580a3402130431043987285a8759184908480a3a7538453a25382538153514393729172713292719031403184a054a043a032a0a340213043107285a87581949384918480a350a3a7538453a2538253 box11986_8_gram7_run32_eq (box11986_8_gram7_run64_eq))

def box11986_8_gram7 : Tree 12 := .close 86 0x84318490813043988194809480a39372907290529271403184a032a09580a3402130431043987285a8759184908480a3a7538453a25382538153514393729172713292719031403184a054a043a032a0a340213043107285a87581949384918480a350a3a7538453a25382538153917271325132403184a043a032a021a0a340a14021304310a253403143a032a043107285a2538253403143a032a0431080a3a25340a182a032a0a250a130
private theorem box11986_8_gram7_checked : box11986_8_gram7.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram7_run (by decide +kernel)

def box11986_8_gram5 : Tree 12 := .split 7 0xa350a37550a3a783a0537053a350 0 10 (27520578391231) box11986_8_gram6 box11986_8_gram7
private theorem box11986_8_gram5_checked : box11986_8_gram5.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram5_run box11986_8_gram5_left_eq box11986_8_gram5_right_eq box11986_8_gram6_checked box11986_8_gram7_checked

def box11986_8_gram3 : Tree 12 := .split 0 0x0 0 5 (86439987307568) box11986_8_gram4 box11986_8_gram5
private theorem box11986_8_gram3_checked : box11986_8_gram3.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram3_run box11986_8_gram3_left_eq box11986_8_gram3_right_eq box11986_8_gram4_checked box11986_8_gram5_checked

def box11986_8_gram1 : Tree 12 := .split 0 0x0 0 10 (-12893113914058) box11986_8_gram2 box11986_8_gram3
theorem box11986_8_gram1_checked : box11986_8_gram1.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram1_run box11986_8_gram1_left_eq box11986_8_gram1_right_eq box11986_8_gram2_checked box11986_8_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
