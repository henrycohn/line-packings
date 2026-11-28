module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box09.Bounds

/-! # Gram checks for row 11986 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_9_gram1_run : box11986_9_gram0_left.bind (run row11986Orientation.signs 0 0x0) = box11986_9_gram0_left :=
  run_from_zero row11986Orientation.signs 0 box11986_9_gram0_left

private def box11986_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram0_left 0 0 0 5 (87327105931477) false).map Grid.toRows)
private def box11986_9_gram1_left : Option (Grid 12) := box11986_9_gram1_leftRows.map Grid.ofRows
private theorem box11986_9_gram1_left_eq : splitChild? row11986Orientation.signs box11986_9_gram0_left 0 0 0 5 (87327105931477) false = box11986_9_gram1_left := by decide +kernel

private def box11986_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram0_left 0 0 0 5 (87327105931477) true).map Grid.toRows)
private def box11986_9_gram1_right : Option (Grid 12) := box11986_9_gram1_rightRows.map Grid.ofRows
private theorem box11986_9_gram1_right_eq : splitChild? row11986Orientation.signs box11986_9_gram0_left 0 0 0 5 (87327105931477) true = box11986_9_gram1_right := by decide +kernel

private def box11986_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram1_left.bind (run row11986Orientation.signs 12 0x312032752150723050737053703232107085805321505130))).map Grid.toRows)
private def box11986_9_gram2_run0 : Option (Grid 12) := box11986_9_gram2_run0Rows.map Grid.ofRows
private theorem box11986_9_gram2_run0_eq : (box11986_9_gram1_left.bind (run row11986Orientation.signs 12 0x312032752150723050737053703232107085805321505130)) = box11986_9_gram2_run0 := by decide +kernel

private theorem box11986_9_gram2_run : box11986_9_gram1_left.bind (run row11986Orientation.signs 12 0x312032752150723050737053703232107085805321505130) = box11986_9_gram2_run0 :=
  box11986_9_gram2_run0_eq

def box11986_9_gram2 : Tree 12 := .close 12 0x312032752150723050737053703232107085805321505130
private theorem box11986_9_gram2_checked : box11986_9_gram2.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram2_run (by decide +kernel)

private def box11986_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram1_right.bind (run row11986Orientation.signs 6 0xa37550a3a783a0537053a350))).map Grid.toRows)
private def box11986_9_gram3_run0 : Option (Grid 12) := box11986_9_gram3_run0Rows.map Grid.ofRows
private theorem box11986_9_gram3_run0_eq : (box11986_9_gram1_right.bind (run row11986Orientation.signs 6 0xa37550a3a783a0537053a350)) = box11986_9_gram3_run0 := by decide +kernel

private theorem box11986_9_gram3_run : box11986_9_gram1_right.bind (run row11986Orientation.signs 6 0xa37550a3a783a0537053a350) = box11986_9_gram3_run0 :=
  box11986_9_gram3_run0_eq

private def box11986_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram3_run0 0 0 0 10 (29420413922944) false).map Grid.toRows)
private def box11986_9_gram3_left : Option (Grid 12) := box11986_9_gram3_leftRows.map Grid.ofRows
private theorem box11986_9_gram3_left_eq : splitChild? row11986Orientation.signs box11986_9_gram3_run0 0 0 0 10 (29420413922944) false = box11986_9_gram3_left := by decide +kernel

private def box11986_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram3_run0 0 0 0 10 (29420413922944) true).map Grid.toRows)
private def box11986_9_gram3_right : Option (Grid 12) := box11986_9_gram3_rightRows.map Grid.ofRows
private theorem box11986_9_gram3_right_eq : splitChild? row11986Orientation.signs box11986_9_gram3_run0 0 0 0 10 (29420413922944) true = box11986_9_gram3_right := by decide +kernel

private def box11986_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram3_left.bind (run row11986Orientation.signs 32 0x809480a3a853a043907290629271a341403184a043a0a140213043109184403184a043a032a08170a850713043108153805370536072403143a043107285708580a350a3a253825340a182a032a051a0a350a250a130))).map Grid.toRows)
private def box11986_9_gram4_run0 : Option (Grid 12) := box11986_9_gram4_run0Rows.map Grid.ofRows
private theorem box11986_9_gram4_run0_eq : (box11986_9_gram3_left.bind (run row11986Orientation.signs 32 0x809480a3a853a043907290629271a341403184a043a0a140213043109184403184a043a032a08170a850713043108153805370536072403143a043107285708580a350a3a253825340a182a032a051a0a350a250a130)) = box11986_9_gram4_run0 := by decide +kernel

private def box11986_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram4_run0.bind (run row11986Orientation.signs 11 0x809480a3a853a043907290629271a341403184a043a0))).map Grid.toRows)
private def box11986_9_gram4_run32 : Option (Grid 12) := box11986_9_gram4_run32Rows.map Grid.ofRows
private theorem box11986_9_gram4_run32_eq : (box11986_9_gram4_run0.bind (run row11986Orientation.signs 11 0x809480a3a853a043907290629271a341403184a043a0)) = box11986_9_gram4_run32 := by decide +kernel

private theorem box11986_9_gram4_run : box11986_9_gram3_left.bind (run row11986Orientation.signs 43 0x809480a3a853a043907290629271a341403184a043a0a140213043109184403184a043a032a08170a850713043108153805370536072403143a043107285708580a350a3a253825340a182a032a051a0a350a250a130) = box11986_9_gram4_run32 :=
  run_from_eq row11986Orientation.signs 32 11 0x809480a3a853a043907290629271a341403184a043a0a140213043109184403184a043a032a08170a850713043108153805370536072403143a043107285708580a350a3a253825340a182a032a051a0a350a250a130 box11986_9_gram4_run0_eq (box11986_9_gram4_run32_eq)

def box11986_9_gram4 : Tree 12 := .close 43 0x809480a3a853a043907290629271a341403184a043a0a140213043109184403184a043a032a08170a850713043108153805370536072403143a043107285708580a350a3a253825340a182a032a051a0a350a250a130
private theorem box11986_9_gram4_checked : box11986_9_gram4.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram4_run (by decide +kernel)

private def box11986_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram3_right.bind (run row11986Orientation.signs 32 0x429892b692a3a253825384a042a032a08490b980a940a3404310b2a8b0a8a8759384908480a3a7538453a2538253907290529271403184a043a032a09580a340213043107285a8759184908480a3a7538453a2538253815395829172713251329271403184a043a032a021a0a340a140213043107285a87580a3a753a2538253403143a032a08170a340431091a4a253403143a032a0a980a14043109041403143a0a350431091a480a3a25340a182a032a0a250a130))).map Grid.toRows)
private def box11986_9_gram5_run0 : Option (Grid 12) := box11986_9_gram5_run0Rows.map Grid.ofRows
private theorem box11986_9_gram5_run0_eq : (box11986_9_gram3_right.bind (run row11986Orientation.signs 32 0x429892b692a3a253825384a042a032a08490b980a940a3404310b2a8b0a8a8759384908480a3a7538453a2538253907290529271403184a043a032a09580a340213043107285a8759184908480a3a7538453a2538253815395829172713251329271403184a043a032a021a0a340a140213043107285a87580a3a753a2538253403143a032a08170a340431091a4a253403143a032a0a980a14043109041403143a0a350431091a480a3a25340a182a032a0a250a130)) = box11986_9_gram5_run0 := by decide +kernel

private def box11986_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram5_run0.bind (run row11986Orientation.signs 32 0x429892b692a3a253825384a042a032a08490b980a940a3404310b2a8b0a8a8759384908480a3a7538453a2538253907290529271403184a043a032a09580a340213043107285a8759184908480a3a7538453a2538253815395829172713251329271403184a043a032a021a0a340a140213043107285))).map Grid.toRows)
private def box11986_9_gram5_run32 : Option (Grid 12) := box11986_9_gram5_run32Rows.map Grid.ofRows
private theorem box11986_9_gram5_run32_eq : (box11986_9_gram5_run0.bind (run row11986Orientation.signs 32 0x429892b692a3a253825384a042a032a08490b980a940a3404310b2a8b0a8a8759384908480a3a7538453a2538253907290529271403184a043a032a09580a340213043107285a8759184908480a3a7538453a2538253815395829172713251329271403184a043a032a021a0a340a140213043107285)) = box11986_9_gram5_run32 := by decide +kernel

private def box11986_9_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram5_run32.bind (run row11986Orientation.signs 27 0x429892b692a3a253825384a042a032a08490b980a940a3404310b2a8b0a8a8759384908480a3a7538453a25382539072905292714031))).map Grid.toRows)
private def box11986_9_gram5_run64 : Option (Grid 12) := box11986_9_gram5_run64Rows.map Grid.ofRows
private theorem box11986_9_gram5_run64_eq : (box11986_9_gram5_run32.bind (run row11986Orientation.signs 27 0x429892b692a3a253825384a042a032a08490b980a940a3404310b2a8b0a8a8759384908480a3a7538453a25382539072905292714031)) = box11986_9_gram5_run64 := by decide +kernel

private theorem box11986_9_gram5_run : box11986_9_gram3_right.bind (run row11986Orientation.signs 91 0x429892b692a3a253825384a042a032a08490b980a940a3404310b2a8b0a8a8759384908480a3a7538453a2538253907290529271403184a043a032a09580a340213043107285a8759184908480a3a7538453a2538253815395829172713251329271403184a043a032a021a0a340a140213043107285a87580a3a753a2538253403143a032a08170a340431091a4a253403143a032a0a980a14043109041403143a0a350431091a480a3a25340a182a032a0a250a130) = box11986_9_gram5_run64 :=
  run_from_eq row11986Orientation.signs 32 59 0x429892b692a3a253825384a042a032a08490b980a940a3404310b2a8b0a8a8759384908480a3a7538453a2538253907290529271403184a043a032a09580a340213043107285a8759184908480a3a7538453a2538253815395829172713251329271403184a043a032a021a0a340a140213043107285a87580a3a753a2538253403143a032a08170a340431091a4a253403143a032a0a980a14043109041403143a0a350431091a480a3a25340a182a032a0a250a130 box11986_9_gram5_run0_eq (run_from_eq row11986Orientation.signs 32 27 0x429892b692a3a253825384a042a032a08490b980a940a3404310b2a8b0a8a8759384908480a3a7538453a2538253907290529271403184a043a032a09580a340213043107285a8759184908480a3a7538453a2538253815395829172713251329271403184a043a032a021a0a340a140213043107285 box11986_9_gram5_run32_eq (box11986_9_gram5_run64_eq))

def box11986_9_gram5 : Tree 12 := .close 91 0x429892b692a3a253825384a042a032a08490b980a940a3404310b2a8b0a8a8759384908480a3a7538453a2538253907290529271403184a043a032a09580a340213043107285a8759184908480a3a7538453a2538253815395829172713251329271403184a043a032a021a0a340a140213043107285a87580a3a753a2538253403143a032a08170a340431091a4a253403143a032a0a980a14043109041403143a0a350431091a480a3a25340a182a032a0a250a130
private theorem box11986_9_gram5_checked : box11986_9_gram5.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram5_run (by decide +kernel)

def box11986_9_gram3 : Tree 12 := .split 6 0xa37550a3a783a0537053a350 0 10 (29420413922944) box11986_9_gram4 box11986_9_gram5
private theorem box11986_9_gram3_checked : box11986_9_gram3.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11986_9_gram3_run box11986_9_gram3_left_eq box11986_9_gram3_right_eq box11986_9_gram4_checked box11986_9_gram5_checked

def box11986_9_gram1 : Tree 12 := .split 0 0x0 0 5 (87327105931477) box11986_9_gram2 box11986_9_gram3
theorem box11986_9_gram1_checked : box11986_9_gram1.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram1_run box11986_9_gram1_left_eq box11986_9_gram1_right_eq box11986_9_gram2_checked box11986_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
