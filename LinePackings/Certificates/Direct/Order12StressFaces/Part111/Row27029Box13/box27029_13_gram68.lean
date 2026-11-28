module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

/-! # Gram checks for row 27029 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram67_left.bind (run row27029Orientation.signs 4 0xa051a053a3b8a3b5))).map Grid.toRows)
private def box27029_13_gram68_run0 : Option (Grid 12) := box27029_13_gram68_run0Rows.map Grid.ofRows
private theorem box27029_13_gram68_run0_eq : (box27029_13_gram67_left.bind (run row27029Orientation.signs 4 0xa051a053a3b8a3b5)) = box27029_13_gram68_run0 := by decide +kernel

private theorem box27029_13_gram68_run : box27029_13_gram67_left.bind (run row27029Orientation.signs 4 0xa051a053a3b8a3b5) = box27029_13_gram68_run0 :=
  box27029_13_gram68_run0_eq

private def box27029_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram68_run0 0 0 1 11 (147230782951135) false).map Grid.toRows)
private def box27029_13_gram68_left : Option (Grid 12) := box27029_13_gram68_leftRows.map Grid.ofRows
private theorem box27029_13_gram68_left_eq : splitChild? row27029Orientation.signs box27029_13_gram68_run0 0 0 1 11 (147230782951135) false = box27029_13_gram68_left := by decide +kernel

private def box27029_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram68_run0 0 0 1 11 (147230782951135) true).map Grid.toRows)
private def box27029_13_gram68_right : Option (Grid 12) := box27029_13_gram68_rightRows.map Grid.ofRows
private theorem box27029_13_gram68_right_eq : splitChild? row27029Orientation.signs box27029_13_gram68_run0 0 0 1 11 (147230782951135) true = box27029_13_gram68_right := by decide +kernel

private def box27029_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram68_left.bind (run row27029Orientation.signs 5 0xb4515410a1b550b1b031))).map Grid.toRows)
private def box27029_13_gram69_run0 : Option (Grid 12) := box27029_13_gram69_run0Rows.map Grid.ofRows
private theorem box27029_13_gram69_run0_eq : (box27029_13_gram68_left.bind (run row27029Orientation.signs 5 0xb4515410a1b550b1b031)) = box27029_13_gram69_run0 := by decide +kernel

private theorem box27029_13_gram69_run : box27029_13_gram68_left.bind (run row27029Orientation.signs 5 0xb4515410a1b550b1b031) = box27029_13_gram69_run0 :=
  box27029_13_gram69_run0_eq

private def box27029_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram69_run0 0 0 3 11 (-62762710202843) false).map Grid.toRows)
private def box27029_13_gram69_left : Option (Grid 12) := box27029_13_gram69_leftRows.map Grid.ofRows
private theorem box27029_13_gram69_left_eq : splitChild? row27029Orientation.signs box27029_13_gram69_run0 0 0 3 11 (-62762710202843) false = box27029_13_gram69_left := by decide +kernel

private def box27029_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram69_run0 0 0 3 11 (-62762710202843) true).map Grid.toRows)
private def box27029_13_gram69_right : Option (Grid 12) := box27029_13_gram69_rightRows.map Grid.ofRows
private theorem box27029_13_gram69_right_eq : splitChild? row27029Orientation.signs box27029_13_gram69_run0 0 0 3 11 (-62762710202843) true = box27029_13_gram69_right := by decide +kernel

private def box27029_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram69_left.bind (run row27029Orientation.signs 29 0xa184a4b384b3b4a3ba43a143b471743174baa3b8a1b574a5ba75a4b3b78373a5a3b4a4b3b451a341a4b3a4b054b0a3b873b8b04350b1b431b031))).map Grid.toRows)
private def box27029_13_gram70_run0 : Option (Grid 12) := box27029_13_gram70_run0Rows.map Grid.ofRows
private theorem box27029_13_gram70_run0_eq : (box27029_13_gram69_left.bind (run row27029Orientation.signs 29 0xa184a4b384b3b4a3ba43a143b471743174baa3b8a1b574a5ba75a4b3b78373a5a3b4a4b3b451a341a4b3a4b054b0a3b873b8b04350b1b431b031)) = box27029_13_gram70_run0 := by decide +kernel

private theorem box27029_13_gram70_run : box27029_13_gram69_left.bind (run row27029Orientation.signs 29 0xa184a4b384b3b4a3ba43a143b471743174baa3b8a1b574a5ba75a4b3b78373a5a3b4a4b3b451a341a4b3a4b054b0a3b873b8b04350b1b431b031) = box27029_13_gram70_run0 :=
  box27029_13_gram70_run0_eq

def box27029_13_gram70 : Tree 12 := .close 29 0xa184a4b384b3b4a3ba43a143b471743174baa3b8a1b574a5ba75a4b3b78373a5a3b4a4b3b451a341a4b3a4b054b0a3b873b8b04350b1b431b031
private theorem box27029_13_gram70_checked : box27029_13_gram70.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram70_run (by decide +kernel)

private def box27029_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram69_right.bind (run row27029Orientation.signs 10 0xa341a4b3a3415410a4b350b1a4b0a3b8b043b431))).map Grid.toRows)
private def box27029_13_gram71_run0 : Option (Grid 12) := box27029_13_gram71_run0Rows.map Grid.ofRows
private theorem box27029_13_gram71_run0_eq : (box27029_13_gram69_right.bind (run row27029Orientation.signs 10 0xa341a4b3a3415410a4b350b1a4b0a3b8b043b431)) = box27029_13_gram71_run0 := by decide +kernel

private theorem box27029_13_gram71_run : box27029_13_gram69_right.bind (run row27029Orientation.signs 10 0xa341a4b3a3415410a4b350b1a4b0a3b8b043b431) = box27029_13_gram71_run0 :=
  box27029_13_gram71_run0_eq

private def box27029_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram71_run0 0 0 1 11 (136942582470395) false).map Grid.toRows)
private def box27029_13_gram71_left : Option (Grid 12) := box27029_13_gram71_leftRows.map Grid.ofRows
private theorem box27029_13_gram71_left_eq : splitChild? row27029Orientation.signs box27029_13_gram71_run0 0 0 1 11 (136942582470395) false = box27029_13_gram71_left := by decide +kernel

private def box27029_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram71_run0 0 0 1 11 (136942582470395) true).map Grid.toRows)
private def box27029_13_gram71_right : Option (Grid 12) := box27029_13_gram71_rightRows.map Grid.ofRows
private theorem box27029_13_gram71_right_eq : splitChild? row27029Orientation.signs box27029_13_gram71_run0 0 0 1 11 (136942582470395) true = box27029_13_gram71_right := by decide +kernel

private def box27029_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram71_left.bind (run row27029Orientation.signs 12 0xba75b78373a5a3b4a4b3b451541050b173b8b053b043b431))).map Grid.toRows)
private def box27029_13_gram72_run0 : Option (Grid 12) := box27029_13_gram72_run0Rows.map Grid.ofRows
private theorem box27029_13_gram72_run0_eq : (box27029_13_gram71_left.bind (run row27029Orientation.signs 12 0xba75b78373a5a3b4a4b3b451541050b173b8b053b043b431)) = box27029_13_gram72_run0 := by decide +kernel

private theorem box27029_13_gram72_run : box27029_13_gram71_left.bind (run row27029Orientation.signs 12 0xba75b78373a5a3b4a4b3b451541050b173b8b053b043b431) = box27029_13_gram72_run0 :=
  box27029_13_gram72_run0_eq

private def box27029_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram72_run0 0 0 3 11 (-56915973852757) false).map Grid.toRows)
private def box27029_13_gram72_left : Option (Grid 12) := box27029_13_gram72_leftRows.map Grid.ofRows
private theorem box27029_13_gram72_left_eq : splitChild? row27029Orientation.signs box27029_13_gram72_run0 0 0 3 11 (-56915973852757) false = box27029_13_gram72_left := by decide +kernel

private def box27029_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram72_run0 0 0 3 11 (-56915973852757) true).map Grid.toRows)
private def box27029_13_gram72_right : Option (Grid 12) := box27029_13_gram72_rightRows.map Grid.ofRows
private theorem box27029_13_gram72_right_eq : splitChild? row27029Orientation.signs box27029_13_gram72_run0 0 0 3 11 (-56915973852757) true = box27029_13_gram72_right := by decide +kernel

private def box27029_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram72_left.bind (run row27029Orientation.signs 8 0xb58185a7a8b385baa3b8a3b4a8b3b431))).map Grid.toRows)
private def box27029_13_gram73_run0 : Option (Grid 12) := box27029_13_gram73_run0Rows.map Grid.ofRows
private theorem box27029_13_gram73_run0_eq : (box27029_13_gram72_left.bind (run row27029Orientation.signs 8 0xb58185a7a8b385baa3b8a3b4a8b3b431)) = box27029_13_gram73_run0 := by decide +kernel

private theorem box27029_13_gram73_run : box27029_13_gram72_left.bind (run row27029Orientation.signs 8 0xb58185a7a8b385baa3b8a3b4a8b3b431) = box27029_13_gram73_run0 :=
  box27029_13_gram73_run0_eq

def box27029_13_gram73 : Tree 12 := .close 8 0xb58185a7a8b385baa3b8a3b4a8b3b431
private theorem box27029_13_gram73_checked : box27029_13_gram73.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram73_run (by decide +kernel)

private def box27029_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram72_right.bind (run row27029Orientation.signs 7 0xb58185a7a8b385a3a3b453b1b431))).map Grid.toRows)
private def box27029_13_gram74_run0 : Option (Grid 12) := box27029_13_gram74_run0Rows.map Grid.ofRows
private theorem box27029_13_gram74_run0_eq : (box27029_13_gram72_right.bind (run row27029Orientation.signs 7 0xb58185a7a8b385a3a3b453b1b431)) = box27029_13_gram74_run0 := by decide +kernel

private theorem box27029_13_gram74_run : box27029_13_gram72_right.bind (run row27029Orientation.signs 7 0xb58185a7a8b385a3a3b453b1b431) = box27029_13_gram74_run0 :=
  box27029_13_gram74_run0_eq

def box27029_13_gram74 : Tree 12 := .close 7 0xb58185a7a8b385a3a3b453b1b431
private theorem box27029_13_gram74_checked : box27029_13_gram74.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram74_run (by decide +kernel)

def box27029_13_gram72 : Tree 12 := .split 12 0xba75b78373a5a3b4a4b3b451541050b173b8b053b043b431 3 11 (-56915973852757) box27029_13_gram73 box27029_13_gram74
private theorem box27029_13_gram72_checked : box27029_13_gram72.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram72_run box27029_13_gram72_left_eq box27029_13_gram72_right_eq box27029_13_gram73_checked box27029_13_gram74_checked

private def box27029_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram71_right.bind (run row27029Orientation.signs 30 0xa340a32032a773a5a3b4a0b4a253a072703173b852a771b573a5ba75a3b4b783a253b45154b0325073b873a5a3b4a4b350b1b781b451b051b431b031))).map Grid.toRows)
private def box27029_13_gram75_run0 : Option (Grid 12) := box27029_13_gram75_run0Rows.map Grid.ofRows
private theorem box27029_13_gram75_run0_eq : (box27029_13_gram71_right.bind (run row27029Orientation.signs 30 0xa340a32032a773a5a3b4a0b4a253a072703173b852a771b573a5ba75a3b4b783a253b45154b0325073b873a5a3b4a4b350b1b781b451b051b431b031)) = box27029_13_gram75_run0 := by decide +kernel

private theorem box27029_13_gram75_run : box27029_13_gram71_right.bind (run row27029Orientation.signs 30 0xa340a32032a773a5a3b4a0b4a253a072703173b852a771b573a5ba75a3b4b783a253b45154b0325073b873a5a3b4a4b350b1b781b451b051b431b031) = box27029_13_gram75_run0 :=
  box27029_13_gram75_run0_eq

def box27029_13_gram75 : Tree 12 := .close 30 0xa340a32032a773a5a3b4a0b4a253a072703173b852a771b573a5ba75a3b4b783a253b45154b0325073b873a5a3b4a4b350b1b781b451b051b431b031
private theorem box27029_13_gram75_checked : box27029_13_gram75.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram75_run (by decide +kernel)

def box27029_13_gram71 : Tree 12 := .split 10 0xa341a4b3a3415410a4b350b1a4b0a3b8b043b431 1 11 (136942582470395) box27029_13_gram72 box27029_13_gram75
private theorem box27029_13_gram71_checked : box27029_13_gram71.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram71_run box27029_13_gram71_left_eq box27029_13_gram71_right_eq box27029_13_gram72_checked box27029_13_gram75_checked

def box27029_13_gram69 : Tree 12 := .split 5 0xb4515410a1b550b1b031 3 11 (-62762710202843) box27029_13_gram70 box27029_13_gram71
private theorem box27029_13_gram69_checked : box27029_13_gram69.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram69_run box27029_13_gram69_left_eq box27029_13_gram69_right_eq box27029_13_gram70_checked box27029_13_gram71_checked

private def box27029_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram68_right.bind (run row27029Orientation.signs 12 0xa0b4a072a2b0b43070b5b275a0b450b1b781b051b431b031))).map Grid.toRows)
private def box27029_13_gram76_run0 : Option (Grid 12) := box27029_13_gram76_run0Rows.map Grid.ofRows
private theorem box27029_13_gram76_run0_eq : (box27029_13_gram68_right.bind (run row27029Orientation.signs 12 0xa0b4a072a2b0b43070b5b275a0b450b1b781b051b431b031)) = box27029_13_gram76_run0 := by decide +kernel

private theorem box27029_13_gram76_run : box27029_13_gram68_right.bind (run row27029Orientation.signs 12 0xa0b4a072a2b0b43070b5b275a0b450b1b781b051b431b031) = box27029_13_gram76_run0 :=
  box27029_13_gram76_run0_eq

def box27029_13_gram76 : Tree 12 := .close 12 0xa0b4a072a2b0b43070b5b275a0b450b1b781b051b431b031
private theorem box27029_13_gram76_checked : box27029_13_gram76.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram76_run (by decide +kernel)

def box27029_13_gram68 : Tree 12 := .split 4 0xa051a053a3b8a3b5 1 11 (147230782951135) box27029_13_gram69 box27029_13_gram76
theorem box27029_13_gram68_checked : box27029_13_gram68.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram68_run box27029_13_gram68_left_eq box27029_13_gram68_right_eq box27029_13_gram69_checked box27029_13_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
