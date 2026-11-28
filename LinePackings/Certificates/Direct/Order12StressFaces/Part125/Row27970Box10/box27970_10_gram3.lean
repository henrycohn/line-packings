module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

/-! # Gram checks for row 27970 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_10_gram3_run : box27970_10_gram2_left.bind (run row27970Orientation.signs 0 0x0) = box27970_10_gram2_left :=
  run_from_zero row27970Orientation.signs 0 box27970_10_gram2_left

private def box27970_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram2_left 0 0 3 11 (-184920933208459) false).map Grid.toRows)
private def box27970_10_gram3_left : Option (Grid 12) := box27970_10_gram3_leftRows.map Grid.ofRows
private theorem box27970_10_gram3_left_eq : splitChild? row27970Orientation.signs box27970_10_gram2_left 0 0 3 11 (-184920933208459) false = box27970_10_gram3_left := by decide +kernel

private def box27970_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram2_left 0 0 3 11 (-184920933208459) true).map Grid.toRows)
private def box27970_10_gram3_right : Option (Grid 12) := box27970_10_gram3_rightRows.map Grid.ofRows
private theorem box27970_10_gram3_right_eq : splitChild? row27970Orientation.signs box27970_10_gram2_left 0 0 3 11 (-184920933208459) true = box27970_10_gram3_right := by decide +kernel

private def box27970_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram3_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_10_gram4_run0 : Option (Grid 12) := box27970_10_gram4_run0Rows.map Grid.ofRows
private theorem box27970_10_gram4_run0_eq : (box27970_10_gram3_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_10_gram4_run0 := by decide +kernel

private theorem box27970_10_gram4_run : box27970_10_gram3_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_10_gram4_run0 :=
  box27970_10_gram4_run0_eq

def box27970_10_gram4 : Tree 12 := .close 1 0xb031
private theorem box27970_10_gram4_checked : box27970_10_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram4_run (by decide +kernel)

private def box27970_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram3_right.bind (run row27970Orientation.signs 3 0x809198b391b3))).map Grid.toRows)
private def box27970_10_gram5_run0 : Option (Grid 12) := box27970_10_gram5_run0Rows.map Grid.ofRows
private theorem box27970_10_gram5_run0_eq : (box27970_10_gram3_right.bind (run row27970Orientation.signs 3 0x809198b391b3)) = box27970_10_gram5_run0 := by decide +kernel

private theorem box27970_10_gram5_run : box27970_10_gram3_right.bind (run row27970Orientation.signs 3 0x809198b391b3) = box27970_10_gram5_run0 :=
  box27970_10_gram5_run0_eq

private def box27970_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram5_run0 0 0 1 11 (45269765928138) false).map Grid.toRows)
private def box27970_10_gram5_left : Option (Grid 12) := box27970_10_gram5_leftRows.map Grid.ofRows
private theorem box27970_10_gram5_left_eq : splitChild? row27970Orientation.signs box27970_10_gram5_run0 0 0 1 11 (45269765928138) false = box27970_10_gram5_left := by decide +kernel

private def box27970_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram5_run0 0 0 1 11 (45269765928138) true).map Grid.toRows)
private def box27970_10_gram5_right : Option (Grid 12) := box27970_10_gram5_rightRows.map Grid.ofRows
private theorem box27970_10_gram5_right_eq : splitChild? row27970Orientation.signs box27970_10_gram5_run0 0 0 1 11 (45269765928138) true = box27970_10_gram5_right := by decide +kernel

private def box27970_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram5_left.bind (run row27970Orientation.signs 3 0x80b1b083b031))).map Grid.toRows)
private def box27970_10_gram6_run0 : Option (Grid 12) := box27970_10_gram6_run0Rows.map Grid.ofRows
private theorem box27970_10_gram6_run0_eq : (box27970_10_gram5_left.bind (run row27970Orientation.signs 3 0x80b1b083b031)) = box27970_10_gram6_run0 := by decide +kernel

private theorem box27970_10_gram6_run : box27970_10_gram5_left.bind (run row27970Orientation.signs 3 0x80b1b083b031) = box27970_10_gram6_run0 :=
  box27970_10_gram6_run0_eq

private def box27970_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram6_run0 0 0 3 11 (-173455560755301) false).map Grid.toRows)
private def box27970_10_gram6_left : Option (Grid 12) := box27970_10_gram6_leftRows.map Grid.ofRows
private theorem box27970_10_gram6_left_eq : splitChild? row27970Orientation.signs box27970_10_gram6_run0 0 0 3 11 (-173455560755301) false = box27970_10_gram6_left := by decide +kernel

private def box27970_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram6_run0 0 0 3 11 (-173455560755301) true).map Grid.toRows)
private def box27970_10_gram6_right : Option (Grid 12) := box27970_10_gram6_rightRows.map Grid.ofRows
private theorem box27970_10_gram6_right_eq : splitChild? row27970Orientation.signs box27970_10_gram6_run0 0 0 3 11 (-173455560755301) true = box27970_10_gram6_right := by decide +kernel

private def box27970_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram6_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_10_gram7_run0 : Option (Grid 12) := box27970_10_gram7_run0Rows.map Grid.ofRows
private theorem box27970_10_gram7_run0_eq : (box27970_10_gram6_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_10_gram7_run0 := by decide +kernel

private theorem box27970_10_gram7_run : box27970_10_gram6_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_10_gram7_run0 :=
  box27970_10_gram7_run0_eq

def box27970_10_gram7 : Tree 12 := .close 1 0xb031
private theorem box27970_10_gram7_checked : box27970_10_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram7_run (by decide +kernel)

private def box27970_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram6_right.bind (run row27970Orientation.signs 32 0xa3b9ba63ba53a3b961b3ba63ba53a3b963b996a565b3ba6363b996a565b3ba5363b996a565b363b973b896a565b3b78163b9968565b385938193918385b963b998b391b3b083))).map Grid.toRows)
private def box27970_10_gram8_run0 : Option (Grid 12) := box27970_10_gram8_run0Rows.map Grid.ofRows
private theorem box27970_10_gram8_run0_eq : (box27970_10_gram6_right.bind (run row27970Orientation.signs 32 0xa3b9ba63ba53a3b961b3ba63ba53a3b963b996a565b3ba6363b996a565b3ba5363b996a565b363b973b896a565b3b78163b9968565b385938193918385b963b998b391b3b083)) = box27970_10_gram8_run0 := by decide +kernel

private def box27970_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram8_run0.bind (run row27970Orientation.signs 3 0xa3b9ba63ba53))).map Grid.toRows)
private def box27970_10_gram8_run32 : Option (Grid 12) := box27970_10_gram8_run32Rows.map Grid.ofRows
private theorem box27970_10_gram8_run32_eq : (box27970_10_gram8_run0.bind (run row27970Orientation.signs 3 0xa3b9ba63ba53)) = box27970_10_gram8_run32 := by decide +kernel

private theorem box27970_10_gram8_run : box27970_10_gram6_right.bind (run row27970Orientation.signs 35 0xa3b9ba63ba53a3b961b3ba63ba53a3b963b996a565b3ba6363b996a565b3ba5363b996a565b363b973b896a565b3b78163b9968565b385938193918385b963b998b391b3b083) = box27970_10_gram8_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0xa3b9ba63ba53a3b961b3ba63ba53a3b963b996a565b3ba6363b996a565b3ba5363b996a565b363b973b896a565b3b78163b9968565b385938193918385b963b998b391b3b083 box27970_10_gram8_run0_eq (box27970_10_gram8_run32_eq)

private def box27970_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram8_run32 0 0 1 11 (34837742396194) false).map Grid.toRows)
private def box27970_10_gram8_left : Option (Grid 12) := box27970_10_gram8_leftRows.map Grid.ofRows
private theorem box27970_10_gram8_left_eq : splitChild? row27970Orientation.signs box27970_10_gram8_run32 0 0 1 11 (34837742396194) false = box27970_10_gram8_left := by decide +kernel

private def box27970_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram8_run32 0 0 1 11 (34837742396194) true).map Grid.toRows)
private def box27970_10_gram8_right : Option (Grid 12) := box27970_10_gram8_rightRows.map Grid.ofRows
private theorem box27970_10_gram8_right_eq : splitChild? row27970Orientation.signs box27970_10_gram8_run32 0 0 1 11 (34837742396194) true = box27970_10_gram8_right := by decide +kernel

private def box27970_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram8_left.bind (run row27970Orientation.signs 32 0x913090a6908360838063a0536072a06276b1a2b170b1b781b26121b0ba906310a3b963b971b4ba7461b36083a753a0536072a062706296b186b176b175b1a2b170b1b781b26163b960b9a1b696a563b471b461b465b39083ba5360b253b143b180b150b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram9_run0 : Option (Grid 12) := box27970_10_gram9_run0Rows.map Grid.ofRows
private theorem box27970_10_gram9_run0_eq : (box27970_10_gram8_left.bind (run row27970Orientation.signs 32 0x913090a6908360838063a0536072a06276b1a2b170b1b781b26121b0ba906310a3b963b971b4ba7461b36083a753a0536072a062706296b186b176b175b1a2b170b1b781b26163b960b9a1b696a563b471b461b465b39083ba5360b253b143b180b150b1b781b451b031)) = box27970_10_gram9_run0 := by decide +kernel

private def box27970_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram9_run0.bind (run row27970Orientation.signs 21 0x913090a6908360838063a0536072a06276b1a2b170b1b781b26121b0ba906310a3b963b971b4ba7461b3))).map Grid.toRows)
private def box27970_10_gram9_run32 : Option (Grid 12) := box27970_10_gram9_run32Rows.map Grid.ofRows
private theorem box27970_10_gram9_run32_eq : (box27970_10_gram9_run0.bind (run row27970Orientation.signs 21 0x913090a6908360838063a0536072a06276b1a2b170b1b781b26121b0ba906310a3b963b971b4ba7461b3)) = box27970_10_gram9_run32 := by decide +kernel

private theorem box27970_10_gram9_run : box27970_10_gram8_left.bind (run row27970Orientation.signs 53 0x913090a6908360838063a0536072a06276b1a2b170b1b781b26121b0ba906310a3b963b971b4ba7461b36083a753a0536072a062706296b186b176b175b1a2b170b1b781b26163b960b9a1b696a563b471b461b465b39083ba5360b253b143b180b150b1b781b451b031) = box27970_10_gram9_run32 :=
  run_from_eq row27970Orientation.signs 32 21 0x913090a6908360838063a0536072a06276b1a2b170b1b781b26121b0ba906310a3b963b971b4ba7461b36083a753a0536072a062706296b186b176b175b1a2b170b1b781b26163b960b9a1b696a563b471b461b465b39083ba5360b253b143b180b150b1b781b451b031 box27970_10_gram9_run0_eq (box27970_10_gram9_run32_eq)

def box27970_10_gram9 : Tree 12 := .close 53 0x913090a6908360838063a0536072a06276b1a2b170b1b781b26121b0ba906310a3b963b971b4ba7461b36083a753a0536072a062706296b186b176b175b1a2b170b1b781b26163b960b9a1b696a563b471b461b465b39083ba5360b253b143b180b150b1b781b451b031
private theorem box27970_10_gram9_checked : box27970_10_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram9_run (by decide +kernel)

private def box27970_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram8_right.bind (run row27970Orientation.signs 19 0xa062a2b1ba91b261a0b960b9a1b661b4ba7491b361b3a753a053905360b253b150b1b451b031))).map Grid.toRows)
private def box27970_10_gram10_run0 : Option (Grid 12) := box27970_10_gram10_run0Rows.map Grid.ofRows
private theorem box27970_10_gram10_run0_eq : (box27970_10_gram8_right.bind (run row27970Orientation.signs 19 0xa062a2b1ba91b261a0b960b9a1b661b4ba7491b361b3a753a053905360b253b150b1b451b031)) = box27970_10_gram10_run0 := by decide +kernel

private theorem box27970_10_gram10_run : box27970_10_gram8_right.bind (run row27970Orientation.signs 19 0xa062a2b1ba91b261a0b960b9a1b661b4ba7491b361b3a753a053905360b253b150b1b451b031) = box27970_10_gram10_run0 :=
  box27970_10_gram10_run0_eq

def box27970_10_gram10 : Tree 12 := .close 19 0xa062a2b1ba91b261a0b960b9a1b661b4ba7491b361b3a753a053905360b253b150b1b451b031
private theorem box27970_10_gram10_checked : box27970_10_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram10_run (by decide +kernel)

def box27970_10_gram8 : Tree 12 := .split 35 0xa3b9ba63ba53a3b961b3ba63ba53a3b963b996a565b3ba6363b996a565b3ba5363b996a565b363b973b896a565b3b78163b9968565b385938193918385b963b998b391b3b083 1 11 (34837742396194) box27970_10_gram9 box27970_10_gram10
private theorem box27970_10_gram8_checked : box27970_10_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram8_run box27970_10_gram8_left_eq box27970_10_gram8_right_eq box27970_10_gram9_checked box27970_10_gram10_checked

def box27970_10_gram6 : Tree 12 := .split 3 0x80b1b083b031 3 11 (-173455560755301) box27970_10_gram7 box27970_10_gram8
private theorem box27970_10_gram6_checked : box27970_10_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram6_run box27970_10_gram6_left_eq box27970_10_gram6_right_eq box27970_10_gram7_checked box27970_10_gram8_checked

private def box27970_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram5_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_10_gram11_run0 : Option (Grid 12) := box27970_10_gram11_run0Rows.map Grid.ofRows
private theorem box27970_10_gram11_run0_eq : (box27970_10_gram5_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_10_gram11_run0 := by decide +kernel

private theorem box27970_10_gram11_run : box27970_10_gram5_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_10_gram11_run0 :=
  box27970_10_gram11_run0_eq

def box27970_10_gram11 : Tree 12 := .close 1 0xb031
private theorem box27970_10_gram11_checked : box27970_10_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram11_run (by decide +kernel)

def box27970_10_gram5 : Tree 12 := .split 3 0x809198b391b3 1 11 (45269765928138) box27970_10_gram6 box27970_10_gram11
private theorem box27970_10_gram5_checked : box27970_10_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram5_run box27970_10_gram5_left_eq box27970_10_gram5_right_eq box27970_10_gram6_checked box27970_10_gram11_checked

def box27970_10_gram3 : Tree 12 := .split 0 0x0 3 11 (-184920933208459) box27970_10_gram4 box27970_10_gram5
theorem box27970_10_gram3_checked : box27970_10_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram3_run box27970_10_gram3_left_eq box27970_10_gram3_right_eq box27970_10_gram4_checked box27970_10_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
