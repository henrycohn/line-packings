module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram929_right.bind (run row17503Orientation.signs 8 0x619464a961a9a9419031a194a94191a887a18431))).map Grid.toRows)
private def box17503_14_gram975_run0 : Option (Grid 11) := box17503_14_gram975_run0Rows.map Grid.ofRows
private theorem box17503_14_gram975_run0_eq : (box17503_14_gram929_right.bind (run row17503Orientation.signs 8 0x619464a961a9a9419031a194a94191a887a18431)) = box17503_14_gram975_run0 := by decide +kernel

private def box17503_14_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram975_run0.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_14_gram975_run8 : Option (Grid 11) := box17503_14_gram975_run8Rows.map Grid.ofRows
private theorem box17503_14_gram975_run8_eq : (box17503_14_gram975_run0.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_14_gram975_run8 := by decide +kernel

private theorem box17503_14_gram975_run : box17503_14_gram929_right.bind (run row17503Orientation.signs 10 0x619464a961a9a9419031a194a94191a887a18431) = box17503_14_gram975_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x619464a961a9a9419031a194a94191a887a18431 box17503_14_gram975_run0_eq (box17503_14_gram975_run8_eq)

private def box17503_14_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram975_run8 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram975_left : Option (Grid 11) := box17503_14_gram975_leftRows.map Grid.ofRows
private theorem box17503_14_gram975_left_eq : splitChild? row17503Orientation.signs box17503_14_gram975_run8 0 0 8 10 (-176009099206376) false = box17503_14_gram975_left := by decide +kernel

private def box17503_14_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram975_run8 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram975_right : Option (Grid 11) := box17503_14_gram975_rightRows.map Grid.ofRows
private theorem box17503_14_gram975_right_eq : splitChild? row17503Orientation.signs box17503_14_gram975_run8 0 0 8 10 (-176009099206376) true = box17503_14_gram975_right := by decide +kernel

private def box17503_14_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram975_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_14_gram976_run0 : Option (Grid 11) := box17503_14_gram976_run0Rows.map Grid.ofRows
private theorem box17503_14_gram976_run0_eq : (box17503_14_gram975_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_14_gram976_run0 := by decide +kernel

private theorem box17503_14_gram976_run : box17503_14_gram975_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_14_gram976_run0 :=
  box17503_14_gram976_run0_eq

def box17503_14_gram976 : Tree 11 := .close 1 0xa081
private theorem box17503_14_gram976_checked : box17503_14_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram975_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram976_run (by decide +kernel)

private theorem box17503_14_gram977_run : box17503_14_gram975_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram975_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram975_right

private def box17503_14_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram975_right 0 0 1 8 (168629469862829) false).map Grid.toRows)
private def box17503_14_gram977_left : Option (Grid 11) := box17503_14_gram977_leftRows.map Grid.ofRows
private theorem box17503_14_gram977_left_eq : splitChild? row17503Orientation.signs box17503_14_gram975_right 0 0 1 8 (168629469862829) false = box17503_14_gram977_left := by decide +kernel

private def box17503_14_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram975_right 0 0 1 8 (168629469862829) true).map Grid.toRows)
private def box17503_14_gram977_right : Option (Grid 11) := box17503_14_gram977_rightRows.map Grid.ofRows
private theorem box17503_14_gram977_right_eq : splitChild? row17503Orientation.signs box17503_14_gram975_right 0 0 1 8 (168629469862829) true = box17503_14_gram977_right := by decide +kernel

private def box17503_14_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram977_left.bind (run row17503Orientation.signs 8 0x32105198429695a354a354a192a1438121a0a31053a851a8a398a098718384a1a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram978_run0 : Option (Grid 11) := box17503_14_gram978_run0Rows.map Grid.ofRows
private theorem box17503_14_gram978_run0_eq : (box17503_14_gram977_left.bind (run row17503Orientation.signs 8 0x32105198429695a354a354a192a1438121a0a31053a851a8a398a098718384a1a3819381a08190818031)) = box17503_14_gram978_run0 := by decide +kernel

private def box17503_14_gram978_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram978_run0.bind (run row17503Orientation.signs 8 0x32105198429695a354a354a192a1438121a0a31053a851a8a398))).map Grid.toRows)
private def box17503_14_gram978_run8 : Option (Grid 11) := box17503_14_gram978_run8Rows.map Grid.ofRows
private theorem box17503_14_gram978_run8_eq : (box17503_14_gram978_run0.bind (run row17503Orientation.signs 8 0x32105198429695a354a354a192a1438121a0a31053a851a8a398)) = box17503_14_gram978_run8 := by decide +kernel

private def box17503_14_gram978_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram978_run8.bind (run row17503Orientation.signs 5 0x32105198429695a354a3))).map Grid.toRows)
private def box17503_14_gram978_run16 : Option (Grid 11) := box17503_14_gram978_run16Rows.map Grid.ofRows
private theorem box17503_14_gram978_run16_eq : (box17503_14_gram978_run8.bind (run row17503Orientation.signs 5 0x32105198429695a354a3)) = box17503_14_gram978_run16 := by decide +kernel

private theorem box17503_14_gram978_run : box17503_14_gram977_left.bind (run row17503Orientation.signs 21 0x32105198429695a354a354a192a1438121a0a31053a851a8a398a098718384a1a3819381a08190818031) = box17503_14_gram978_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x32105198429695a354a354a192a1438121a0a31053a851a8a398a098718384a1a3819381a08190818031 box17503_14_gram978_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x32105198429695a354a354a192a1438121a0a31053a851a8a398 box17503_14_gram978_run8_eq (box17503_14_gram978_run16_eq))

private def box17503_14_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram978_run16 0 0 1 10 (114701792709284) false).map Grid.toRows)
private def box17503_14_gram978_left : Option (Grid 11) := box17503_14_gram978_leftRows.map Grid.ofRows
private theorem box17503_14_gram978_left_eq : splitChild? row17503Orientation.signs box17503_14_gram978_run16 0 0 1 10 (114701792709284) false = box17503_14_gram978_left := by decide +kernel

private def box17503_14_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram978_run16 0 0 1 10 (114701792709284) true).map Grid.toRows)
private def box17503_14_gram978_right : Option (Grid 11) := box17503_14_gram978_rightRows.map Grid.ofRows
private theorem box17503_14_gram978_right_eq : splitChild? row17503Orientation.signs box17503_14_gram978_run16 0 0 1 10 (114701792709284) true = box17503_14_gram978_right := by decide +kernel

private def box17503_14_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram978_left.bind (run row17503Orientation.signs 8 0x715275a172612130321061a932a851a85198a29682a5a28595a3824384a192a142a1a671a2514251a94121a0a210))).map Grid.toRows)
private def box17503_14_gram979_run0 : Option (Grid 11) := box17503_14_gram979_run0Rows.map Grid.ofRows
private theorem box17503_14_gram979_run0_eq : (box17503_14_gram978_left.bind (run row17503Orientation.signs 8 0x715275a172612130321061a932a851a85198a29682a5a28595a3824384a192a142a1a671a2514251a94121a0a210)) = box17503_14_gram979_run0 := by decide +kernel

private def box17503_14_gram979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram979_run0.bind (run row17503Orientation.signs 8 0x715275a172612130321061a932a851a85198a29682a5a28595a3824384a1))).map Grid.toRows)
private def box17503_14_gram979_run8 : Option (Grid 11) := box17503_14_gram979_run8Rows.map Grid.ofRows
private theorem box17503_14_gram979_run8_eq : (box17503_14_gram979_run0.bind (run row17503Orientation.signs 8 0x715275a172612130321061a932a851a85198a29682a5a28595a3824384a1)) = box17503_14_gram979_run8 := by decide +kernel

private def box17503_14_gram979_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram979_run8.bind (run row17503Orientation.signs 7 0x715275a172612130321061a932a8))).map Grid.toRows)
private def box17503_14_gram979_run16 : Option (Grid 11) := box17503_14_gram979_run16Rows.map Grid.ofRows
private theorem box17503_14_gram979_run16_eq : (box17503_14_gram979_run8.bind (run row17503Orientation.signs 7 0x715275a172612130321061a932a8)) = box17503_14_gram979_run16 := by decide +kernel

private theorem box17503_14_gram979_run : box17503_14_gram978_left.bind (run row17503Orientation.signs 23 0x715275a172612130321061a932a851a85198a29682a5a28595a3824384a192a142a1a671a2514251a94121a0a210) = box17503_14_gram979_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x715275a172612130321061a932a851a85198a29682a5a28595a3824384a192a142a1a671a2514251a94121a0a210 box17503_14_gram979_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x715275a172612130321061a932a851a85198a29682a5a28595a3824384a1 box17503_14_gram979_run8_eq (box17503_14_gram979_run16_eq))

def box17503_14_gram979 : Tree 11 := .close 23 0x715275a172612130321061a932a851a85198a29682a5a28595a3824384a192a142a1a671a2514251a94121a0a210
private theorem box17503_14_gram979_checked : box17503_14_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram978_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram979_run (by decide +kernel)

private def box17503_14_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram978_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram980_run0 : Option (Grid 11) := box17503_14_gram980_run0Rows.map Grid.ofRows
private theorem box17503_14_gram980_run0_eq : (box17503_14_gram978_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram980_run0 := by decide +kernel

private theorem box17503_14_gram980_run : box17503_14_gram978_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram980_run0 :=
  box17503_14_gram980_run0_eq

def box17503_14_gram980 : Tree 11 := .close 1 0x91a8
private theorem box17503_14_gram980_checked : box17503_14_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram978_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram980_run (by decide +kernel)

def box17503_14_gram978 : Tree 11 := .split 21 0x32105198429695a354a354a192a1438121a0a31053a851a8a398a098718384a1a3819381a08190818031 1 10 (114701792709284) box17503_14_gram979 box17503_14_gram980
private theorem box17503_14_gram978_checked : box17503_14_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram977_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram978_run box17503_14_gram978_left_eq box17503_14_gram978_right_eq box17503_14_gram979_checked box17503_14_gram980_checked

private def box17503_14_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram977_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_14_gram981_run0 : Option (Grid 11) := box17503_14_gram981_run0Rows.map Grid.ofRows
private theorem box17503_14_gram981_run0_eq : (box17503_14_gram977_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_14_gram981_run0 := by decide +kernel

private theorem box17503_14_gram981_run : box17503_14_gram977_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_14_gram981_run0 :=
  box17503_14_gram981_run0_eq

def box17503_14_gram981 : Tree 11 := .close 1 0xa081
private theorem box17503_14_gram981_checked : box17503_14_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram977_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram981_run (by decide +kernel)

def box17503_14_gram977 : Tree 11 := .split 0 0x0 1 8 (168629469862829) box17503_14_gram978 box17503_14_gram981
private theorem box17503_14_gram977_checked : box17503_14_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram975_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram977_run box17503_14_gram977_left_eq box17503_14_gram977_right_eq box17503_14_gram978_checked box17503_14_gram981_checked

def box17503_14_gram975 : Tree 11 := .split 10 0x619464a961a9a9419031a194a94191a887a18431 8 10 (-176009099206376) box17503_14_gram976 box17503_14_gram977
theorem box17503_14_gram975_checked : box17503_14_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram929_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram975_run box17503_14_gram975_left_eq box17503_14_gram975_right_eq box17503_14_gram976_checked box17503_14_gram977_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
