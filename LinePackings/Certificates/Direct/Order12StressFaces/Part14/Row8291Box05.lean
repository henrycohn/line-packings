module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box8291_5_start : Option (Grid 12) := box8291_5_startRows.map Grid.ofRows
private theorem box8291_5_start_eq : (some (angleStart row8291Pattern row8291Cuts (205635062673177, 206004498580110))) = box8291_5_start := by decide +kernel

private def box8291_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_start.bind (run row8291Orientation.signs 12 0x402121403210402187a9b4a892a682a651a4a8648341a041))).map Grid.toRows)
private def box8291_5_gram0_run0 : Option (Grid 12) := box8291_5_gram0_run0Rows.map Grid.ofRows
private theorem box8291_5_gram0_run0_eq : (box8291_5_start.bind (run row8291Orientation.signs 12 0x402121403210402187a9b4a892a682a651a4a8648341a041)) = box8291_5_gram0_run0 := by decide +kernel

private theorem box8291_5_gram0_run : box8291_5_start.bind (run row8291Orientation.signs 12 0x402121403210402187a9b4a892a682a651a4a8648341a041) = box8291_5_gram0_run0 :=
  box8291_5_gram0_run0_eq

private def box8291_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram0_run0 0 0 0 6 (112494026408898) false).map Grid.toRows)
private def box8291_5_gram0_left : Option (Grid 12) := box8291_5_gram0_leftRows.map Grid.ofRows
private theorem box8291_5_gram0_left_eq : splitChild? row8291Orientation.signs box8291_5_gram0_run0 0 0 0 6 (112494026408898) false = box8291_5_gram0_left := by decide +kernel

private def box8291_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram0_run0 0 0 0 6 (112494026408898) true).map Grid.toRows)
private def box8291_5_gram0_right : Option (Grid 12) := box8291_5_gram0_rightRows.map Grid.ofRows
private theorem box8291_5_gram0_right_eq : splitChild? row8291Orientation.signs box8291_5_gram0_run0 0 0 0 6 (112494026408898) true = box8291_5_gram0_right := by decide +kernel

private theorem box8291_5_gram1_run : box8291_5_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_5_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_5_gram0_left

private def box8291_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram0_left 0 0 0 4 (78765876866771) false).map Grid.toRows)
private def box8291_5_gram1_left : Option (Grid 12) := box8291_5_gram1_leftRows.map Grid.ofRows
private theorem box8291_5_gram1_left_eq : splitChild? row8291Orientation.signs box8291_5_gram0_left 0 0 0 4 (78765876866771) false = box8291_5_gram1_left := by decide +kernel

private def box8291_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram0_left 0 0 0 4 (78765876866771) true).map Grid.toRows)
private def box8291_5_gram1_right : Option (Grid 12) := box8291_5_gram1_rightRows.map Grid.ofRows
private theorem box8291_5_gram1_right_eq : splitChild? row8291Orientation.signs box8291_5_gram0_left 0 0 0 4 (78765876866771) true = box8291_5_gram1_right := by decide +kernel

private def box8291_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram1_left.bind (run row8291Orientation.signs 2 0x90418041))).map Grid.toRows)
private def box8291_5_gram2_run0 : Option (Grid 12) := box8291_5_gram2_run0Rows.map Grid.ofRows
private theorem box8291_5_gram2_run0_eq : (box8291_5_gram1_left.bind (run row8291Orientation.signs 2 0x90418041)) = box8291_5_gram2_run0 := by decide +kernel

private theorem box8291_5_gram2_run : box8291_5_gram1_left.bind (run row8291Orientation.signs 2 0x90418041) = box8291_5_gram2_run0 :=
  box8291_5_gram2_run0_eq

private def box8291_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram2_run0 0 0 0 6 (65738790323292) false).map Grid.toRows)
private def box8291_5_gram2_left : Option (Grid 12) := box8291_5_gram2_leftRows.map Grid.ofRows
private theorem box8291_5_gram2_left_eq : splitChild? row8291Orientation.signs box8291_5_gram2_run0 0 0 0 6 (65738790323292) false = box8291_5_gram2_left := by decide +kernel

private def box8291_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram2_run0 0 0 0 6 (65738790323292) true).map Grid.toRows)
private def box8291_5_gram2_right : Option (Grid 12) := box8291_5_gram2_rightRows.map Grid.ofRows
private theorem box8291_5_gram2_right_eq : splitChild? row8291Orientation.signs box8291_5_gram2_run0 0 0 0 6 (65738790323292) true = box8291_5_gram2_right := by decide +kernel

private def box8291_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064))).map Grid.toRows)
private def box8291_5_gram3_run0 : Option (Grid 12) := box8291_5_gram3_run0Rows.map Grid.ofRows
private theorem box8291_5_gram3_run0_eq : (box8291_5_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064)) = box8291_5_gram3_run0 := by decide +kernel

private theorem box8291_5_gram3_run : box8291_5_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064) = box8291_5_gram3_run0 :=
  box8291_5_gram3_run0_eq

def box8291_5_gram3 : Tree 12 := .close 4 0x40a6a096a0869064
private theorem box8291_5_gram3_checked : box8291_5_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_5_gram3_run (by decide +kernel)

private def box8291_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062))).map Grid.toRows)
private def box8291_5_gram4_run0 : Option (Grid 12) := box8291_5_gram4_run0Rows.map Grid.ofRows
private theorem box8291_5_gram4_run0_eq : (box8291_5_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062)) = box8291_5_gram4_run0 := by decide +kernel

private theorem box8291_5_gram4_run : box8291_5_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062) = box8291_5_gram4_run0 :=
  box8291_5_gram4_run0_eq

private def box8291_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram4_run0 0 0 0 4 (48874715552228) false).map Grid.toRows)
private def box8291_5_gram4_left : Option (Grid 12) := box8291_5_gram4_leftRows.map Grid.ofRows
private theorem box8291_5_gram4_left_eq : splitChild? row8291Orientation.signs box8291_5_gram4_run0 0 0 0 4 (48874715552228) false = box8291_5_gram4_left := by decide +kernel

private def box8291_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram4_run0 0 0 0 4 (48874715552228) true).map Grid.toRows)
private def box8291_5_gram4_right : Option (Grid 12) := box8291_5_gram4_rightRows.map Grid.ofRows
private theorem box8291_5_gram4_right_eq : splitChild? row8291Orientation.signs box8291_5_gram4_run0 0 0 0 4 (48874715552228) true = box8291_5_gram4_right := by decide +kernel

private def box8291_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram4_left.bind (run row8291Orientation.signs 14 0x31808130831083a680a6a064a361a3206320a0848064804132404310))).map Grid.toRows)
private def box8291_5_gram5_run0 : Option (Grid 12) := box8291_5_gram5_run0Rows.map Grid.ofRows
private theorem box8291_5_gram5_run0_eq : (box8291_5_gram4_left.bind (run row8291Orientation.signs 14 0x31808130831083a680a6a064a361a3206320a0848064804132404310)) = box8291_5_gram5_run0 := by decide +kernel

private theorem box8291_5_gram5_run : box8291_5_gram4_left.bind (run row8291Orientation.signs 14 0x31808130831083a680a6a064a361a3206320a0848064804132404310) = box8291_5_gram5_run0 :=
  box8291_5_gram5_run0_eq

def box8291_5_gram5 : Tree 12 := .close 14 0x31808130831083a680a6a064a361a3206320a0848064804132404310
private theorem box8291_5_gram5_checked : box8291_5_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_5_gram5_run (by decide +kernel)

private def box8291_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram4_right.bind (run row8291Orientation.signs 6 0x109690869084608480648041))).map Grid.toRows)
private def box8291_5_gram6_run0 : Option (Grid 12) := box8291_5_gram6_run0Rows.map Grid.ofRows
private theorem box8291_5_gram6_run0_eq : (box8291_5_gram4_right.bind (run row8291Orientation.signs 6 0x109690869084608480648041)) = box8291_5_gram6_run0 := by decide +kernel

private theorem box8291_5_gram6_run : box8291_5_gram4_right.bind (run row8291Orientation.signs 6 0x109690869084608480648041) = box8291_5_gram6_run0 :=
  box8291_5_gram6_run0_eq

def box8291_5_gram6 : Tree 12 := .close 6 0x109690869084608480648041
private theorem box8291_5_gram6_checked : box8291_5_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_5_gram6_run (by decide +kernel)

def box8291_5_gram4 : Tree 12 := .split 2 0x80a68062 0 4 (48874715552228) box8291_5_gram5 box8291_5_gram6
private theorem box8291_5_gram4_checked : box8291_5_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_5_gram4_run box8291_5_gram4_left_eq box8291_5_gram4_right_eq box8291_5_gram5_checked box8291_5_gram6_checked

def box8291_5_gram2 : Tree 12 := .split 2 0x90418041 0 6 (65738790323292) box8291_5_gram3 box8291_5_gram4
private theorem box8291_5_gram2_checked : box8291_5_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_5_gram2_run box8291_5_gram2_left_eq box8291_5_gram2_right_eq box8291_5_gram3_checked box8291_5_gram4_checked

private def box8291_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram1_right.bind (run row8291Orientation.signs 32 0x742074b872b882b7b287829672b5b2a542a58294b2437243704392614031879072902190754032404310b487b38783a6a28642a55074704354a250a29042926190618041403187908290a340834021406310431090a860a880a6a286a086908682949084704392616341804140312140431060a8804140314310))).map Grid.toRows)
private def box8291_5_gram7_run0 : Option (Grid 12) := box8291_5_gram7_run0Rows.map Grid.ofRows
private theorem box8291_5_gram7_run0_eq : (box8291_5_gram1_right.bind (run row8291Orientation.signs 32 0x742074b872b882b7b287829672b5b2a542a58294b2437243704392614031879072902190754032404310b487b38783a6a28642a55074704354a250a29042926190618041403187908290a340834021406310431090a860a880a6a286a086908682949084704392616341804140312140431060a8804140314310)) = box8291_5_gram7_run0 := by decide +kernel

private def box8291_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram7_run0.bind (run row8291Orientation.signs 29 0x742074b872b882b7b287829672b5b2a542a58294b2437243704392614031879072902190754032404310b487b38783a6a28642a55074704354a2))).map Grid.toRows)
private def box8291_5_gram7_run32 : Option (Grid 12) := box8291_5_gram7_run32Rows.map Grid.ofRows
private theorem box8291_5_gram7_run32_eq : (box8291_5_gram7_run0.bind (run row8291Orientation.signs 29 0x742074b872b882b7b287829672b5b2a542a58294b2437243704392614031879072902190754032404310b487b38783a6a28642a55074704354a2)) = box8291_5_gram7_run32 := by decide +kernel

private theorem box8291_5_gram7_run : box8291_5_gram1_right.bind (run row8291Orientation.signs 61 0x742074b872b882b7b287829672b5b2a542a58294b2437243704392614031879072902190754032404310b487b38783a6a28642a55074704354a250a29042926190618041403187908290a340834021406310431090a860a880a6a286a086908682949084704392616341804140312140431060a8804140314310) = box8291_5_gram7_run32 :=
  run_from_eq row8291Orientation.signs 32 29 0x742074b872b882b7b287829672b5b2a542a58294b2437243704392614031879072902190754032404310b487b38783a6a28642a55074704354a250a29042926190618041403187908290a340834021406310431090a860a880a6a286a086908682949084704392616341804140312140431060a8804140314310 box8291_5_gram7_run0_eq (box8291_5_gram7_run32_eq)

def box8291_5_gram7 : Tree 12 := .close 61 0x742074b872b882b7b287829672b5b2a542a58294b2437243704392614031879072902190754032404310b487b38783a6a28642a55074704354a250a29042926190618041403187908290a340834021406310431090a860a880a6a286a086908682949084704392616341804140312140431060a8804140314310
private theorem box8291_5_gram7_checked : box8291_5_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_5_gram7_run (by decide +kernel)

def box8291_5_gram1 : Tree 12 := .split 0 0x0 0 4 (78765876866771) box8291_5_gram2 box8291_5_gram7
private theorem box8291_5_gram1_checked : box8291_5_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_5_gram1_run box8291_5_gram1_left_eq box8291_5_gram1_right_eq box8291_5_gram2_checked box8291_5_gram7_checked

private def box8291_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram0_right.bind (run row8291Orientation.signs 1 0x4061))).map Grid.toRows)
private def box8291_5_gram8_run0 : Option (Grid 12) := box8291_5_gram8_run0Rows.map Grid.ofRows
private theorem box8291_5_gram8_run0_eq : (box8291_5_gram0_right.bind (run row8291Orientation.signs 1 0x4061)) = box8291_5_gram8_run0 := by decide +kernel

private theorem box8291_5_gram8_run : box8291_5_gram0_right.bind (run row8291Orientation.signs 1 0x4061) = box8291_5_gram8_run0 :=
  box8291_5_gram8_run0_eq

private def box8291_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram8_run0 0 0 0 4 (76251439461877) false).map Grid.toRows)
private def box8291_5_gram8_left : Option (Grid 12) := box8291_5_gram8_leftRows.map Grid.ofRows
private theorem box8291_5_gram8_left_eq : splitChild? row8291Orientation.signs box8291_5_gram8_run0 0 0 0 4 (76251439461877) false = box8291_5_gram8_left := by decide +kernel

private def box8291_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram8_run0 0 0 0 4 (76251439461877) true).map Grid.toRows)
private def box8291_5_gram8_right : Option (Grid 12) := box8291_5_gram8_rightRows.map Grid.ofRows
private theorem box8291_5_gram8_right_eq : splitChild? row8291Orientation.signs box8291_5_gram8_run0 0 0 0 4 (76251439461877) true = box8291_5_gram8_right := by decide +kernel

private theorem box8291_5_gram9_run : box8291_5_gram8_left.bind (run row8291Orientation.signs 0 0x0) = box8291_5_gram8_left :=
  run_from_zero row8291Orientation.signs 0 box8291_5_gram8_left

private def box8291_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram8_left 0 0 0 6 (159249262494504) false).map Grid.toRows)
private def box8291_5_gram9_left : Option (Grid 12) := box8291_5_gram9_leftRows.map Grid.ofRows
private theorem box8291_5_gram9_left_eq : splitChild? row8291Orientation.signs box8291_5_gram8_left 0 0 0 6 (159249262494504) false = box8291_5_gram9_left := by decide +kernel

private def box8291_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram8_left 0 0 0 6 (159249262494504) true).map Grid.toRows)
private def box8291_5_gram9_right : Option (Grid 12) := box8291_5_gram9_rightRows.map Grid.ofRows
private theorem box8291_5_gram9_right_eq : splitChild? row8291Orientation.signs box8291_5_gram8_left 0 0 0 6 (159249262494504) true = box8291_5_gram9_right := by decide +kernel

private def box8291_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram9_left.bind (run row8291Orientation.signs 1 0x9062))).map Grid.toRows)
private def box8291_5_gram10_run0 : Option (Grid 12) := box8291_5_gram10_run0Rows.map Grid.ofRows
private theorem box8291_5_gram10_run0_eq : (box8291_5_gram9_left.bind (run row8291Orientation.signs 1 0x9062)) = box8291_5_gram10_run0 := by decide +kernel

private theorem box8291_5_gram10_run : box8291_5_gram9_left.bind (run row8291Orientation.signs 1 0x9062) = box8291_5_gram10_run0 :=
  box8291_5_gram10_run0_eq

private def box8291_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram10_run0 0 0 0 4 (47617496849781) false).map Grid.toRows)
private def box8291_5_gram10_left : Option (Grid 12) := box8291_5_gram10_leftRows.map Grid.ofRows
private theorem box8291_5_gram10_left_eq : splitChild? row8291Orientation.signs box8291_5_gram10_run0 0 0 0 4 (47617496849781) false = box8291_5_gram10_left := by decide +kernel

private def box8291_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram10_run0 0 0 0 4 (47617496849781) true).map Grid.toRows)
private def box8291_5_gram10_right : Option (Grid 12) := box8291_5_gram10_rightRows.map Grid.ofRows
private theorem box8291_5_gram10_right_eq : splitChild? row8291Orientation.signs box8291_5_gram10_run0 0 0 0 4 (47617496849781) true = box8291_5_gram10_right := by decide +kernel

private def box8291_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram10_left.bind (run row8291Orientation.signs 5 0x70312130714332404310))).map Grid.toRows)
private def box8291_5_gram11_run0 : Option (Grid 12) := box8291_5_gram11_run0Rows.map Grid.ofRows
private theorem box8291_5_gram11_run0_eq : (box8291_5_gram10_left.bind (run row8291Orientation.signs 5 0x70312130714332404310)) = box8291_5_gram11_run0 := by decide +kernel

private theorem box8291_5_gram11_run : box8291_5_gram10_left.bind (run row8291Orientation.signs 5 0x70312130714332404310) = box8291_5_gram11_run0 :=
  box8291_5_gram11_run0_eq

private def box8291_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram11_run0 0 0 0 6 (135871644451701) false).map Grid.toRows)
private def box8291_5_gram11_left : Option (Grid 12) := box8291_5_gram11_leftRows.map Grid.ofRows
private theorem box8291_5_gram11_left_eq : splitChild? row8291Orientation.signs box8291_5_gram11_run0 0 0 0 6 (135871644451701) false = box8291_5_gram11_left := by decide +kernel

private def box8291_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram11_run0 0 0 0 6 (135871644451701) true).map Grid.toRows)
private def box8291_5_gram11_right : Option (Grid 12) := box8291_5_gram11_rightRows.map Grid.ofRows
private theorem box8291_5_gram11_right_eq : splitChild? row8291Orientation.signs box8291_5_gram11_run0 0 0 0 6 (135871644451701) true = box8291_5_gram11_right := by decide +kernel

private def box8291_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram11_left.bind (run row8291Orientation.signs 32 0x754075b874b854a850a885b7506285a054a087a965a885b780a6a076769185a0a7407540713087a97043703154a0a7407130706450a276a976987096a2869084a7408740824080a68296a06492619260a09890648062))).map Grid.toRows)
private def box8291_5_gram12_run0 : Option (Grid 12) := box8291_5_gram12_run0Rows.map Grid.ofRows
private theorem box8291_5_gram12_run0_eq : (box8291_5_gram11_left.bind (run row8291Orientation.signs 32 0x754075b874b854a850a885b7506285a054a087a965a885b780a6a076769185a0a7407540713087a97043703154a0a7407130706450a276a976987096a2869084a7408740824080a68296a06492619260a09890648062)) = box8291_5_gram12_run0 := by decide +kernel

private def box8291_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram12_run0.bind (run row8291Orientation.signs 11 0x754075b874b854a850a885b7506285a054a087a965a8))).map Grid.toRows)
private def box8291_5_gram12_run32 : Option (Grid 12) := box8291_5_gram12_run32Rows.map Grid.ofRows
private theorem box8291_5_gram12_run32_eq : (box8291_5_gram12_run0.bind (run row8291Orientation.signs 11 0x754075b874b854a850a885b7506285a054a087a965a8)) = box8291_5_gram12_run32 := by decide +kernel

private theorem box8291_5_gram12_run : box8291_5_gram11_left.bind (run row8291Orientation.signs 43 0x754075b874b854a850a885b7506285a054a087a965a885b780a6a076769185a0a7407540713087a97043703154a0a7407130706450a276a976987096a2869084a7408740824080a68296a06492619260a09890648062) = box8291_5_gram12_run32 :=
  run_from_eq row8291Orientation.signs 32 11 0x754075b874b854a850a885b7506285a054a087a965a885b780a6a076769185a0a7407540713087a97043703154a0a7407130706450a276a976987096a2869084a7408740824080a68296a06492619260a09890648062 box8291_5_gram12_run0_eq (box8291_5_gram12_run32_eq)

def box8291_5_gram12 : Tree 12 := .close 43 0x754075b874b854a850a885b7506285a054a087a965a885b780a6a076769185a0a7407540713087a97043703154a0a7407130706450a276a976987096a2869084a7408740824080a68296a06492619260a09890648062
private theorem box8291_5_gram12_checked : box8291_5_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box8291_5_gram12_run (by decide +kernel)

private def box8291_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram11_right.bind (run row8291Orientation.signs 10 0xa286806282949261926080a690a4a06490625062))).map Grid.toRows)
private def box8291_5_gram13_run0 : Option (Grid 12) := box8291_5_gram13_run0Rows.map Grid.ofRows
private theorem box8291_5_gram13_run0_eq : (box8291_5_gram11_right.bind (run row8291Orientation.signs 10 0xa286806282949261926080a690a4a06490625062)) = box8291_5_gram13_run0 := by decide +kernel

private theorem box8291_5_gram13_run : box8291_5_gram11_right.bind (run row8291Orientation.signs 10 0xa286806282949261926080a690a4a06490625062) = box8291_5_gram13_run0 :=
  box8291_5_gram13_run0_eq

private def box8291_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram13_run0 0 0 0 4 (33300525543733) false).map Grid.toRows)
private def box8291_5_gram13_left : Option (Grid 12) := box8291_5_gram13_leftRows.map Grid.ofRows
private theorem box8291_5_gram13_left_eq : splitChild? row8291Orientation.signs box8291_5_gram13_run0 0 0 0 4 (33300525543733) false = box8291_5_gram13_left := by decide +kernel

private def box8291_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram13_run0 0 0 0 4 (33300525543733) true).map Grid.toRows)
private def box8291_5_gram13_right : Option (Grid 12) := box8291_5_gram13_rightRows.map Grid.ofRows
private theorem box8291_5_gram13_right_eq : splitChild? row8291Orientation.signs box8291_5_gram13_run0 0 0 0 4 (33300525543733) true = box8291_5_gram13_right := by decide +kernel

private def box8291_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram13_left.bind (run row8291Orientation.signs 18 0x652065a850a885b785a0754087a9a06454a250a2a780a098a28690648064704382404310))).map Grid.toRows)
private def box8291_5_gram14_run0 : Option (Grid 12) := box8291_5_gram14_run0Rows.map Grid.ofRows
private theorem box8291_5_gram14_run0_eq : (box8291_5_gram13_left.bind (run row8291Orientation.signs 18 0x652065a850a885b785a0754087a9a06454a250a2a780a098a28690648064704382404310)) = box8291_5_gram14_run0 := by decide +kernel

private theorem box8291_5_gram14_run : box8291_5_gram13_left.bind (run row8291Orientation.signs 18 0x652065a850a885b785a0754087a9a06454a250a2a780a098a28690648064704382404310) = box8291_5_gram14_run0 :=
  box8291_5_gram14_run0_eq

def box8291_5_gram14 : Tree 12 := .close 18 0x652065a850a885b785a0754087a9a06454a250a2a780a098a28690648064704382404310
private theorem box8291_5_gram14_checked : box8291_5_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box8291_5_gram14_run (by decide +kernel)

private def box8291_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram13_right.bind (run row8291Orientation.signs 27 0x605265a850a8a09885b780a6a0769084507454a2806276917690874075407140a286829490745074704354a280629261824021404310))).map Grid.toRows)
private def box8291_5_gram15_run0 : Option (Grid 12) := box8291_5_gram15_run0Rows.map Grid.ofRows
private theorem box8291_5_gram15_run0_eq : (box8291_5_gram13_right.bind (run row8291Orientation.signs 27 0x605265a850a8a09885b780a6a0769084507454a2806276917690874075407140a286829490745074704354a280629261824021404310)) = box8291_5_gram15_run0 := by decide +kernel

private theorem box8291_5_gram15_run : box8291_5_gram13_right.bind (run row8291Orientation.signs 27 0x605265a850a8a09885b780a6a0769084507454a2806276917690874075407140a286829490745074704354a280629261824021404310) = box8291_5_gram15_run0 :=
  box8291_5_gram15_run0_eq

def box8291_5_gram15 : Tree 12 := .close 27 0x605265a850a8a09885b780a6a0769084507454a2806276917690874075407140a286829490745074704354a280629261824021404310
private theorem box8291_5_gram15_checked : box8291_5_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box8291_5_gram15_run (by decide +kernel)

def box8291_5_gram13 : Tree 12 := .split 10 0xa286806282949261926080a690a4a06490625062 0 4 (33300525543733) box8291_5_gram14 box8291_5_gram15
private theorem box8291_5_gram13_checked : box8291_5_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_5_gram13_run box8291_5_gram13_left_eq box8291_5_gram13_right_eq box8291_5_gram14_checked box8291_5_gram15_checked

def box8291_5_gram11 : Tree 12 := .split 5 0x70312130714332404310 0 6 (135871644451701) box8291_5_gram12 box8291_5_gram13
private theorem box8291_5_gram11_checked : box8291_5_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box8291_5_gram11_run box8291_5_gram11_left_eq box8291_5_gram11_right_eq box8291_5_gram12_checked box8291_5_gram13_checked

private def box8291_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram10_right.bind (run row8291Orientation.signs 31 0x652065a850a8a09885b750a2a052a0429042754087a942a5507454a250a2a792806272407230a098a2868294704380629042829192618041324021404310))).map Grid.toRows)
private def box8291_5_gram16_run0 : Option (Grid 12) := box8291_5_gram16_run0Rows.map Grid.ofRows
private theorem box8291_5_gram16_run0_eq : (box8291_5_gram10_right.bind (run row8291Orientation.signs 31 0x652065a850a8a09885b750a2a052a0429042754087a942a5507454a250a2a792806272407230a098a2868294704380629042829192618041324021404310)) = box8291_5_gram16_run0 := by decide +kernel

private theorem box8291_5_gram16_run : box8291_5_gram10_right.bind (run row8291Orientation.signs 31 0x652065a850a8a09885b750a2a052a0429042754087a942a5507454a250a2a792806272407230a098a2868294704380629042829192618041324021404310) = box8291_5_gram16_run0 :=
  box8291_5_gram16_run0_eq

def box8291_5_gram16 : Tree 12 := .close 31 0x652065a850a8a09885b750a2a052a0429042754087a942a5507454a250a2a792806272407230a098a2868294704380629042829192618041324021404310
private theorem box8291_5_gram16_checked : box8291_5_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box8291_5_gram16_run (by decide +kernel)

def box8291_5_gram10 : Tree 12 := .split 1 0x9062 0 4 (47617496849781) box8291_5_gram11 box8291_5_gram16
private theorem box8291_5_gram10_checked : box8291_5_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box8291_5_gram10_run box8291_5_gram10_left_eq box8291_5_gram10_right_eq box8291_5_gram11_checked box8291_5_gram16_checked

private def box8291_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram9_right.bind (run row8291Orientation.signs 32 0xa286928642a5714382904310a28680949062604242a58290a2869286809490628290928680949062829092868094906282909286809490628290926090849062926080a690a48094a06490626320))).map Grid.toRows)
private def box8291_5_gram17_run0 : Option (Grid 12) := box8291_5_gram17_run0Rows.map Grid.ofRows
private theorem box8291_5_gram17_run0_eq : (box8291_5_gram9_right.bind (run row8291Orientation.signs 32 0xa286928642a5714382904310a28680949062604242a58290a2869286809490628290928680949062829092868094906282909286809490628290926090849062926080a690a48094a06490626320)) = box8291_5_gram17_run0 := by decide +kernel

private def box8291_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram17_run0.bind (run row8291Orientation.signs 7 0xa286928642a5714382904310a286))).map Grid.toRows)
private def box8291_5_gram17_run32 : Option (Grid 12) := box8291_5_gram17_run32Rows.map Grid.ofRows
private theorem box8291_5_gram17_run32_eq : (box8291_5_gram17_run0.bind (run row8291Orientation.signs 7 0xa286928642a5714382904310a286)) = box8291_5_gram17_run32 := by decide +kernel

private theorem box8291_5_gram17_run : box8291_5_gram9_right.bind (run row8291Orientation.signs 39 0xa286928642a5714382904310a28680949062604242a58290a2869286809490628290928680949062829092868094906282909286809490628290926090849062926080a690a48094a06490626320) = box8291_5_gram17_run32 :=
  run_from_eq row8291Orientation.signs 32 7 0xa286928642a5714382904310a28680949062604242a58290a2869286809490628290928680949062829092868094906282909286809490628290926090849062926080a690a48094a06490626320 box8291_5_gram17_run0_eq (box8291_5_gram17_run32_eq)

private def box8291_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram17_run32 0 0 0 4 (43580882643652) false).map Grid.toRows)
private def box8291_5_gram17_left : Option (Grid 12) := box8291_5_gram17_leftRows.map Grid.ofRows
private theorem box8291_5_gram17_left_eq : splitChild? row8291Orientation.signs box8291_5_gram17_run32 0 0 0 4 (43580882643652) false = box8291_5_gram17_left := by decide +kernel

private def box8291_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_5_gram17_run32 0 0 0 4 (43580882643652) true).map Grid.toRows)
private def box8291_5_gram17_right : Option (Grid 12) := box8291_5_gram17_rightRows.map Grid.ofRows
private theorem box8291_5_gram17_right_eq : splitChild? row8291Orientation.signs box8291_5_gram17_run32 0 0 0 4 (43580882643652) true = box8291_5_gram17_right := by decide +kernel

private def box8291_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram17_left.bind (run row8291Orientation.signs 32 0x85b785a687b585a2653285a07540534082403240652087a985b753b7a28642a58094507482647054704354a250a2a792b3426342a04290424321754082407240324021402130432087a9a2869286b2a542a550a48294809454a250a2a79290428240724032407230a098a286928642a582948094704390427031824032404310))).map Grid.toRows)
private def box8291_5_gram18_run0 : Option (Grid 12) := box8291_5_gram18_run0Rows.map Grid.ofRows
private theorem box8291_5_gram18_run0_eq : (box8291_5_gram17_left.bind (run row8291Orientation.signs 32 0x85b785a687b585a2653285a07540534082403240652087a985b753b7a28642a58094507482647054704354a250a2a792b3426342a04290424321754082407240324021402130432087a9a2869286b2a542a550a48294809454a250a2a79290428240724032407230a098a286928642a582948094704390427031824032404310)) = box8291_5_gram18_run0 := by decide +kernel

private def box8291_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram18_run0.bind (run row8291Orientation.signs 32 0x85b785a687b585a2653285a07540534082403240652087a985b753b7a28642a58094507482647054704354a250a2a792b3426342a04290424321754082407240))).map Grid.toRows)
private def box8291_5_gram18_run32 : Option (Grid 12) := box8291_5_gram18_run32Rows.map Grid.ofRows
private theorem box8291_5_gram18_run32_eq : (box8291_5_gram18_run0.bind (run row8291Orientation.signs 32 0x85b785a687b585a2653285a07540534082403240652087a985b753b7a28642a58094507482647054704354a250a2a792b3426342a04290424321754082407240)) = box8291_5_gram18_run32 := by decide +kernel

private theorem box8291_5_gram18_run : box8291_5_gram17_left.bind (run row8291Orientation.signs 64 0x85b785a687b585a2653285a07540534082403240652087a985b753b7a28642a58094507482647054704354a250a2a792b3426342a04290424321754082407240324021402130432087a9a2869286b2a542a550a48294809454a250a2a79290428240724032407230a098a286928642a582948094704390427031824032404310) = box8291_5_gram18_run32 :=
  run_from_eq row8291Orientation.signs 32 32 0x85b785a687b585a2653285a07540534082403240652087a985b753b7a28642a58094507482647054704354a250a2a792b3426342a04290424321754082407240324021402130432087a9a2869286b2a542a550a48294809454a250a2a79290428240724032407230a098a286928642a582948094704390427031824032404310 box8291_5_gram18_run0_eq (box8291_5_gram18_run32_eq)

def box8291_5_gram18 : Tree 12 := .close 64 0x85b785a687b585a2653285a07540534082403240652087a985b753b7a28642a58094507482647054704354a250a2a792b3426342a04290424321754082407240324021402130432087a9a2869286b2a542a550a48294809454a250a2a79290428240724032407230a098a286928642a582948094704390427031824032404310
private theorem box8291_5_gram18_checked : box8291_5_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box8291_5_gram18_run (by decide +kernel)

private def box8291_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram17_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_5_gram19_run0 : Option (Grid 12) := box8291_5_gram19_run0Rows.map Grid.ofRows
private theorem box8291_5_gram19_run0_eq : (box8291_5_gram17_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_5_gram19_run0 := by decide +kernel

private theorem box8291_5_gram19_run : box8291_5_gram17_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_5_gram19_run0 :=
  box8291_5_gram19_run0_eq

def box8291_5_gram19 : Tree 12 := .close 1 0x6140
private theorem box8291_5_gram19_checked : box8291_5_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box8291_5_gram19_run (by decide +kernel)

def box8291_5_gram17 : Tree 12 := .split 39 0xa286928642a5714382904310a28680949062604242a58290a2869286809490628290928680949062829092868094906282909286809490628290926090849062926080a690a48094a06490626320 0 4 (43580882643652) box8291_5_gram18 box8291_5_gram19
private theorem box8291_5_gram17_checked : box8291_5_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box8291_5_gram17_run box8291_5_gram17_left_eq box8291_5_gram17_right_eq box8291_5_gram18_checked box8291_5_gram19_checked

def box8291_5_gram9 : Tree 12 := .split 0 0x0 0 6 (159249262494504) box8291_5_gram10 box8291_5_gram17
private theorem box8291_5_gram9_checked : box8291_5_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box8291_5_gram9_run box8291_5_gram9_left_eq box8291_5_gram9_right_eq box8291_5_gram10_checked box8291_5_gram17_checked

private def box8291_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram8_right.bind (run row8291Orientation.signs 32 0x9152914251429261214095a885b742a595a454a29142879075402140a28642a590845074704354a250a28041403182904310a286829490849261804140312140431080949062a041604140314310))).map Grid.toRows)
private def box8291_5_gram20_run0 : Option (Grid 12) := box8291_5_gram20_run0Rows.map Grid.ofRows
private theorem box8291_5_gram20_run0_eq : (box8291_5_gram8_right.bind (run row8291Orientation.signs 32 0x9152914251429261214095a885b742a595a454a29142879075402140a28642a590845074704354a250a28041403182904310a286829490849261804140312140431080949062a041604140314310)) = box8291_5_gram20_run0 := by decide +kernel

private def box8291_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_5_gram20_run0.bind (run row8291Orientation.signs 7 0x9152914251429261214095a885b7))).map Grid.toRows)
private def box8291_5_gram20_run32 : Option (Grid 12) := box8291_5_gram20_run32Rows.map Grid.ofRows
private theorem box8291_5_gram20_run32_eq : (box8291_5_gram20_run0.bind (run row8291Orientation.signs 7 0x9152914251429261214095a885b7)) = box8291_5_gram20_run32 := by decide +kernel

private theorem box8291_5_gram20_run : box8291_5_gram8_right.bind (run row8291Orientation.signs 39 0x9152914251429261214095a885b742a595a454a29142879075402140a28642a590845074704354a250a28041403182904310a286829490849261804140312140431080949062a041604140314310) = box8291_5_gram20_run32 :=
  run_from_eq row8291Orientation.signs 32 7 0x9152914251429261214095a885b742a595a454a29142879075402140a28642a590845074704354a250a28041403182904310a286829490849261804140312140431080949062a041604140314310 box8291_5_gram20_run0_eq (box8291_5_gram20_run32_eq)

def box8291_5_gram20 : Tree 12 := .close 39 0x9152914251429261214095a885b742a595a454a29142879075402140a28642a590845074704354a250a28041403182904310a286829490849261804140312140431080949062a041604140314310
private theorem box8291_5_gram20_checked : box8291_5_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_5_gram20_run (by decide +kernel)

def box8291_5_gram8 : Tree 12 := .split 1 0x4061 0 4 (76251439461877) box8291_5_gram9 box8291_5_gram20
private theorem box8291_5_gram8_checked : box8291_5_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_5_gram8_run box8291_5_gram8_left_eq box8291_5_gram8_right_eq box8291_5_gram9_checked box8291_5_gram20_checked

def box8291_5_gram0 : Tree 12 := .split 12 0x402121403210402187a9b4a892a682a651a4a8648341a041 0 6 (112494026408898) box8291_5_gram1 box8291_5_gram8
private theorem box8291_5_gram0_checked : box8291_5_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_5_start = true :=
  Tree.checkToFrom_split_eq box8291_5_gram0_run box8291_5_gram0_left_eq box8291_5_gram0_right_eq box8291_5_gram1_checked box8291_5_gram8_checked

def box8291_5 : CoherenceTree 12 := .box box8291_5_gram0

theorem box8291_5_checked : box8291_5.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box8291_5_gram0)
    box8291_5_start_eq box8291_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
