module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18887 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18887_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18887Pattern row18887Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box18887_6_start : Option (Grid 12) := box18887_6_startRows.map Grid.ofRows
private theorem box18887_6_start_eq : (some (angleStart row18887Pattern row18887Cuts (206004498580110, 206373934487043))) = box18887_6_start := by decide +kernel

private def box18887_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_6_start.bind (run row18887Orientation.signs 28 0xa374a174215374a154a1435175412130321064a591a4a174215374a154a1a97142512130321061a7a175b083215387a154a1814021303210))).map Grid.toRows)
private def box18887_6_gram0_run0 : Option (Grid 12) := box18887_6_gram0_run0Rows.map Grid.ofRows
private theorem box18887_6_gram0_run0_eq : (box18887_6_start.bind (run row18887Orientation.signs 28 0xa374a174215374a154a1435175412130321064a591a4a174215374a154a1a97142512130321061a7a175b083215387a154a1814021303210)) = box18887_6_gram0_run0 := by decide +kernel

private theorem box18887_6_gram0_run : box18887_6_start.bind (run row18887Orientation.signs 28 0xa374a174215374a154a1435175412130321064a591a4a174215374a154a1a97142512130321061a7a175b083215387a154a1814021303210) = box18887_6_gram0_run0 :=
  box18887_6_gram0_run0_eq

private def box18887_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_6_gram0_run0 0 0 3 10 (-124105863103646) false).map Grid.toRows)
private def box18887_6_gram0_left : Option (Grid 12) := box18887_6_gram0_leftRows.map Grid.ofRows
private theorem box18887_6_gram0_left_eq : splitChild? row18887Orientation.signs box18887_6_gram0_run0 0 0 3 10 (-124105863103646) false = box18887_6_gram0_left := by decide +kernel

private def box18887_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_6_gram0_run0 0 0 3 10 (-124105863103646) true).map Grid.toRows)
private def box18887_6_gram0_right : Option (Grid 12) := box18887_6_gram0_rightRows.map Grid.ofRows
private theorem box18887_6_gram0_right_eq : splitChild? row18887Orientation.signs box18887_6_gram0_run0 0 0 3 10 (-124105863103646) true = box18887_6_gram0_right := by decide +kernel

private def box18887_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_6_gram0_left.bind (run row18887Orientation.signs 17 0x50212130612032102153213032102153213032102153605250212130321021303210))).map Grid.toRows)
private def box18887_6_gram1_run0 : Option (Grid 12) := box18887_6_gram1_run0Rows.map Grid.ofRows
private theorem box18887_6_gram1_run0_eq : (box18887_6_gram0_left.bind (run row18887Orientation.signs 17 0x50212130612032102153213032102153213032102153605250212130321021303210)) = box18887_6_gram1_run0 := by decide +kernel

private theorem box18887_6_gram1_run : box18887_6_gram0_left.bind (run row18887Orientation.signs 17 0x50212130612032102153213032102153213032102153605250212130321021303210) = box18887_6_gram1_run0 :=
  box18887_6_gram1_run0_eq

private def box18887_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_6_gram1_run0 0 0 3 10 (-165239898795345) false).map Grid.toRows)
private def box18887_6_gram1_left : Option (Grid 12) := box18887_6_gram1_leftRows.map Grid.ofRows
private theorem box18887_6_gram1_left_eq : splitChild? row18887Orientation.signs box18887_6_gram1_run0 0 0 3 10 (-165239898795345) false = box18887_6_gram1_left := by decide +kernel

private def box18887_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_6_gram1_run0 0 0 3 10 (-165239898795345) true).map Grid.toRows)
private def box18887_6_gram1_right : Option (Grid 12) := box18887_6_gram1_rightRows.map Grid.ofRows
private theorem box18887_6_gram1_right_eq : splitChild? row18887Orientation.signs box18887_6_gram1_run0 0 0 3 10 (-165239898795345) true = box18887_6_gram1_right := by decide +kernel

private def box18887_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_6_gram1_left.bind (run row18887Orientation.signs 25 0x764164316480613064b863a864756352605275a174a154a186716120658764a575a487a381a3b4935483a173603263a143a1))).map Grid.toRows)
private def box18887_6_gram2_run0 : Option (Grid 12) := box18887_6_gram2_run0Rows.map Grid.ofRows
private theorem box18887_6_gram2_run0_eq : (box18887_6_gram1_left.bind (run row18887Orientation.signs 25 0x764164316480613064b863a864756352605275a174a154a186716120658764a575a487a381a3b4935483a173603263a143a1)) = box18887_6_gram2_run0 := by decide +kernel

private theorem box18887_6_gram2_run : box18887_6_gram1_left.bind (run row18887Orientation.signs 25 0x764164316480613064b863a864756352605275a174a154a186716120658764a575a487a381a3b4935483a173603263a143a1) = box18887_6_gram2_run0 :=
  box18887_6_gram2_run0_eq

def box18887_6_gram2 : Tree 12 := .close 25 0x764164316480613064b863a864756352605275a174a154a186716120658764a575a487a381a3b4935483a173603263a143a1
private theorem box18887_6_gram2_checked : box18887_6_gram2.checkToFrom row18887Orientation.signs (fun _ => false) box18887_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box18887_6_gram2_run (by decide +kernel)

private def box18887_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_6_gram1_right.bind (run row18887Orientation.signs 7 0xb08464b863a886b743a7b48787a3))).map Grid.toRows)
private def box18887_6_gram3_run0 : Option (Grid 12) := box18887_6_gram3_run0Rows.map Grid.ofRows
private theorem box18887_6_gram3_run0_eq : (box18887_6_gram1_right.bind (run row18887Orientation.signs 7 0xb08464b863a886b743a7b48787a3)) = box18887_6_gram3_run0 := by decide +kernel

private theorem box18887_6_gram3_run : box18887_6_gram1_right.bind (run row18887Orientation.signs 7 0xb08464b863a886b743a7b48787a3) = box18887_6_gram3_run0 :=
  box18887_6_gram3_run0_eq

private def box18887_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_6_gram3_run0 0 0 1 10 (59975782843626) false).map Grid.toRows)
private def box18887_6_gram3_left : Option (Grid 12) := box18887_6_gram3_leftRows.map Grid.ofRows
private theorem box18887_6_gram3_left_eq : splitChild? row18887Orientation.signs box18887_6_gram3_run0 0 0 1 10 (59975782843626) false = box18887_6_gram3_left := by decide +kernel

private def box18887_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_6_gram3_run0 0 0 1 10 (59975782843626) true).map Grid.toRows)
private def box18887_6_gram3_right : Option (Grid 12) := box18887_6_gram3_rightRows.map Grid.ofRows
private theorem box18887_6_gram3_right_eq : splitChild? row18887Orientation.signs box18887_6_gram3_run0 0 0 1 10 (59975782843626) true = box18887_6_gram3_right := by decide +kernel

private def box18887_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_6_gram3_left.bind (run row18887Orientation.signs 23 0xb583b563b3626532b231b130b520321063a88673b263b063635263a1612063a8867560526587b194917475a174a1))).map Grid.toRows)
private def box18887_6_gram4_run0 : Option (Grid 12) := box18887_6_gram4_run0Rows.map Grid.ofRows
private theorem box18887_6_gram4_run0_eq : (box18887_6_gram3_left.bind (run row18887Orientation.signs 23 0xb583b563b3626532b231b130b520321063a88673b263b063635263a1612063a8867560526587b194917475a174a1)) = box18887_6_gram4_run0 := by decide +kernel

private theorem box18887_6_gram4_run : box18887_6_gram3_left.bind (run row18887Orientation.signs 23 0xb583b563b3626532b231b130b520321063a88673b263b063635263a1612063a8867560526587b194917475a174a1) = box18887_6_gram4_run0 :=
  box18887_6_gram4_run0_eq

def box18887_6_gram4 : Tree 12 := .close 23 0xb583b563b3626532b231b130b520321063a88673b263b063635263a1612063a8867560526587b194917475a174a1
private theorem box18887_6_gram4_checked : box18887_6_gram4.checkToFrom row18887Orientation.signs (fun _ => false) box18887_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box18887_6_gram4_run (by decide +kernel)

private def box18887_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_6_gram3_right.bind (run row18887Orientation.signs 20 0x3120217672a561a575a471a46574a174a25461a354837263425375a174a154a163a143a1a471a251))).map Grid.toRows)
private def box18887_6_gram5_run0 : Option (Grid 12) := box18887_6_gram5_run0Rows.map Grid.ofRows
private theorem box18887_6_gram5_run0_eq : (box18887_6_gram3_right.bind (run row18887Orientation.signs 20 0x3120217672a561a575a471a46574a174a25461a354837263425375a174a154a163a143a1a471a251)) = box18887_6_gram5_run0 := by decide +kernel

private theorem box18887_6_gram5_run : box18887_6_gram3_right.bind (run row18887Orientation.signs 20 0x3120217672a561a575a471a46574a174a25461a354837263425375a174a154a163a143a1a471a251) = box18887_6_gram5_run0 :=
  box18887_6_gram5_run0_eq

def box18887_6_gram5 : Tree 12 := .close 20 0x3120217672a561a575a471a46574a174a25461a354837263425375a174a154a163a143a1a471a251
private theorem box18887_6_gram5_checked : box18887_6_gram5.checkToFrom row18887Orientation.signs (fun _ => false) box18887_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box18887_6_gram5_run (by decide +kernel)

def box18887_6_gram3 : Tree 12 := .split 7 0xb08464b863a886b743a7b48787a3 1 10 (59975782843626) box18887_6_gram4 box18887_6_gram5
private theorem box18887_6_gram3_checked : box18887_6_gram3.checkToFrom row18887Orientation.signs (fun _ => false) box18887_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box18887_6_gram3_run box18887_6_gram3_left_eq box18887_6_gram3_right_eq box18887_6_gram4_checked box18887_6_gram5_checked

def box18887_6_gram1 : Tree 12 := .split 17 0x50212130612032102153213032102153213032102153605250212130321021303210 3 10 (-165239898795345) box18887_6_gram2 box18887_6_gram3
private theorem box18887_6_gram1_checked : box18887_6_gram1.checkToFrom row18887Orientation.signs (fun _ => false) box18887_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box18887_6_gram1_run box18887_6_gram1_left_eq box18887_6_gram1_right_eq box18887_6_gram2_checked box18887_6_gram3_checked

private def box18887_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_6_gram0_right.bind (run row18887Orientation.signs 32 0xb853b543b362b532b230b320321063a8b5a6b2a6b084a374a2b3b2632153ba435431403163b02130321063a843a886b743a7b487b08487a3b4a3ba7321536052502121303210))).map Grid.toRows)
private def box18887_6_gram6_run0 : Option (Grid 12) := box18887_6_gram6_run0Rows.map Grid.ofRows
private theorem box18887_6_gram6_run0_eq : (box18887_6_gram0_right.bind (run row18887Orientation.signs 32 0xb853b543b362b532b230b320321063a8b5a6b2a6b084a374a2b3b2632153ba435431403163b02130321063a843a886b743a7b487b08487a3b4a3ba7321536052502121303210)) = box18887_6_gram6_run0 := by decide +kernel

private def box18887_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_6_gram6_run0.bind (run row18887Orientation.signs 3 0xb853b543b362))).map Grid.toRows)
private def box18887_6_gram6_run32 : Option (Grid 12) := box18887_6_gram6_run32Rows.map Grid.ofRows
private theorem box18887_6_gram6_run32_eq : (box18887_6_gram6_run0.bind (run row18887Orientation.signs 3 0xb853b543b362)) = box18887_6_gram6_run32 := by decide +kernel

private theorem box18887_6_gram6_run : box18887_6_gram0_right.bind (run row18887Orientation.signs 35 0xb853b543b362b532b230b320321063a8b5a6b2a6b084a374a2b3b2632153ba435431403163b02130321063a843a886b743a7b487b08487a3b4a3ba7321536052502121303210) = box18887_6_gram6_run32 :=
  run_from_eq row18887Orientation.signs 32 3 0xb853b543b362b532b230b320321063a8b5a6b2a6b084a374a2b3b2632153ba435431403163b02130321063a843a886b743a7b487b08487a3b4a3ba7321536052502121303210 box18887_6_gram6_run0_eq (box18887_6_gram6_run32_eq)

def box18887_6_gram6 : Tree 12 := .close 35 0xb853b543b362b532b230b320321063a8b5a6b2a6b084a374a2b3b2632153ba435431403163b02130321063a843a886b743a7b487b08487a3b4a3ba7321536052502121303210
private theorem box18887_6_gram6_checked : box18887_6_gram6.checkToFrom row18887Orientation.signs (fun _ => false) box18887_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box18887_6_gram6_run (by decide +kernel)

def box18887_6_gram0 : Tree 12 := .split 28 0xa374a174215374a154a1435175412130321064a591a4a174215374a154a1a97142512130321061a7a175b083215387a154a1814021303210 3 10 (-124105863103646) box18887_6_gram1 box18887_6_gram6
private theorem box18887_6_gram0_checked : box18887_6_gram0.checkToFrom row18887Orientation.signs (fun _ => false) box18887_6_start = true :=
  Tree.checkToFrom_split_eq box18887_6_gram0_run box18887_6_gram0_left_eq box18887_6_gram0_right_eq box18887_6_gram1_checked box18887_6_gram6_checked

def box18887_6 : CoherenceTree 12 := .box box18887_6_gram0

theorem box18887_6_checked : box18887_6.withAngles row18887Pattern row18887Orientation.signs row18887Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18887Pattern) (s := row18887Orientation.signs) (cuts := row18887Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box18887_6_gram0)
    box18887_6_start_eq box18887_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
