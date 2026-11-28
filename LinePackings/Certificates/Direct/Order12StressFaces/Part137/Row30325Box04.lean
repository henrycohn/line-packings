module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30325_4_start : Option (Grid 12) := box30325_4_startRows.map Grid.ofRows
private theorem box30325_4_start_eq : (some (angleStart row30325Pattern row30325Cuts (205265626766245, 205635062673177))) = box30325_4_start := by decide +kernel

private def box30325_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_4_start.bind (run row30325Orientation.signs 5 0x75a691b4706365826032))).map Grid.toRows)
private def box30325_4_gram0_run0 : Option (Grid 12) := box30325_4_gram0_run0Rows.map Grid.ofRows
private theorem box30325_4_gram0_run0_eq : (box30325_4_start.bind (run row30325Orientation.signs 5 0x75a691b4706365826032)) = box30325_4_gram0_run0 := by decide +kernel

private theorem box30325_4_gram0_run : box30325_4_start.bind (run row30325Orientation.signs 5 0x75a691b4706365826032) = box30325_4_gram0_run0 :=
  box30325_4_gram0_run0_eq

private def box30325_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_4_gram0_run0 0 0 6 10 (-111429302604525) false).map Grid.toRows)
private def box30325_4_gram0_left : Option (Grid 12) := box30325_4_gram0_leftRows.map Grid.ofRows
private theorem box30325_4_gram0_left_eq : splitChild? row30325Orientation.signs box30325_4_gram0_run0 0 0 6 10 (-111429302604525) false = box30325_4_gram0_left := by decide +kernel

private def box30325_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_4_gram0_run0 0 0 6 10 (-111429302604525) true).map Grid.toRows)
private def box30325_4_gram0_right : Option (Grid 12) := box30325_4_gram0_rightRows.map Grid.ofRows
private theorem box30325_4_gram0_right_eq : splitChild? row30325Orientation.signs box30325_4_gram0_run0 0 0 6 10 (-111429302604525) true = box30325_4_gram0_right := by decide +kernel

private def box30325_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_4_gram0_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_4_gram1_run0 : Option (Grid 12) := box30325_4_gram1_run0Rows.map Grid.ofRows
private theorem box30325_4_gram1_run0_eq : (box30325_4_gram0_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_4_gram1_run0 := by decide +kernel

private theorem box30325_4_gram1_run : box30325_4_gram0_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_4_gram1_run0 :=
  box30325_4_gram1_run0_eq

def box30325_4_gram1 : Tree 12 := .close 1 0xa296
private theorem box30325_4_gram1_checked : box30325_4_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box30325_4_gram1_run (by decide +kernel)

private def box30325_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_4_gram0_right.bind (run row30325Orientation.signs 2 0x61a992a6))).map Grid.toRows)
private def box30325_4_gram2_run0 : Option (Grid 12) := box30325_4_gram2_run0Rows.map Grid.ofRows
private theorem box30325_4_gram2_run0_eq : (box30325_4_gram0_right.bind (run row30325Orientation.signs 2 0x61a992a6)) = box30325_4_gram2_run0 := by decide +kernel

private theorem box30325_4_gram2_run : box30325_4_gram0_right.bind (run row30325Orientation.signs 2 0x61a992a6) = box30325_4_gram2_run0 :=
  box30325_4_gram2_run0_eq

private def box30325_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_4_gram2_run0 0 0 10 11 (114066519206825) false).map Grid.toRows)
private def box30325_4_gram2_left : Option (Grid 12) := box30325_4_gram2_leftRows.map Grid.ofRows
private theorem box30325_4_gram2_left_eq : splitChild? row30325Orientation.signs box30325_4_gram2_run0 0 0 10 11 (114066519206825) false = box30325_4_gram2_left := by decide +kernel

private def box30325_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_4_gram2_run0 0 0 10 11 (114066519206825) true).map Grid.toRows)
private def box30325_4_gram2_right : Option (Grid 12) := box30325_4_gram2_rightRows.map Grid.ofRows
private theorem box30325_4_gram2_right_eq : splitChild? row30325Orientation.signs box30325_4_gram2_run0 0 0 10 11 (114066519206825) true = box30325_4_gram2_right := by decide +kernel

private def box30325_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_4_gram2_left.bind (run row30325Orientation.signs 32 0x632121303120321032763176217671a5a195728591b4726371636172873295b13120321032763176217672b561b47263615231203210b2a73176217672b5b1a571a5a19591b461b47263615295b13210a1b9b2a731762176b1a571a5a19591b461b47263615295b1321021b9317672b5b1a571a5a19561b4615295b175baa1b921b964a961a991b4ba94a4b964b9b4a9a4b1a491a1b9b2a5))).map Grid.toRows)
private def box30325_4_gram3_run0 : Option (Grid 12) := box30325_4_gram3_run0Rows.map Grid.ofRows
private theorem box30325_4_gram3_run0_eq : (box30325_4_gram2_left.bind (run row30325Orientation.signs 32 0x632121303120321032763176217671a5a195728591b4726371636172873295b13120321032763176217672b561b47263615231203210b2a73176217672b5b1a571a5a19591b461b47263615295b13210a1b9b2a731762176b1a571a5a19591b461b47263615295b1321021b9317672b5b1a571a5a19561b4615295b175baa1b921b964a961a991b4ba94a4b964b9b4a9a4b1a491a1b9b2a5)) = box30325_4_gram3_run0 := by decide +kernel

private def box30325_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_4_gram3_run0.bind (run row30325Orientation.signs 32 0x632121303120321032763176217671a5a195728591b4726371636172873295b13120321032763176217672b561b47263615231203210b2a73176217672b5b1a571a5a19591b461b47263615295b13210a1b9b2a731762176))).map Grid.toRows)
private def box30325_4_gram3_run32 : Option (Grid 12) := box30325_4_gram3_run32Rows.map Grid.ofRows
private theorem box30325_4_gram3_run32_eq : (box30325_4_gram3_run0.bind (run row30325Orientation.signs 32 0x632121303120321032763176217671a5a195728591b4726371636172873295b13120321032763176217672b561b47263615231203210b2a73176217672b5b1a571a5a19591b461b47263615295b13210a1b9b2a731762176)) = box30325_4_gram3_run32 := by decide +kernel

private def box30325_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_4_gram3_run32.bind (run row30325Orientation.signs 12 0x632121303120321032763176217671a5a195728591b47263))).map Grid.toRows)
private def box30325_4_gram3_run64 : Option (Grid 12) := box30325_4_gram3_run64Rows.map Grid.ofRows
private theorem box30325_4_gram3_run64_eq : (box30325_4_gram3_run32.bind (run row30325Orientation.signs 12 0x632121303120321032763176217671a5a195728591b47263)) = box30325_4_gram3_run64 := by decide +kernel

private theorem box30325_4_gram3_run : box30325_4_gram2_left.bind (run row30325Orientation.signs 76 0x632121303120321032763176217671a5a195728591b4726371636172873295b13120321032763176217672b561b47263615231203210b2a73176217672b5b1a571a5a19591b461b47263615295b13210a1b9b2a731762176b1a571a5a19591b461b47263615295b1321021b9317672b5b1a571a5a19561b4615295b175baa1b921b964a961a991b4ba94a4b964b9b4a9a4b1a491a1b9b2a5) = box30325_4_gram3_run64 :=
  run_from_eq row30325Orientation.signs 32 44 0x632121303120321032763176217671a5a195728591b4726371636172873295b13120321032763176217672b561b47263615231203210b2a73176217672b5b1a571a5a19591b461b47263615295b13210a1b9b2a731762176b1a571a5a19591b461b47263615295b1321021b9317672b5b1a571a5a19561b4615295b175baa1b921b964a961a991b4ba94a4b964b9b4a9a4b1a491a1b9b2a5 box30325_4_gram3_run0_eq (run_from_eq row30325Orientation.signs 32 12 0x632121303120321032763176217671a5a195728591b4726371636172873295b13120321032763176217672b561b47263615231203210b2a73176217672b5b1a571a5a19591b461b47263615295b13210a1b9b2a731762176 box30325_4_gram3_run32_eq (box30325_4_gram3_run64_eq))

def box30325_4_gram3 : Tree 12 := .close 76 0x632121303120321032763176217671a5a195728591b4726371636172873295b13120321032763176217672b561b47263615231203210b2a73176217672b5b1a571a5a19591b461b47263615295b13210a1b9b2a731762176b1a571a5a19591b461b47263615295b1321021b9317672b5b1a571a5a19561b4615295b175baa1b921b964a961a991b4ba94a4b964b9b4a9a4b1a491a1b9b2a5
private theorem box30325_4_gram3_checked : box30325_4_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30325_4_gram3_run (by decide +kernel)

private def box30325_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_4_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box30325_4_gram4_run0 : Option (Grid 12) := box30325_4_gram4_run0Rows.map Grid.ofRows
private theorem box30325_4_gram4_run0_eq : (box30325_4_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7)) = box30325_4_gram4_run0 := by decide +kernel

private theorem box30325_4_gram4_run : box30325_4_gram2_right.bind (run row30325Orientation.signs 1 0xb3a7) = box30325_4_gram4_run0 :=
  box30325_4_gram4_run0_eq

private def box30325_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_4_gram4_run0 0 0 6 10 (-64667121266218) false).map Grid.toRows)
private def box30325_4_gram4_left : Option (Grid 12) := box30325_4_gram4_leftRows.map Grid.ofRows
private theorem box30325_4_gram4_left_eq : splitChild? row30325Orientation.signs box30325_4_gram4_run0 0 0 6 10 (-64667121266218) false = box30325_4_gram4_left := by decide +kernel

private def box30325_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_4_gram4_run0 0 0 6 10 (-64667121266218) true).map Grid.toRows)
private def box30325_4_gram4_right : Option (Grid 12) := box30325_4_gram4_rightRows.map Grid.ofRows
private theorem box30325_4_gram4_right_eq : splitChild? row30325Orientation.signs box30325_4_gram4_run0 0 0 6 10 (-64667121266218) true = box30325_4_gram4_right := by decide +kernel

private def box30325_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_4_gram4_left.bind (run row30325Orientation.signs 20 0x321031b932a8a3b7b3a7a382ba62b3913120321031b9a89693769862312021b997a6b2a692a6a862))).map Grid.toRows)
private def box30325_4_gram5_run0 : Option (Grid 12) := box30325_4_gram5_run0Rows.map Grid.ofRows
private theorem box30325_4_gram5_run0_eq : (box30325_4_gram4_left.bind (run row30325Orientation.signs 20 0x321031b932a8a3b7b3a7a382ba62b3913120321031b9a89693769862312021b997a6b2a692a6a862)) = box30325_4_gram5_run0 := by decide +kernel

private theorem box30325_4_gram5_run : box30325_4_gram4_left.bind (run row30325Orientation.signs 20 0x321031b932a8a3b7b3a7a382ba62b3913120321031b9a89693769862312021b997a6b2a692a6a862) = box30325_4_gram5_run0 :=
  box30325_4_gram5_run0_eq

def box30325_4_gram5 : Tree 12 := .close 20 0x321031b932a8a3b7b3a7a382ba62b3913120321031b9a89693769862312021b997a6b2a692a6a862
private theorem box30325_4_gram5_checked : box30325_4_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30325_4_gram5_run (by decide +kernel)

private def box30325_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_4_gram4_right.bind (run row30325Orientation.signs 28 0xa39693b1b391312093a732a6937621a397b1326063b8a3b771a5a195a1637163615295b1b39193767130312021b997a6b2a692a632a6a376))).map Grid.toRows)
private def box30325_4_gram6_run0 : Option (Grid 12) := box30325_4_gram6_run0Rows.map Grid.ofRows
private theorem box30325_4_gram6_run0_eq : (box30325_4_gram4_right.bind (run row30325Orientation.signs 28 0xa39693b1b391312093a732a6937621a397b1326063b8a3b771a5a195a1637163615295b1b39193767130312021b997a6b2a692a632a6a376)) = box30325_4_gram6_run0 := by decide +kernel

private theorem box30325_4_gram6_run : box30325_4_gram4_right.bind (run row30325Orientation.signs 28 0xa39693b1b391312093a732a6937621a397b1326063b8a3b771a5a195a1637163615295b1b39193767130312021b997a6b2a692a632a6a376) = box30325_4_gram6_run0 :=
  box30325_4_gram6_run0_eq

def box30325_4_gram6 : Tree 12 := .close 28 0xa39693b1b391312093a732a6937621a397b1326063b8a3b771a5a195a1637163615295b1b39193767130312021b997a6b2a692a632a6a376
private theorem box30325_4_gram6_checked : box30325_4_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box30325_4_gram6_run (by decide +kernel)

def box30325_4_gram4 : Tree 12 := .split 1 0xb3a7 6 10 (-64667121266218) box30325_4_gram5 box30325_4_gram6
private theorem box30325_4_gram4_checked : box30325_4_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30325_4_gram4_run box30325_4_gram4_left_eq box30325_4_gram4_right_eq box30325_4_gram5_checked box30325_4_gram6_checked

def box30325_4_gram2 : Tree 12 := .split 2 0x61a992a6 10 11 (114066519206825) box30325_4_gram3 box30325_4_gram4
private theorem box30325_4_gram2_checked : box30325_4_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_4_gram2_run box30325_4_gram2_left_eq box30325_4_gram2_right_eq box30325_4_gram3_checked box30325_4_gram4_checked

def box30325_4_gram0 : Tree 12 := .split 5 0x75a691b4706365826032 6 10 (-111429302604525) box30325_4_gram1 box30325_4_gram2
private theorem box30325_4_gram0_checked : box30325_4_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_4_start = true :=
  Tree.checkToFrom_split_eq box30325_4_gram0_run box30325_4_gram0_left_eq box30325_4_gram0_right_eq box30325_4_gram1_checked box30325_4_gram2_checked

def box30325_4 : CoherenceTree 12 := .box box30325_4_gram0

theorem box30325_4_checked : box30325_4.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30325_4_gram0)
    box30325_4_start_eq box30325_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
