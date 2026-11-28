module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box21897_1_start : Option (Grid 12) := box21897_1_startRows.map Grid.ofRows
private theorem box21897_1_start_eq : (some (angleStart row21897Pattern row21897Cuts (204157319045446, 204526754952379))) = box21897_1_start := by decide +kernel

private def box21897_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_1_start.bind (run row21897Orientation.signs 15 0x213032102153321021532130321021533210213032102153946021303210))).map Grid.toRows)
private def box21897_1_gram0_run0 : Option (Grid 12) := box21897_1_gram0_run0Rows.map Grid.ofRows
private theorem box21897_1_gram0_run0_eq : (box21897_1_start.bind (run row21897Orientation.signs 15 0x213032102153321021532130321021533210213032102153946021303210)) = box21897_1_gram0_run0 := by decide +kernel

private theorem box21897_1_gram0_run : box21897_1_start.bind (run row21897Orientation.signs 15 0x213032102153321021532130321021533210213032102153946021303210) = box21897_1_gram0_run0 :=
  box21897_1_gram0_run0_eq

private def box21897_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_1_gram0_run0 0 0 3 10 (-104544354822263) false).map Grid.toRows)
private def box21897_1_gram0_left : Option (Grid 12) := box21897_1_gram0_leftRows.map Grid.ofRows
private theorem box21897_1_gram0_left_eq : splitChild? row21897Orientation.signs box21897_1_gram0_run0 0 0 3 10 (-104544354822263) false = box21897_1_gram0_left := by decide +kernel

private def box21897_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_1_gram0_run0 0 0 3 10 (-104544354822263) true).map Grid.toRows)
private def box21897_1_gram0_right : Option (Grid 12) := box21897_1_gram0_rightRows.map Grid.ofRows
private theorem box21897_1_gram0_right_eq : splitChild? row21897Orientation.signs box21897_1_gram0_run0 0 0 3 10 (-104544354822263) true = box21897_1_gram0_right := by decide +kernel

private def box21897_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_1_gram0_left.bind (run row21897Orientation.signs 32 0xb064b69363727652b35275326532653161b0b690b310b21063b973a8b094b352b052a732b2a1502194b0b6402130321021a590b4a152b052a132b2a1502194b02130321021a5a352a152b052a132b2a150212130321021a57385a152a13221303210))).map Grid.toRows)
private def box21897_1_gram1_run0 : Option (Grid 12) := box21897_1_gram1_run0Rows.map Grid.ofRows
private theorem box21897_1_gram1_run0_eq : (box21897_1_gram0_left.bind (run row21897Orientation.signs 32 0xb064b69363727652b35275326532653161b0b690b310b21063b973a8b094b352b052a732b2a1502194b0b6402130321021a590b4a152b052a132b2a1502194b02130321021a5a352a152b052a132b2a150212130321021a57385a152a13221303210)) = box21897_1_gram1_run0 := by decide +kernel

private def box21897_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_1_gram1_run0.bind (run row21897Orientation.signs 17 0xb064b69363727652b35275326532653161b0b690b310b21063b973a8b094b352b052))).map Grid.toRows)
private def box21897_1_gram1_run32 : Option (Grid 12) := box21897_1_gram1_run32Rows.map Grid.ofRows
private theorem box21897_1_gram1_run32_eq : (box21897_1_gram1_run0.bind (run row21897Orientation.signs 17 0xb064b69363727652b35275326532653161b0b690b310b21063b973a8b094b352b052)) = box21897_1_gram1_run32 := by decide +kernel

private theorem box21897_1_gram1_run : box21897_1_gram0_left.bind (run row21897Orientation.signs 49 0xb064b69363727652b35275326532653161b0b690b310b21063b973a8b094b352b052a732b2a1502194b0b6402130321021a590b4a152b052a132b2a1502194b02130321021a5a352a152b052a132b2a150212130321021a57385a152a13221303210) = box21897_1_gram1_run32 :=
  run_from_eq row21897Orientation.signs 32 17 0xb064b69363727652b35275326532653161b0b690b310b21063b973a8b094b352b052a732b2a1502194b0b6402130321021a590b4a152b052a132b2a1502194b02130321021a5a352a152b052a132b2a150212130321021a57385a152a13221303210 box21897_1_gram1_run0_eq (box21897_1_gram1_run32_eq)

def box21897_1_gram1 : Tree 12 := .close 49 0xb064b69363727652b35275326532653161b0b690b310b21063b973a8b094b352b052a732b2a1502194b0b6402130321021a590b4a152b052a132b2a1502194b02130321021a5a352a152b052a132b2a150212130321021a57385a152a13221303210
private theorem box21897_1_gram1_checked : box21897_1_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box21897_1_gram1_run (by decide +kernel)

private def box21897_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_1_gram0_right.bind (run row21897Orientation.signs 9 0x213032102153a732a1325021213032107385))).map Grid.toRows)
private def box21897_1_gram2_run0 : Option (Grid 12) := box21897_1_gram2_run0Rows.map Grid.ofRows
private theorem box21897_1_gram2_run0_eq : (box21897_1_gram0_right.bind (run row21897Orientation.signs 9 0x213032102153a732a1325021213032107385)) = box21897_1_gram2_run0 := by decide +kernel

private theorem box21897_1_gram2_run : box21897_1_gram0_right.bind (run row21897Orientation.signs 9 0x213032102153a732a1325021213032107385) = box21897_1_gram2_run0 :=
  box21897_1_gram2_run0_eq

private def box21897_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_1_gram2_run0 0 0 1 10 (127972008168855) false).map Grid.toRows)
private def box21897_1_gram2_left : Option (Grid 12) := box21897_1_gram2_leftRows.map Grid.ofRows
private theorem box21897_1_gram2_left_eq : splitChild? row21897Orientation.signs box21897_1_gram2_run0 0 0 1 10 (127972008168855) false = box21897_1_gram2_left := by decide +kernel

private def box21897_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_1_gram2_run0 0 0 1 10 (127972008168855) true).map Grid.toRows)
private def box21897_1_gram2_right : Option (Grid 12) := box21897_1_gram2_rightRows.map Grid.ofRows
private theorem box21897_1_gram2_right_eq : splitChild? row21897Orientation.signs box21897_1_gram2_run0 0 0 1 10 (127972008168855) true = box21897_1_gram2_right := by decide +kernel

private def box21897_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_1_gram2_left.bind (run row21897Orientation.signs 28 0xb6936372b352762161b0b690b640b310b210321063b940b9b1a57385b094b352b0527532a132b2a1502194b0b6402130321021a5b052b2a1))).map Grid.toRows)
private def box21897_1_gram3_run0 : Option (Grid 12) := box21897_1_gram3_run0Rows.map Grid.ofRows
private theorem box21897_1_gram3_run0_eq : (box21897_1_gram2_left.bind (run row21897Orientation.signs 28 0xb6936372b352762161b0b690b640b310b210321063b940b9b1a57385b094b352b0527532a132b2a1502194b0b6402130321021a5b052b2a1)) = box21897_1_gram3_run0 := by decide +kernel

private theorem box21897_1_gram3_run : box21897_1_gram2_left.bind (run row21897Orientation.signs 28 0xb6936372b352762161b0b690b640b310b210321063b940b9b1a57385b094b352b0527532a132b2a1502194b0b6402130321021a5b052b2a1) = box21897_1_gram3_run0 :=
  box21897_1_gram3_run0_eq

def box21897_1_gram3 : Tree 12 := .close 28 0xb6936372b352762161b0b690b640b310b210321063b940b9b1a57385b094b352b0527532a132b2a1502194b0b6402130321021a5b052b2a1
private theorem box21897_1_gram3_checked : box21897_1_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box21897_1_gram3_run (by decide +kernel)

private def box21897_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_1_gram2_right.bind (run row21897Orientation.signs 19 0x95baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa960a051))).map Grid.toRows)
private def box21897_1_gram4_run0 : Option (Grid 12) := box21897_1_gram4_run0Rows.map Grid.ofRows
private theorem box21897_1_gram4_run0_eq : (box21897_1_gram2_right.bind (run row21897Orientation.signs 19 0x95baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa960a051)) = box21897_1_gram4_run0 := by decide +kernel

private theorem box21897_1_gram4_run : box21897_1_gram2_right.bind (run row21897Orientation.signs 19 0x95baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa960a051) = box21897_1_gram4_run0 :=
  box21897_1_gram4_run0_eq

private def box21897_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_1_gram4_run0 0 0 3 10 (-59612544525952) false).map Grid.toRows)
private def box21897_1_gram4_left : Option (Grid 12) := box21897_1_gram4_leftRows.map Grid.ofRows
private theorem box21897_1_gram4_left_eq : splitChild? row21897Orientation.signs box21897_1_gram4_run0 0 0 3 10 (-59612544525952) false = box21897_1_gram4_left := by decide +kernel

private def box21897_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_1_gram4_run0 0 0 3 10 (-59612544525952) true).map Grid.toRows)
private def box21897_1_gram4_right : Option (Grid 12) := box21897_1_gram4_rightRows.map Grid.ofRows
private theorem box21897_1_gram4_right_eq : splitChild? row21897Orientation.signs box21897_1_gram4_run0 0 0 3 10 (-59612544525952) true = box21897_1_gram4_right := by decide +kernel

private def box21897_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_1_gram4_left.bind (run row21897Orientation.signs 32 0x312032b5b394b2a3945343b154a143a14351549095ba53baa3b9b3a9a9b5b3a5b1a5a13254a1321095baa3b9a9b5b3a5a1325371a9602130321095baa9b5738521535371a05195baa9b571a4a132))).map Grid.toRows)
private def box21897_1_gram5_run0 : Option (Grid 12) := box21897_1_gram5_run0Rows.map Grid.ofRows
private theorem box21897_1_gram5_run0_eq : (box21897_1_gram4_left.bind (run row21897Orientation.signs 32 0x312032b5b394b2a3945343b154a143a14351549095ba53baa3b9b3a9a9b5b3a5b1a5a13254a1321095baa3b9a9b5b3a5a1325371a9602130321095baa9b5738521535371a05195baa9b571a4a132)) = box21897_1_gram5_run0 := by decide +kernel

private def box21897_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_1_gram5_run0.bind (run row21897Orientation.signs 7 0x312032b5b394b2a3945343b154a1))).map Grid.toRows)
private def box21897_1_gram5_run32 : Option (Grid 12) := box21897_1_gram5_run32Rows.map Grid.ofRows
private theorem box21897_1_gram5_run32_eq : (box21897_1_gram5_run0.bind (run row21897Orientation.signs 7 0x312032b5b394b2a3945343b154a1)) = box21897_1_gram5_run32 := by decide +kernel

private theorem box21897_1_gram5_run : box21897_1_gram4_left.bind (run row21897Orientation.signs 39 0x312032b5b394b2a3945343b154a143a14351549095ba53baa3b9b3a9a9b5b3a5b1a5a13254a1321095baa3b9a9b5b3a5a1325371a9602130321095baa9b5738521535371a05195baa9b571a4a132) = box21897_1_gram5_run32 :=
  run_from_eq row21897Orientation.signs 32 7 0x312032b5b394b2a3945343b154a143a14351549095ba53baa3b9b3a9a9b5b3a5b1a5a13254a1321095baa3b9a9b5b3a5a1325371a9602130321095baa9b5738521535371a05195baa9b571a4a132 box21897_1_gram5_run0_eq (box21897_1_gram5_run32_eq)

def box21897_1_gram5 : Tree 12 := .close 39 0x312032b5b394b2a3945343b154a143a14351549095ba53baa3b9b3a9a9b5b3a5b1a5a13254a1321095baa3b9a9b5b3a5a1325371a9602130321095baa9b5738521535371a05195baa9b571a4a132
private theorem box21897_1_gram5_checked : box21897_1_gram5.checkToFrom row21897Orientation.signs (fun _ => false) box21897_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box21897_1_gram5_run (by decide +kernel)

private def box21897_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_1_gram4_right.bind (run row21897Orientation.signs 6 0x32a992a6a9b595a3a9839853))).map Grid.toRows)
private def box21897_1_gram6_run0 : Option (Grid 12) := box21897_1_gram6_run0Rows.map Grid.ofRows
private theorem box21897_1_gram6_run0_eq : (box21897_1_gram4_right.bind (run row21897Orientation.signs 6 0x32a992a6a9b595a3a9839853)) = box21897_1_gram6_run0 := by decide +kernel

private theorem box21897_1_gram6_run : box21897_1_gram4_right.bind (run row21897Orientation.signs 6 0x32a992a6a9b595a3a9839853) = box21897_1_gram6_run0 :=
  box21897_1_gram6_run0_eq

def box21897_1_gram6 : Tree 12 := .close 6 0x32a992a6a9b595a3a9839853
private theorem box21897_1_gram6_checked : box21897_1_gram6.checkToFrom row21897Orientation.signs (fun _ => false) box21897_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box21897_1_gram6_run (by decide +kernel)

def box21897_1_gram4 : Tree 12 := .split 19 0x95baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa9b595baa960a051 3 10 (-59612544525952) box21897_1_gram5 box21897_1_gram6
private theorem box21897_1_gram4_checked : box21897_1_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box21897_1_gram4_run box21897_1_gram4_left_eq box21897_1_gram4_right_eq box21897_1_gram5_checked box21897_1_gram6_checked

def box21897_1_gram2 : Tree 12 := .split 9 0x213032102153a732a1325021213032107385 1 10 (127972008168855) box21897_1_gram3 box21897_1_gram4
private theorem box21897_1_gram2_checked : box21897_1_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_1_gram2_run box21897_1_gram2_left_eq box21897_1_gram2_right_eq box21897_1_gram3_checked box21897_1_gram4_checked

def box21897_1_gram0 : Tree 12 := .split 15 0x213032102153321021532130321021533210213032102153946021303210 3 10 (-104544354822263) box21897_1_gram1 box21897_1_gram2
private theorem box21897_1_gram0_checked : box21897_1_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_1_start = true :=
  Tree.checkToFrom_split_eq box21897_1_gram0_run box21897_1_gram0_left_eq box21897_1_gram0_right_eq box21897_1_gram1_checked box21897_1_gram2_checked

def box21897_1 : CoherenceTree 12 := .box box21897_1_gram0

theorem box21897_1_checked : box21897_1.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box21897_1_gram0)
    box21897_1_start_eq box21897_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
