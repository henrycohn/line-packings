module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box29682_9_start : Option (Grid 12) := box29682_9_startRows.map Grid.ofRows
private theorem box29682_9_start_eq : (some (angleStart row29682Pattern row29682Cuts (207851678114774, 208221114021707))) = box29682_9_start := by decide +kernel

private def box29682_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_start.bind (run row29682Orientation.signs 11 0xb6a5b3a5a59695632130b7a994a795a3a1633290a470))).map Grid.toRows)
private def box29682_9_gram0_run0 : Option (Grid 12) := box29682_9_gram0_run0Rows.map Grid.ofRows
private theorem box29682_9_gram0_run0_eq : (box29682_9_start.bind (run row29682Orientation.signs 11 0xb6a5b3a5a59695632130b7a994a795a3a1633290a470)) = box29682_9_gram0_run0 := by decide +kernel

private theorem box29682_9_gram0_run : box29682_9_start.bind (run row29682Orientation.signs 11 0xb6a5b3a5a59695632130b7a994a795a3a1633290a470) = box29682_9_gram0_run0 :=
  box29682_9_gram0_run0_eq

private def box29682_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_9_gram0_run0 0 0 0 6 (105301306084918) false).map Grid.toRows)
private def box29682_9_gram0_left : Option (Grid 12) := box29682_9_gram0_leftRows.map Grid.ofRows
private theorem box29682_9_gram0_left_eq : splitChild? row29682Orientation.signs box29682_9_gram0_run0 0 0 0 6 (105301306084918) false = box29682_9_gram0_left := by decide +kernel

private def box29682_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_9_gram0_run0 0 0 0 6 (105301306084918) true).map Grid.toRows)
private def box29682_9_gram0_right : Option (Grid 12) := box29682_9_gram0_rightRows.map Grid.ofRows
private theorem box29682_9_gram0_right_eq : splitChild? row29682Orientation.signs box29682_9_gram0_run0 0 0 0 6 (105301306084918) true = box29682_9_gram0_right := by decide +kernel

private def box29682_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_gram0_left.bind (run row29682Orientation.signs 1 0xa063))).map Grid.toRows)
private def box29682_9_gram1_run0 : Option (Grid 12) := box29682_9_gram1_run0Rows.map Grid.ofRows
private theorem box29682_9_gram1_run0_eq : (box29682_9_gram0_left.bind (run row29682Orientation.signs 1 0xa063)) = box29682_9_gram1_run0 := by decide +kernel

private theorem box29682_9_gram1_run : box29682_9_gram0_left.bind (run row29682Orientation.signs 1 0xa063) = box29682_9_gram1_run0 :=
  box29682_9_gram1_run0_eq

private def box29682_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_9_gram1_run0 0 0 0 6 (67462697503840) false).map Grid.toRows)
private def box29682_9_gram1_left : Option (Grid 12) := box29682_9_gram1_leftRows.map Grid.ofRows
private theorem box29682_9_gram1_left_eq : splitChild? row29682Orientation.signs box29682_9_gram1_run0 0 0 0 6 (67462697503840) false = box29682_9_gram1_left := by decide +kernel

private def box29682_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_9_gram1_run0 0 0 0 6 (67462697503840) true).map Grid.toRows)
private def box29682_9_gram1_right : Option (Grid 12) := box29682_9_gram1_rightRows.map Grid.ofRows
private theorem box29682_9_gram1_right_eq : splitChild? row29682Orientation.signs box29682_9_gram1_run0 0 0 0 6 (67462697503840) true = box29682_9_gram1_right := by decide +kernel

private def box29682_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130))).map Grid.toRows)
private def box29682_9_gram2_run0 : Option (Grid 12) := box29682_9_gram2_run0Rows.map Grid.ofRows
private theorem box29682_9_gram2_run0_eq : (box29682_9_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130)) = box29682_9_gram2_run0 := by decide +kernel

private theorem box29682_9_gram2_run : box29682_9_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130) = box29682_9_gram2_run0 :=
  box29682_9_gram2_run0_eq

def box29682_9_gram2 : Tree 12 := .close 8 0x1082807280627062872176a021606130
private theorem box29682_9_gram2_checked : box29682_9_gram2.checkToFrom row29682Orientation.signs (fun _ => false) box29682_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box29682_9_gram2_run (by decide +kernel)

private def box29682_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_gram1_right.bind (run row29682Orientation.signs 32 0x32b8b298b2a783a6b3968396b6a5b784a872987287428361b7a097a0b4a0ba7042a792a6b0a550a4b784a263b09270626132b7a076a0b4a054a0a470876032602130321050a9b0a5b06550a4a09390637062a29176a054a0a4702130321090a6a163a063506121606130))).map Grid.toRows)
private def box29682_9_gram3_run0 : Option (Grid 12) := box29682_9_gram3_run0Rows.map Grid.ofRows
private theorem box29682_9_gram3_run0_eq : (box29682_9_gram1_right.bind (run row29682Orientation.signs 32 0x32b8b298b2a783a6b3968396b6a5b784a872987287428361b7a097a0b4a0ba7042a792a6b0a550a4b784a263b09270626132b7a076a0b4a054a0a470876032602130321050a9b0a5b06550a4a09390637062a29176a054a0a4702130321090a6a163a063506121606130)) = box29682_9_gram3_run0 := by decide +kernel

private def box29682_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_gram3_run0.bind (run row29682Orientation.signs 21 0x32b8b298b2a783a6b3968396b6a5b784a872987287428361b7a097a0b4a0ba7042a792a6b0a550a4b784))).map Grid.toRows)
private def box29682_9_gram3_run32 : Option (Grid 12) := box29682_9_gram3_run32Rows.map Grid.ofRows
private theorem box29682_9_gram3_run32_eq : (box29682_9_gram3_run0.bind (run row29682Orientation.signs 21 0x32b8b298b2a783a6b3968396b6a5b784a872987287428361b7a097a0b4a0ba7042a792a6b0a550a4b784)) = box29682_9_gram3_run32 := by decide +kernel

private theorem box29682_9_gram3_run : box29682_9_gram1_right.bind (run row29682Orientation.signs 53 0x32b8b298b2a783a6b3968396b6a5b784a872987287428361b7a097a0b4a0ba7042a792a6b0a550a4b784a263b09270626132b7a076a0b4a054a0a470876032602130321050a9b0a5b06550a4a09390637062a29176a054a0a4702130321090a6a163a063506121606130) = box29682_9_gram3_run32 :=
  run_from_eq row29682Orientation.signs 32 21 0x32b8b298b2a783a6b3968396b6a5b784a872987287428361b7a097a0b4a0ba7042a792a6b0a550a4b784a263b09270626132b7a076a0b4a054a0a470876032602130321050a9b0a5b06550a4a09390637062a29176a054a0a4702130321090a6a163a063506121606130 box29682_9_gram3_run0_eq (box29682_9_gram3_run32_eq)

def box29682_9_gram3 : Tree 12 := .close 53 0x32b8b298b2a783a6b3968396b6a5b784a872987287428361b7a097a0b4a0ba7042a792a6b0a550a4b784a263b09270626132b7a076a0b4a054a0a470876032602130321050a9b0a5b06550a4a09390637062a29176a054a0a4702130321090a6a163a063506121606130
private theorem box29682_9_gram3_checked : box29682_9_gram3.checkToFrom row29682Orientation.signs (fun _ => false) box29682_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box29682_9_gram3_run (by decide +kernel)

def box29682_9_gram1 : Tree 12 := .split 1 0xa063 0 6 (67462697503840) box29682_9_gram2 box29682_9_gram3
private theorem box29682_9_gram1_checked : box29682_9_gram1.checkToFrom row29682Orientation.signs (fun _ => false) box29682_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box29682_9_gram1_run box29682_9_gram1_left_eq box29682_9_gram1_right_eq box29682_9_gram2_checked box29682_9_gram3_checked

private def box29682_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_gram0_right.bind (run row29682Orientation.signs 6 0x719091a394a0a19090635063))).map Grid.toRows)
private def box29682_9_gram4_run0 : Option (Grid 12) := box29682_9_gram4_run0Rows.map Grid.ofRows
private theorem box29682_9_gram4_run0_eq : (box29682_9_gram0_right.bind (run row29682Orientation.signs 6 0x719091a394a0a19090635063)) = box29682_9_gram4_run0 := by decide +kernel

private theorem box29682_9_gram4_run : box29682_9_gram0_right.bind (run row29682Orientation.signs 6 0x719091a394a0a19090635063) = box29682_9_gram4_run0 :=
  box29682_9_gram4_run0_eq

private def box29682_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_9_gram4_run0 0 0 0 6 (137582082777546) false).map Grid.toRows)
private def box29682_9_gram4_left : Option (Grid 12) := box29682_9_gram4_leftRows.map Grid.ofRows
private theorem box29682_9_gram4_left_eq : splitChild? row29682Orientation.signs box29682_9_gram4_run0 0 0 0 6 (137582082777546) false = box29682_9_gram4_left := by decide +kernel

private def box29682_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_9_gram4_run0 0 0 0 6 (137582082777546) true).map Grid.toRows)
private def box29682_9_gram4_right : Option (Grid 12) := box29682_9_gram4_rightRows.map Grid.ofRows
private theorem box29682_9_gram4_right_eq : splitChild? row29682Orientation.signs box29682_9_gram4_run0 0 0 0 6 (137582082777546) true = box29682_9_gram4_right := by decide +kernel

private theorem box29682_9_gram5_run : box29682_9_gram4_left.bind (run row29682Orientation.signs 0 0x0) = box29682_9_gram4_left :=
  run_from_zero row29682Orientation.signs 0 box29682_9_gram4_left

private def box29682_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_9_gram4_left 0 0 0 6 (121441694431232) false).map Grid.toRows)
private def box29682_9_gram5_left : Option (Grid 12) := box29682_9_gram5_leftRows.map Grid.ofRows
private theorem box29682_9_gram5_left_eq : splitChild? row29682Orientation.signs box29682_9_gram4_left 0 0 0 6 (121441694431232) false = box29682_9_gram5_left := by decide +kernel

private def box29682_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_9_gram4_left 0 0 0 6 (121441694431232) true).map Grid.toRows)
private def box29682_9_gram5_right : Option (Grid 12) := box29682_9_gram5_rightRows.map Grid.ofRows
private theorem box29682_9_gram5_right_eq : splitChild? row29682Orientation.signs box29682_9_gram4_left 0 0 0 6 (121441694431232) true = box29682_9_gram5_right := by decide +kernel

private def box29682_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_gram5_left.bind (run row29682Orientation.signs 32 0x32b8b2a783a6a263b792b392a872b28132603210b19792a621848174a26332104297718421848174874294b84297a86398b2b28194b8b19783a6b784817498b2a891b281b7a0b4a071848174719287424297b1977194b78494b8b29891a38392a87298728742a470429794b89872a031b7a0b4a0a19042a792a6b0a5a263a2913210b165b065a163986183615061872121606130))).map Grid.toRows)
private def box29682_9_gram6_run0 : Option (Grid 12) := box29682_9_gram6_run0Rows.map Grid.ofRows
private theorem box29682_9_gram6_run0_eq : (box29682_9_gram5_left.bind (run row29682Orientation.signs 32 0x32b8b2a783a6a263b792b392a872b28132603210b19792a621848174a26332104297718421848174874294b84297a86398b2b28194b8b19783a6b784817498b2a891b281b7a0b4a071848174719287424297b1977194b78494b8b29891a38392a87298728742a470429794b89872a031b7a0b4a0a19042a792a6b0a5a263a2913210b165b065a163986183615061872121606130)) = box29682_9_gram6_run0 := by decide +kernel

private def box29682_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_gram6_run0.bind (run row29682Orientation.signs 32 0x32b8b2a783a6a263b792b392a872b28132603210b19792a621848174a26332104297718421848174874294b84297a86398b2b28194b8b19783a6b784817498b2a891b281b7a0b4a071848174719287424297b197))).map Grid.toRows)
private def box29682_9_gram6_run32 : Option (Grid 12) := box29682_9_gram6_run32Rows.map Grid.ofRows
private theorem box29682_9_gram6_run32_eq : (box29682_9_gram6_run0.bind (run row29682Orientation.signs 32 0x32b8b2a783a6a263b792b392a872b28132603210b19792a621848174a26332104297718421848174874294b84297a86398b2b28194b8b19783a6b784817498b2a891b281b7a0b4a071848174719287424297b197)) = box29682_9_gram6_run32 := by decide +kernel

private def box29682_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_gram6_run32.bind (run row29682Orientation.signs 10 0x32b8b2a783a6a263b792b392a872b28132603210))).map Grid.toRows)
private def box29682_9_gram6_run64 : Option (Grid 12) := box29682_9_gram6_run64Rows.map Grid.ofRows
private theorem box29682_9_gram6_run64_eq : (box29682_9_gram6_run32.bind (run row29682Orientation.signs 10 0x32b8b2a783a6a263b792b392a872b28132603210)) = box29682_9_gram6_run64 := by decide +kernel

private theorem box29682_9_gram6_run : box29682_9_gram5_left.bind (run row29682Orientation.signs 74 0x32b8b2a783a6a263b792b392a872b28132603210b19792a621848174a26332104297718421848174874294b84297a86398b2b28194b8b19783a6b784817498b2a891b281b7a0b4a071848174719287424297b1977194b78494b8b29891a38392a87298728742a470429794b89872a031b7a0b4a0a19042a792a6b0a5a263a2913210b165b065a163986183615061872121606130) = box29682_9_gram6_run64 :=
  run_from_eq row29682Orientation.signs 32 42 0x32b8b2a783a6a263b792b392a872b28132603210b19792a621848174a26332104297718421848174874294b84297a86398b2b28194b8b19783a6b784817498b2a891b281b7a0b4a071848174719287424297b1977194b78494b8b29891a38392a87298728742a470429794b89872a031b7a0b4a0a19042a792a6b0a5a263a2913210b165b065a163986183615061872121606130 box29682_9_gram6_run0_eq (run_from_eq row29682Orientation.signs 32 10 0x32b8b2a783a6a263b792b392a872b28132603210b19792a621848174a26332104297718421848174874294b84297a86398b2b28194b8b19783a6b784817498b2a891b281b7a0b4a071848174719287424297b197 box29682_9_gram6_run32_eq (box29682_9_gram6_run64_eq))

def box29682_9_gram6 : Tree 12 := .close 74 0x32b8b2a783a6a263b792b392a872b28132603210b19792a621848174a26332104297718421848174874294b84297a86398b2b28194b8b19783a6b784817498b2a891b281b7a0b4a071848174719287424297b1977194b78494b8b29891a38392a87298728742a470429794b89872a031b7a0b4a0a19042a792a6b0a5a263a2913210b165b065a163986183615061872121606130
private theorem box29682_9_gram6_checked : box29682_9_gram6.checkToFrom row29682Orientation.signs (fun _ => false) box29682_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box29682_9_gram6_run (by decide +kernel)

private def box29682_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_gram5_right.bind (run row29682Orientation.signs 27 0x92b8b297b78498728791b4a0b097b0a5b7848174a0318721b4a0b7907190a470b0a5b06591a3a163906350637062982176a021606130))).map Grid.toRows)
private def box29682_9_gram7_run0 : Option (Grid 12) := box29682_9_gram7_run0Rows.map Grid.ofRows
private theorem box29682_9_gram7_run0_eq : (box29682_9_gram5_right.bind (run row29682Orientation.signs 27 0x92b8b297b78498728791b4a0b097b0a5b7848174a0318721b4a0b7907190a470b0a5b06591a3a163906350637062982176a021606130)) = box29682_9_gram7_run0 := by decide +kernel

private theorem box29682_9_gram7_run : box29682_9_gram5_right.bind (run row29682Orientation.signs 27 0x92b8b297b78498728791b4a0b097b0a5b7848174a0318721b4a0b7907190a470b0a5b06591a3a163906350637062982176a021606130) = box29682_9_gram7_run0 :=
  box29682_9_gram7_run0_eq

def box29682_9_gram7 : Tree 12 := .close 27 0x92b8b297b78498728791b4a0b097b0a5b7848174a0318721b4a0b7907190a470b0a5b06591a3a163906350637062982176a021606130
private theorem box29682_9_gram7_checked : box29682_9_gram7.checkToFrom row29682Orientation.signs (fun _ => false) box29682_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box29682_9_gram7_run (by decide +kernel)

def box29682_9_gram5 : Tree 12 := .split 0 0x0 0 6 (121441694431232) box29682_9_gram6 box29682_9_gram7
private theorem box29682_9_gram5_checked : box29682_9_gram5.checkToFrom row29682Orientation.signs (fun _ => false) box29682_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box29682_9_gram5_run box29682_9_gram5_left_eq box29682_9_gram5_right_eq box29682_9_gram6_checked box29682_9_gram7_checked

private def box29682_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_9_gram4_right.bind (run row29682Orientation.signs 1 0x6130))).map Grid.toRows)
private def box29682_9_gram8_run0 : Option (Grid 12) := box29682_9_gram8_run0Rows.map Grid.ofRows
private theorem box29682_9_gram8_run0_eq : (box29682_9_gram4_right.bind (run row29682Orientation.signs 1 0x6130)) = box29682_9_gram8_run0 := by decide +kernel

private theorem box29682_9_gram8_run : box29682_9_gram4_right.bind (run row29682Orientation.signs 1 0x6130) = box29682_9_gram8_run0 :=
  box29682_9_gram8_run0_eq

def box29682_9_gram8 : Tree 12 := .close 1 0x6130
private theorem box29682_9_gram8_checked : box29682_9_gram8.checkToFrom row29682Orientation.signs (fun _ => false) box29682_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box29682_9_gram8_run (by decide +kernel)

def box29682_9_gram4 : Tree 12 := .split 6 0x719091a394a0a19090635063 0 6 (137582082777546) box29682_9_gram5 box29682_9_gram8
private theorem box29682_9_gram4_checked : box29682_9_gram4.checkToFrom row29682Orientation.signs (fun _ => false) box29682_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box29682_9_gram4_run box29682_9_gram4_left_eq box29682_9_gram4_right_eq box29682_9_gram5_checked box29682_9_gram8_checked

def box29682_9_gram0 : Tree 12 := .split 11 0xb6a5b3a5a59695632130b7a994a795a3a1633290a470 0 6 (105301306084918) box29682_9_gram1 box29682_9_gram4
private theorem box29682_9_gram0_checked : box29682_9_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_9_start = true :=
  Tree.checkToFrom_split_eq box29682_9_gram0_run box29682_9_gram0_left_eq box29682_9_gram0_right_eq box29682_9_gram1_checked box29682_9_gram4_checked

def box29682_9 : CoherenceTree 12 := .box box29682_9_gram0

theorem box29682_9_checked : box29682_9.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box29682_9_gram0)
    box29682_9_start_eq box29682_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
