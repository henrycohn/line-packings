module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30316_4_start : Option (Grid 12) := box30316_4_startRows.map Grid.ofRows
private theorem box30316_4_start_eq : (some (angleStart row30316Pattern row30316Cuts (205265626766245, 205635062673177))) = box30316_4_start := by decide +kernel

private def box30316_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_start.bind (run row30316Orientation.signs 13 0xb265a26565ba85a686b5ba6565ba85a6ba6565ba61a5ba6565a2))).map Grid.toRows)
private def box30316_4_gram0_run0 : Option (Grid 12) := box30316_4_gram0_run0Rows.map Grid.ofRows
private theorem box30316_4_gram0_run0_eq : (box30316_4_start.bind (run row30316Orientation.signs 13 0xb265a26565ba85a686b5ba6565ba85a6ba6565ba61a5ba6565a2)) = box30316_4_gram0_run0 := by decide +kernel

private theorem box30316_4_gram0_run : box30316_4_start.bind (run row30316Orientation.signs 13 0xb265a26565ba85a686b5ba6565ba85a6ba6565ba61a5ba6565a2) = box30316_4_gram0_run0 :=
  box30316_4_gram0_run0_eq

private def box30316_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram0_run0 0 0 8 9 (111435476357254) false).map Grid.toRows)
private def box30316_4_gram0_left : Option (Grid 12) := box30316_4_gram0_leftRows.map Grid.ofRows
private theorem box30316_4_gram0_left_eq : splitChild? row30316Orientation.signs box30316_4_gram0_run0 0 0 8 9 (111435476357254) false = box30316_4_gram0_left := by decide +kernel

private def box30316_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram0_run0 0 0 8 9 (111435476357254) true).map Grid.toRows)
private def box30316_4_gram0_right : Option (Grid 12) := box30316_4_gram0_rightRows.map Grid.ofRows
private theorem box30316_4_gram0_right_eq : splitChild? row30316Orientation.signs box30316_4_gram0_run0 0 0 8 9 (111435476357254) true = box30316_4_gram0_right := by decide +kernel

private def box30316_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram0_left.bind (run row30316Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30316_4_gram1_run0 : Option (Grid 12) := box30316_4_gram1_run0Rows.map Grid.ofRows
private theorem box30316_4_gram1_run0_eq : (box30316_4_gram0_left.bind (run row30316Orientation.signs 1 0xb498)) = box30316_4_gram1_run0 := by decide +kernel

private theorem box30316_4_gram1_run : box30316_4_gram0_left.bind (run row30316Orientation.signs 1 0xb498) = box30316_4_gram1_run0 :=
  box30316_4_gram1_run0_eq

private def box30316_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram1_run0 0 0 9 10 (116100917393081) false).map Grid.toRows)
private def box30316_4_gram1_left : Option (Grid 12) := box30316_4_gram1_leftRows.map Grid.ofRows
private theorem box30316_4_gram1_left_eq : splitChild? row30316Orientation.signs box30316_4_gram1_run0 0 0 9 10 (116100917393081) false = box30316_4_gram1_left := by decide +kernel

private def box30316_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram1_run0 0 0 9 10 (116100917393081) true).map Grid.toRows)
private def box30316_4_gram1_right : Option (Grid 12) := box30316_4_gram1_rightRows.map Grid.ofRows
private theorem box30316_4_gram1_right_eq : splitChild? row30316Orientation.signs box30316_4_gram1_run0 0 0 9 10 (116100917393081) true = box30316_4_gram1_right := by decide +kernel

private def box30316_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram1_left.bind (run row30316Orientation.signs 16 0x63a921a991a2a392a972321031ba61a921a996a796a592a5a295b1a4b19491a2))).map Grid.toRows)
private def box30316_4_gram2_run0 : Option (Grid 12) := box30316_4_gram2_run0Rows.map Grid.ofRows
private theorem box30316_4_gram2_run0_eq : (box30316_4_gram1_left.bind (run row30316Orientation.signs 16 0x63a921a991a2a392a972321031ba61a921a996a796a592a5a295b1a4b19491a2)) = box30316_4_gram2_run0 := by decide +kernel

private theorem box30316_4_gram2_run : box30316_4_gram1_left.bind (run row30316Orientation.signs 16 0x63a921a991a2a392a972321031ba61a921a996a796a592a5a295b1a4b19491a2) = box30316_4_gram2_run0 :=
  box30316_4_gram2_run0_eq

private def box30316_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram2_run0 0 0 8 9 (64670208142582) false).map Grid.toRows)
private def box30316_4_gram2_left : Option (Grid 12) := box30316_4_gram2_leftRows.map Grid.ofRows
private theorem box30316_4_gram2_left_eq : splitChild? row30316Orientation.signs box30316_4_gram2_run0 0 0 8 9 (64670208142582) false = box30316_4_gram2_left := by decide +kernel

private def box30316_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram2_run0 0 0 8 9 (64670208142582) true).map Grid.toRows)
private def box30316_4_gram2_right : Option (Grid 12) := box30316_4_gram2_rightRows.map Grid.ofRows
private theorem box30316_4_gram2_right_eq : splitChild? row30316Orientation.signs box30316_4_gram2_run0 0 0 8 9 (64670208142582) true = box30316_4_gram2_right := by decide +kernel

private def box30316_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram2_left.bind (run row30316Orientation.signs 6 0x321031ba32a993a8a398a983))).map Grid.toRows)
private def box30316_4_gram3_run0 : Option (Grid 12) := box30316_4_gram3_run0Rows.map Grid.ofRows
private theorem box30316_4_gram3_run0_eq : (box30316_4_gram2_left.bind (run row30316Orientation.signs 6 0x321031ba32a993a8a398a983)) = box30316_4_gram3_run0 := by decide +kernel

private theorem box30316_4_gram3_run : box30316_4_gram2_left.bind (run row30316Orientation.signs 6 0x321031ba32a993a8a398a983) = box30316_4_gram3_run0 :=
  box30316_4_gram3_run0_eq

def box30316_4_gram3 : Tree 12 := .close 6 0x321031ba32a993a8a398a983
private theorem box30316_4_gram3_checked : box30316_4_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30316_4_gram3_run (by decide +kernel)

private def box30316_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram2_right.bind (run row30316Orientation.signs 4 0x61206032321031ba))).map Grid.toRows)
private def box30316_4_gram4_run0 : Option (Grid 12) := box30316_4_gram4_run0Rows.map Grid.ofRows
private theorem box30316_4_gram4_run0_eq : (box30316_4_gram2_right.bind (run row30316Orientation.signs 4 0x61206032321031ba)) = box30316_4_gram4_run0 := by decide +kernel

private theorem box30316_4_gram4_run : box30316_4_gram2_right.bind (run row30316Orientation.signs 4 0x61206032321031ba) = box30316_4_gram4_run0 :=
  box30316_4_gram4_run0_eq

private def box30316_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram4_run0 0 0 9 10 (81057450885637) false).map Grid.toRows)
private def box30316_4_gram4_left : Option (Grid 12) := box30316_4_gram4_leftRows.map Grid.ofRows
private theorem box30316_4_gram4_left_eq : splitChild? row30316Orientation.signs box30316_4_gram4_run0 0 0 9 10 (81057450885637) false = box30316_4_gram4_left := by decide +kernel

private def box30316_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram4_run0 0 0 9 10 (81057450885637) true).map Grid.toRows)
private def box30316_4_gram4_right : Option (Grid 12) := box30316_4_gram4_rightRows.map Grid.ofRows
private theorem box30316_4_gram4_right_eq : splitChild? row30316Orientation.signs box30316_4_gram4_run0 0 0 9 10 (81057450885637) true = box30316_4_gram4_right := by decide +kernel

private def box30316_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram4_left.bind (run row30316Orientation.signs 4 0xa19696a591a491a2))).map Grid.toRows)
private def box30316_4_gram5_run0 : Option (Grid 12) := box30316_4_gram5_run0Rows.map Grid.ofRows
private theorem box30316_4_gram5_run0_eq : (box30316_4_gram4_left.bind (run row30316Orientation.signs 4 0xa19696a591a491a2)) = box30316_4_gram5_run0 := by decide +kernel

private theorem box30316_4_gram5_run : box30316_4_gram4_left.bind (run row30316Orientation.signs 4 0xa19696a591a491a2) = box30316_4_gram5_run0 :=
  box30316_4_gram5_run0_eq

def box30316_4_gram5 : Tree 12 := .close 4 0xa19696a591a491a2
private theorem box30316_4_gram5_checked : box30316_4_gram5.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30316_4_gram5_run (by decide +kernel)

private def box30316_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram4_right.bind (run row30316Orientation.signs 12 0x93a232912130312032a921a931a893a791a4819491a2a392))).map Grid.toRows)
private def box30316_4_gram6_run0 : Option (Grid 12) := box30316_4_gram6_run0Rows.map Grid.ofRows
private theorem box30316_4_gram6_run0_eq : (box30316_4_gram4_right.bind (run row30316Orientation.signs 12 0x93a232912130312032a921a931a893a791a4819491a2a392)) = box30316_4_gram6_run0 := by decide +kernel

private theorem box30316_4_gram6_run : box30316_4_gram4_right.bind (run row30316Orientation.signs 12 0x93a232912130312032a921a931a893a791a4819491a2a392) = box30316_4_gram6_run0 :=
  box30316_4_gram6_run0_eq

def box30316_4_gram6 : Tree 12 := .close 12 0x93a232912130312032a921a931a893a791a4819491a2a392
private theorem box30316_4_gram6_checked : box30316_4_gram6.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box30316_4_gram6_run (by decide +kernel)

def box30316_4_gram4 : Tree 12 := .split 4 0x61206032321031ba 9 10 (81057450885637) box30316_4_gram5 box30316_4_gram6
private theorem box30316_4_gram4_checked : box30316_4_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30316_4_gram4_run box30316_4_gram4_left_eq box30316_4_gram4_right_eq box30316_4_gram5_checked box30316_4_gram6_checked

def box30316_4_gram2 : Tree 12 := .split 16 0x63a921a991a2a392a972321031ba61a921a996a796a592a5a295b1a4b19491a2 8 9 (64670208142582) box30316_4_gram3 box30316_4_gram4
private theorem box30316_4_gram2_checked : box30316_4_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30316_4_gram2_run box30316_4_gram2_left_eq box30316_4_gram2_right_eq box30316_4_gram3_checked box30316_4_gram4_checked

private def box30316_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram1_right.bind (run row30316Orientation.signs 2 0x96ba91a4))).map Grid.toRows)
private def box30316_4_gram7_run0 : Option (Grid 12) := box30316_4_gram7_run0Rows.map Grid.ofRows
private theorem box30316_4_gram7_run0_eq : (box30316_4_gram1_right.bind (run row30316Orientation.signs 2 0x96ba91a4)) = box30316_4_gram7_run0 := by decide +kernel

private theorem box30316_4_gram7_run : box30316_4_gram1_right.bind (run row30316Orientation.signs 2 0x96ba91a4) = box30316_4_gram7_run0 :=
  box30316_4_gram7_run0_eq

private def box30316_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram7_run0 0 0 8 9 (64670208142582) false).map Grid.toRows)
private def box30316_4_gram7_left : Option (Grid 12) := box30316_4_gram7_leftRows.map Grid.ofRows
private theorem box30316_4_gram7_left_eq : splitChild? row30316Orientation.signs box30316_4_gram7_run0 0 0 8 9 (64670208142582) false = box30316_4_gram7_left := by decide +kernel

private def box30316_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram7_run0 0 0 8 9 (64670208142582) true).map Grid.toRows)
private def box30316_4_gram7_right : Option (Grid 12) := box30316_4_gram7_rightRows.map Grid.ofRows
private theorem box30316_4_gram7_right_eq : splitChild? row30316Orientation.signs box30316_4_gram7_run0 0 0 8 9 (64670208142582) true = box30316_4_gram7_right := by decide +kernel

private def box30316_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram7_left.bind (run row30316Orientation.signs 32 0x64ba63ba53ba31ba21baba98b498b398439893a7b265a9b498b4b1a4a2b3b2937293a392321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b19453a8ba98b498a39898b485ba65baba98b49898b4b49898b464b943b9b498))).map Grid.toRows)
private def box30316_4_gram8_run0 : Option (Grid 12) := box30316_4_gram8_run0Rows.map Grid.ofRows
private theorem box30316_4_gram8_run0_eq : (box30316_4_gram7_left.bind (run row30316Orientation.signs 32 0x64ba63ba53ba31ba21baba98b498b398439893a7b265a9b498b4b1a4a2b3b2937293a392321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b19453a8ba98b498a39898b485ba65baba98b49898b4b49898b464b943b9b498)) = box30316_4_gram8_run0 := by decide +kernel

private def box30316_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram8_run0.bind (run row30316Orientation.signs 15 0x64ba63ba53ba31ba21baba98b498b398439893a7b265a9b498b4b1a4a2b3))).map Grid.toRows)
private def box30316_4_gram8_run32 : Option (Grid 12) := box30316_4_gram8_run32Rows.map Grid.ofRows
private theorem box30316_4_gram8_run32_eq : (box30316_4_gram8_run0.bind (run row30316Orientation.signs 15 0x64ba63ba53ba31ba21baba98b498b398439893a7b265a9b498b4b1a4a2b3)) = box30316_4_gram8_run32 := by decide +kernel

private theorem box30316_4_gram8_run : box30316_4_gram7_left.bind (run row30316Orientation.signs 47 0x64ba63ba53ba31ba21baba98b498b398439893a7b265a9b498b4b1a4a2b3b2937293a392321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b19453a8ba98b498a39898b485ba65baba98b49898b4b49898b464b943b9b498) = box30316_4_gram8_run32 :=
  run_from_eq row30316Orientation.signs 32 15 0x64ba63ba53ba31ba21baba98b498b398439893a7b265a9b498b4b1a4a2b3b2937293a392321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b19453a8ba98b498a39898b485ba65baba98b49898b4b49898b464b943b9b498 box30316_4_gram8_run0_eq (box30316_4_gram8_run32_eq)

private def box30316_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram8_run32 0 0 9 10 (145418735775112) false).map Grid.toRows)
private def box30316_4_gram8_left : Option (Grid 12) := box30316_4_gram8_leftRows.map Grid.ofRows
private theorem box30316_4_gram8_left_eq : splitChild? row30316Orientation.signs box30316_4_gram8_run32 0 0 9 10 (145418735775112) false = box30316_4_gram8_left := by decide +kernel

private def box30316_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram8_run32 0 0 9 10 (145418735775112) true).map Grid.toRows)
private def box30316_4_gram8_right : Option (Grid 12) := box30316_4_gram8_rightRows.map Grid.ofRows
private theorem box30316_4_gram8_right_eq : splitChild? row30316Orientation.signs box30316_4_gram8_run32 0 0 9 10 (145418735775112) true = box30316_4_gram8_right := by decide +kernel

private def box30316_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram8_left.bind (run row30316Orientation.signs 32 0xa095a0b390b3b053b06250b160a15041b130312021baba98b39893a731b5a195b265a26598b4b1a4b19454b3a0b3b593b293a293b0834083804391a2a392b06260a16120321065ba31ba21ba53a9ba98b498b3985398439893a792a598b461a4a0b3b293a293b083a0738043a392b06290327032603231203210))).map Grid.toRows)
private def box30316_4_gram9_run0 : Option (Grid 12) := box30316_4_gram9_run0Rows.map Grid.ofRows
private theorem box30316_4_gram9_run0_eq : (box30316_4_gram8_left.bind (run row30316Orientation.signs 32 0xa095a0b390b3b053b06250b160a15041b130312021baba98b39893a731b5a195b265a26598b4b1a4b19454b3a0b3b593b293a293b0834083804391a2a392b06260a16120321065ba31ba21ba53a9ba98b498b3985398439893a792a598b461a4a0b3b293a293b083a0738043a392b06290327032603231203210)) = box30316_4_gram9_run0 := by decide +kernel

private def box30316_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram9_run0.bind (run row30316Orientation.signs 29 0xa095a0b390b3b053b06250b160a15041b130312021baba98b39893a731b5a195b265a26598b4b1a4b19454b3a0b3b593b293a293b08340838043))).map Grid.toRows)
private def box30316_4_gram9_run32 : Option (Grid 12) := box30316_4_gram9_run32Rows.map Grid.ofRows
private theorem box30316_4_gram9_run32_eq : (box30316_4_gram9_run0.bind (run row30316Orientation.signs 29 0xa095a0b390b3b053b06250b160a15041b130312021baba98b39893a731b5a195b265a26598b4b1a4b19454b3a0b3b593b293a293b08340838043)) = box30316_4_gram9_run32 := by decide +kernel

private theorem box30316_4_gram9_run : box30316_4_gram8_left.bind (run row30316Orientation.signs 61 0xa095a0b390b3b053b06250b160a15041b130312021baba98b39893a731b5a195b265a26598b4b1a4b19454b3a0b3b593b293a293b0834083804391a2a392b06260a16120321065ba31ba21ba53a9ba98b498b3985398439893a792a598b461a4a0b3b293a293b083a0738043a392b06290327032603231203210) = box30316_4_gram9_run32 :=
  run_from_eq row30316Orientation.signs 32 29 0xa095a0b390b3b053b06250b160a15041b130312021baba98b39893a731b5a195b265a26598b4b1a4b19454b3a0b3b593b293a293b0834083804391a2a392b06260a16120321065ba31ba21ba53a9ba98b498b3985398439893a792a598b461a4a0b3b293a293b083a0738043a392b06290327032603231203210 box30316_4_gram9_run0_eq (box30316_4_gram9_run32_eq)

def box30316_4_gram9 : Tree 12 := .close 61 0xa095a0b390b3b053b06250b160a15041b130312021baba98b39893a731b5a195b265a26598b4b1a4b19454b3a0b3b593b293a293b0834083804391a2a392b06260a16120321065ba31ba21ba53a9ba98b498b3985398439893a792a598b461a4a0b3b293a293b083a0738043a392b06290327032603231203210
private theorem box30316_4_gram9_checked : box30316_4_gram9.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box30316_4_gram9_run (by decide +kernel)

private def box30316_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram8_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_4_gram10_run0 : Option (Grid 12) := box30316_4_gram10_run0Rows.map Grid.ofRows
private theorem box30316_4_gram10_run0_eq : (box30316_4_gram8_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_4_gram10_run0 := by decide +kernel

private theorem box30316_4_gram10_run : box30316_4_gram8_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_4_gram10_run0 :=
  box30316_4_gram10_run0_eq

def box30316_4_gram10 : Tree 12 := .close 1 0xa098
private theorem box30316_4_gram10_checked : box30316_4_gram10.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box30316_4_gram10_run (by decide +kernel)

def box30316_4_gram8 : Tree 12 := .split 47 0x64ba63ba53ba31ba21baba98b498b398439893a7b265a9b498b4b1a4a2b3b2937293a392321065ba31ba21baba98b498b39893a7b265a265a9b498b4b1a4b19453a8ba98b498a39898b485ba65baba98b49898b4b49898b464b943b9b498 9 10 (145418735775112) box30316_4_gram9 box30316_4_gram10
private theorem box30316_4_gram8_checked : box30316_4_gram8.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box30316_4_gram8_run box30316_4_gram8_left_eq box30316_4_gram8_right_eq box30316_4_gram9_checked box30316_4_gram10_checked

private def box30316_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram7_right.bind (run row30316Orientation.signs 12 0xb29393a7a983321031ba21ba93a7b1a4b194a983b498a398))).map Grid.toRows)
private def box30316_4_gram11_run0 : Option (Grid 12) := box30316_4_gram11_run0Rows.map Grid.ofRows
private theorem box30316_4_gram11_run0_eq : (box30316_4_gram7_right.bind (run row30316Orientation.signs 12 0xb29393a7a983321031ba21ba93a7b1a4b194a983b498a398)) = box30316_4_gram11_run0 := by decide +kernel

private theorem box30316_4_gram11_run : box30316_4_gram7_right.bind (run row30316Orientation.signs 12 0xb29393a7a983321031ba21ba93a7b1a4b194a983b498a398) = box30316_4_gram11_run0 :=
  box30316_4_gram11_run0_eq

private def box30316_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram11_run0 0 0 9 10 (147805706462276) false).map Grid.toRows)
private def box30316_4_gram11_left : Option (Grid 12) := box30316_4_gram11_leftRows.map Grid.ofRows
private theorem box30316_4_gram11_left_eq : splitChild? row30316Orientation.signs box30316_4_gram11_run0 0 0 9 10 (147805706462276) false = box30316_4_gram11_left := by decide +kernel

private def box30316_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram11_run0 0 0 9 10 (147805706462276) true).map Grid.toRows)
private def box30316_4_gram11_right : Option (Grid 12) := box30316_4_gram11_rightRows.map Grid.ofRows
private theorem box30316_4_gram11_right_eq : splitChild? row30316Orientation.signs box30316_4_gram11_run0 0 0 9 10 (147805706462276) true = box30316_4_gram11_right := by decide +kernel

private def box30316_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram11_left.bind (run row30316Orientation.signs 4 0x53a775a993a7a295))).map Grid.toRows)
private def box30316_4_gram12_run0 : Option (Grid 12) := box30316_4_gram12_run0Rows.map Grid.ofRows
private theorem box30316_4_gram12_run0_eq : (box30316_4_gram11_left.bind (run row30316Orientation.signs 4 0x53a775a993a7a295)) = box30316_4_gram12_run0 := by decide +kernel

private theorem box30316_4_gram12_run : box30316_4_gram11_left.bind (run row30316Orientation.signs 4 0x53a775a993a7a295) = box30316_4_gram12_run0 :=
  box30316_4_gram12_run0_eq

private def box30316_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram12_run0 0 0 8 9 (88052842249918) false).map Grid.toRows)
private def box30316_4_gram12_left : Option (Grid 12) := box30316_4_gram12_leftRows.map Grid.ofRows
private theorem box30316_4_gram12_left_eq : splitChild? row30316Orientation.signs box30316_4_gram12_run0 0 0 8 9 (88052842249918) false = box30316_4_gram12_left := by decide +kernel

private def box30316_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram12_run0 0 0 8 9 (88052842249918) true).map Grid.toRows)
private def box30316_4_gram12_right : Option (Grid 12) := box30316_4_gram12_rightRows.map Grid.ofRows
private theorem box30316_4_gram12_right_eq : splitChild? row30316Orientation.signs box30316_4_gram12_run0 0 0 8 9 (88052842249918) true = box30316_4_gram12_right := by decide +kernel

private def box30316_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram12_left.bind (run row30316Orientation.signs 8 0x92a5b265b1a4b19465ba64b9ba98b498))).map Grid.toRows)
private def box30316_4_gram13_run0 : Option (Grid 12) := box30316_4_gram13_run0Rows.map Grid.ofRows
private theorem box30316_4_gram13_run0_eq : (box30316_4_gram12_left.bind (run row30316Orientation.signs 8 0x92a5b265b1a4b19465ba64b9ba98b498)) = box30316_4_gram13_run0 := by decide +kernel

private theorem box30316_4_gram13_run : box30316_4_gram12_left.bind (run row30316Orientation.signs 8 0x92a5b265b1a4b19465ba64b9ba98b498) = box30316_4_gram13_run0 :=
  box30316_4_gram13_run0_eq

private def box30316_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram13_run0 0 0 9 10 (131953311927678) false).map Grid.toRows)
private def box30316_4_gram13_left : Option (Grid 12) := box30316_4_gram13_leftRows.map Grid.ofRows
private theorem box30316_4_gram13_left_eq : splitChild? row30316Orientation.signs box30316_4_gram13_run0 0 0 9 10 (131953311927678) false = box30316_4_gram13_left := by decide +kernel

private def box30316_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram13_run0 0 0 9 10 (131953311927678) true).map Grid.toRows)
private def box30316_4_gram13_right : Option (Grid 12) := box30316_4_gram13_rightRows.map Grid.ofRows
private theorem box30316_4_gram13_right_eq : splitChild? row30316Orientation.signs box30316_4_gram13_run0 0 0 9 10 (131953311927678) true = box30316_4_gram13_right := by decide +kernel

private def box30316_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram13_left.bind (run row30316Orientation.signs 32 0xb310b39893a731b5b1a2a392b562b0626032b2a121303120321032a9b39831b592a5b1a4a293b1a221303120321031ba32a993a753a792a5a195b1a4b293a29391a2a392321031ba75a963a921a996a592a5a295a19591a2))).map Grid.toRows)
private def box30316_4_gram14_run0 : Option (Grid 12) := box30316_4_gram14_run0Rows.map Grid.ofRows
private theorem box30316_4_gram14_run0_eq : (box30316_4_gram13_left.bind (run row30316Orientation.signs 32 0xb310b39893a731b5b1a2a392b562b0626032b2a121303120321032a9b39831b592a5b1a4a293b1a221303120321031ba32a993a753a792a5a195b1a4b293a29391a2a392321031ba75a963a921a996a592a5a295a19591a2)) = box30316_4_gram14_run0 := by decide +kernel

private def box30316_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram14_run0.bind (run row30316Orientation.signs 12 0xb310b39893a731b5b1a2a392b562b0626032b2a121303120))).map Grid.toRows)
private def box30316_4_gram14_run32 : Option (Grid 12) := box30316_4_gram14_run32Rows.map Grid.ofRows
private theorem box30316_4_gram14_run32_eq : (box30316_4_gram14_run0.bind (run row30316Orientation.signs 12 0xb310b39893a731b5b1a2a392b562b0626032b2a121303120)) = box30316_4_gram14_run32 := by decide +kernel

private theorem box30316_4_gram14_run : box30316_4_gram13_left.bind (run row30316Orientation.signs 44 0xb310b39893a731b5b1a2a392b562b0626032b2a121303120321032a9b39831b592a5b1a4a293b1a221303120321031ba32a993a753a792a5a195b1a4b293a29391a2a392321031ba75a963a921a996a592a5a295a19591a2) = box30316_4_gram14_run32 :=
  run_from_eq row30316Orientation.signs 32 12 0xb310b39893a731b5b1a2a392b562b0626032b2a121303120321032a9b39831b592a5b1a4a293b1a221303120321031ba32a993a753a792a5a195b1a4b293a29391a2a392321031ba75a963a921a996a592a5a295a19591a2 box30316_4_gram14_run0_eq (box30316_4_gram14_run32_eq)

def box30316_4_gram14 : Tree 12 := .close 44 0xb310b39893a731b5b1a2a392b562b0626032b2a121303120321032a9b39831b592a5b1a4a293b1a221303120321031ba32a993a753a792a5a195b1a4b293a29391a2a392321031ba75a963a921a996a592a5a295a19591a2
private theorem box30316_4_gram14_checked : box30316_4_gram14.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box30316_4_gram14_run (by decide +kernel)

private def box30316_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram13_right.bind (run row30316Orientation.signs 32 0xa064a0b3b06264a1b2a160a140a1ba61a061a0212130612064ba61ba31ba21bab39893a7a697a195b265a265b1a4a0b3b293a293a073b1a291a2b062b03270326032b2a12130321096ba65ba63ba31ba21ba72a9ba98b398a39893a7a697a19591a4))).map Grid.toRows)
private def box30316_4_gram15_run0 : Option (Grid 12) := box30316_4_gram15_run0Rows.map Grid.ofRows
private theorem box30316_4_gram15_run0_eq : (box30316_4_gram13_right.bind (run row30316Orientation.signs 32 0xa064a0b3b06264a1b2a160a140a1ba61a061a0212130612064ba61ba31ba21bab39893a7a697a195b265a265b1a4a0b3b293a293a073b1a291a2b062b03270326032b2a12130321096ba65ba63ba31ba21ba72a9ba98b398a39893a7a697a19591a4)) = box30316_4_gram15_run0 := by decide +kernel

private def box30316_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram15_run0.bind (run row30316Orientation.signs 17 0xa064a0b3b06264a1b2a160a140a1ba61a061a0212130612064ba61ba31ba21bab398))).map Grid.toRows)
private def box30316_4_gram15_run32 : Option (Grid 12) := box30316_4_gram15_run32Rows.map Grid.ofRows
private theorem box30316_4_gram15_run32_eq : (box30316_4_gram15_run0.bind (run row30316Orientation.signs 17 0xa064a0b3b06264a1b2a160a140a1ba61a061a0212130612064ba61ba31ba21bab398)) = box30316_4_gram15_run32 := by decide +kernel

private theorem box30316_4_gram15_run : box30316_4_gram13_right.bind (run row30316Orientation.signs 49 0xa064a0b3b06264a1b2a160a140a1ba61a061a0212130612064ba61ba31ba21bab39893a7a697a195b265a265b1a4a0b3b293a293a073b1a291a2b062b03270326032b2a12130321096ba65ba63ba31ba21ba72a9ba98b398a39893a7a697a19591a4) = box30316_4_gram15_run32 :=
  run_from_eq row30316Orientation.signs 32 17 0xa064a0b3b06264a1b2a160a140a1ba61a061a0212130612064ba61ba31ba21bab39893a7a697a195b265a265b1a4a0b3b293a293a073b1a291a2b062b03270326032b2a12130321096ba65ba63ba31ba21ba72a9ba98b398a39893a7a697a19591a4 box30316_4_gram15_run0_eq (box30316_4_gram15_run32_eq)

def box30316_4_gram15 : Tree 12 := .close 49 0xa064a0b3b06264a1b2a160a140a1ba61a061a0212130612064ba61ba31ba21bab39893a7a697a195b265a265b1a4a0b3b293a293a073b1a291a2b062b03270326032b2a12130321096ba65ba63ba31ba21ba72a9ba98b398a39893a7a697a19591a4
private theorem box30316_4_gram15_checked : box30316_4_gram15.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box30316_4_gram15_run (by decide +kernel)

def box30316_4_gram13 : Tree 12 := .split 8 0x92a5b265b1a4b19465ba64b9ba98b498 9 10 (131953311927678) box30316_4_gram14 box30316_4_gram15
private theorem box30316_4_gram13_checked : box30316_4_gram13.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box30316_4_gram13_run box30316_4_gram13_left_eq box30316_4_gram13_right_eq box30316_4_gram14_checked box30316_4_gram15_checked

private def box30316_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram12_right.bind (run row30316Orientation.signs 32 0x10baa195a0b3b05391a2b562b062b0526032b2a150412130321054ba63ba31ba21bab39893a740a6b265a265b1a4a0b3b593a293a983a073b1a2b062b03270326032b2a1321065ba64ba63ba31ba21ba64b9ba98b498b398a3985398b1858593))).map Grid.toRows)
private def box30316_4_gram16_run0 : Option (Grid 12) := box30316_4_gram16_run0Rows.map Grid.ofRows
private theorem box30316_4_gram16_run0_eq : (box30316_4_gram12_right.bind (run row30316Orientation.signs 32 0x10baa195a0b3b05391a2b562b062b0526032b2a150412130321054ba63ba31ba21bab39893a740a6b265a265b1a4a0b3b593a293a983a073b1a2b062b03270326032b2a1321065ba64ba63ba31ba21ba64b9ba98b498b398a3985398b1858593)) = box30316_4_gram16_run0 := by decide +kernel

private def box30316_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram16_run0.bind (run row30316Orientation.signs 16 0x10baa195a0b3b05391a2b562b062b0526032b2a150412130321054ba63ba31ba))).map Grid.toRows)
private def box30316_4_gram16_run32 : Option (Grid 12) := box30316_4_gram16_run32Rows.map Grid.ofRows
private theorem box30316_4_gram16_run32_eq : (box30316_4_gram16_run0.bind (run row30316Orientation.signs 16 0x10baa195a0b3b05391a2b562b062b0526032b2a150412130321054ba63ba31ba)) = box30316_4_gram16_run32 := by decide +kernel

private theorem box30316_4_gram16_run : box30316_4_gram12_right.bind (run row30316Orientation.signs 48 0x10baa195a0b3b05391a2b562b062b0526032b2a150412130321054ba63ba31ba21bab39893a740a6b265a265b1a4a0b3b593a293a983a073b1a2b062b03270326032b2a1321065ba64ba63ba31ba21ba64b9ba98b498b398a3985398b1858593) = box30316_4_gram16_run32 :=
  run_from_eq row30316Orientation.signs 32 16 0x10baa195a0b3b05391a2b562b062b0526032b2a150412130321054ba63ba31ba21bab39893a740a6b265a265b1a4a0b3b593a293a983a073b1a2b062b03270326032b2a1321065ba64ba63ba31ba21ba64b9ba98b498b398a3985398b1858593 box30316_4_gram16_run0_eq (box30316_4_gram16_run32_eq)

def box30316_4_gram16 : Tree 12 := .close 48 0x10baa195a0b3b05391a2b562b062b0526032b2a150412130321054ba63ba31ba21bab39893a740a6b265a265b1a4a0b3b593a293a983a073b1a2b062b03270326032b2a1321065ba64ba63ba31ba21ba64b9ba98b498b398a3985398b1858593
private theorem box30316_4_gram16_checked : box30316_4_gram16.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box30316_4_gram16_run (by decide +kernel)

def box30316_4_gram12 : Tree 12 := .split 4 0x53a775a993a7a295 8 9 (88052842249918) box30316_4_gram13 box30316_4_gram16
private theorem box30316_4_gram12_checked : box30316_4_gram12.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box30316_4_gram12_run box30316_4_gram12_left_eq box30316_4_gram12_right_eq box30316_4_gram13_checked box30316_4_gram16_checked

private def box30316_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram11_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_4_gram17_run0 : Option (Grid 12) := box30316_4_gram17_run0Rows.map Grid.ofRows
private theorem box30316_4_gram17_run0_eq : (box30316_4_gram11_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_4_gram17_run0 := by decide +kernel

private theorem box30316_4_gram17_run : box30316_4_gram11_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_4_gram17_run0 :=
  box30316_4_gram17_run0_eq

def box30316_4_gram17 : Tree 12 := .close 1 0xa098
private theorem box30316_4_gram17_checked : box30316_4_gram17.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box30316_4_gram17_run (by decide +kernel)

def box30316_4_gram11 : Tree 12 := .split 12 0xb29393a7a983321031ba21ba93a7b1a4b194a983b498a398 9 10 (147805706462276) box30316_4_gram12 box30316_4_gram17
private theorem box30316_4_gram11_checked : box30316_4_gram11.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box30316_4_gram11_run box30316_4_gram11_left_eq box30316_4_gram11_right_eq box30316_4_gram12_checked box30316_4_gram17_checked

def box30316_4_gram7 : Tree 12 := .split 2 0x96ba91a4 8 9 (64670208142582) box30316_4_gram8 box30316_4_gram11
private theorem box30316_4_gram7_checked : box30316_4_gram7.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30316_4_gram7_run box30316_4_gram7_left_eq box30316_4_gram7_right_eq box30316_4_gram8_checked box30316_4_gram11_checked

def box30316_4_gram1 : Tree 12 := .split 1 0xb498 9 10 (116100917393081) box30316_4_gram2 box30316_4_gram7
private theorem box30316_4_gram1_checked : box30316_4_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30316_4_gram1_run box30316_4_gram1_left_eq box30316_4_gram1_right_eq box30316_4_gram2_checked box30316_4_gram7_checked

private def box30316_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram0_right.bind (run row30316Orientation.signs 32 0x21a931a88194a29391a2a972b293a293321021a942b831a8b498319581948593b293985391a2321021a931a854a753a7a3878194829391a28792a9727598539892a5a29582959184a983))).map Grid.toRows)
private def box30316_4_gram18_run0 : Option (Grid 12) := box30316_4_gram18_run0Rows.map Grid.ofRows
private theorem box30316_4_gram18_run0_eq : (box30316_4_gram0_right.bind (run row30316Orientation.signs 32 0x21a931a88194a29391a2a972b293a293321021a942b831a8b498319581948593b293985391a2321021a931a854a753a7a3878194829391a28792a9727598539892a5a29582959184a983)) = box30316_4_gram18_run0 := by decide +kernel

private def box30316_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram18_run0.bind (run row30316Orientation.signs 5 0x21a931a88194a29391a2))).map Grid.toRows)
private def box30316_4_gram18_run32 : Option (Grid 12) := box30316_4_gram18_run32Rows.map Grid.ofRows
private theorem box30316_4_gram18_run32_eq : (box30316_4_gram18_run0.bind (run row30316Orientation.signs 5 0x21a931a88194a29391a2)) = box30316_4_gram18_run32 := by decide +kernel

private theorem box30316_4_gram18_run : box30316_4_gram0_right.bind (run row30316Orientation.signs 37 0x21a931a88194a29391a2a972b293a293321021a942b831a8b498319581948593b293985391a2321021a931a854a753a7a3878194829391a28792a9727598539892a5a29582959184a983) = box30316_4_gram18_run32 :=
  run_from_eq row30316Orientation.signs 32 5 0x21a931a88194a29391a2a972b293a293321021a942b831a8b498319581948593b293985391a2321021a931a854a753a7a3878194829391a28792a9727598539892a5a29582959184a983 box30316_4_gram18_run0_eq (box30316_4_gram18_run32_eq)

private def box30316_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram18_run32 0 0 9 10 (90277922120617) false).map Grid.toRows)
private def box30316_4_gram18_left : Option (Grid 12) := box30316_4_gram18_leftRows.map Grid.ofRows
private theorem box30316_4_gram18_left_eq : splitChild? row30316Orientation.signs box30316_4_gram18_run32 0 0 9 10 (90277922120617) false = box30316_4_gram18_left := by decide +kernel

private def box30316_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_4_gram18_run32 0 0 9 10 (90277922120617) true).map Grid.toRows)
private def box30316_4_gram18_right : Option (Grid 12) := box30316_4_gram18_rightRows.map Grid.ofRows
private theorem box30316_4_gram18_right_eq : splitChild? row30316Orientation.signs box30316_4_gram18_run32 0 0 9 10 (90277922120617) true = box30316_4_gram18_right := by decide +kernel

private def box30316_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram18_left.bind (run row30316Orientation.signs 7 0x21a821a5a295a19591a4819491a2))).map Grid.toRows)
private def box30316_4_gram19_run0 : Option (Grid 12) := box30316_4_gram19_run0Rows.map Grid.ofRows
private theorem box30316_4_gram19_run0_eq : (box30316_4_gram18_left.bind (run row30316Orientation.signs 7 0x21a821a5a295a19591a4819491a2)) = box30316_4_gram19_run0 := by decide +kernel

private theorem box30316_4_gram19_run : box30316_4_gram18_left.bind (run row30316Orientation.signs 7 0x21a821a5a295a19591a4819491a2) = box30316_4_gram19_run0 :=
  box30316_4_gram19_run0_eq

def box30316_4_gram19 : Tree 12 := .close 7 0x21a821a5a295a19591a4819491a2
private theorem box30316_4_gram19_checked : box30316_4_gram19.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box30316_4_gram19_run (by decide +kernel)

private def box30316_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram18_right.bind (run row30316Orientation.signs 32 0x432121303120321043b942a932a921a931a8b49893a792a5319591a4819498a3a293a98391a24251321042ba21a954b831a8b498a39893a7a39598a48194a29391a2a3923210))).map Grid.toRows)
private def box30316_4_gram20_run0 : Option (Grid 12) := box30316_4_gram20_run0Rows.map Grid.ofRows
private theorem box30316_4_gram20_run0_eq : (box30316_4_gram18_right.bind (run row30316Orientation.signs 32 0x432121303120321043b942a932a921a931a8b49893a792a5319591a4819498a3a293a98391a24251321042ba21a954b831a8b498a39893a7a39598a48194a29391a2a3923210)) = box30316_4_gram20_run0 := by decide +kernel

private def box30316_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_4_gram20_run0.bind (run row30316Orientation.signs 3 0x432121303120))).map Grid.toRows)
private def box30316_4_gram20_run32 : Option (Grid 12) := box30316_4_gram20_run32Rows.map Grid.ofRows
private theorem box30316_4_gram20_run32_eq : (box30316_4_gram20_run0.bind (run row30316Orientation.signs 3 0x432121303120)) = box30316_4_gram20_run32 := by decide +kernel

private theorem box30316_4_gram20_run : box30316_4_gram18_right.bind (run row30316Orientation.signs 35 0x432121303120321043b942a932a921a931a8b49893a792a5319591a4819498a3a293a98391a24251321042ba21a954b831a8b498a39893a7a39598a48194a29391a2a3923210) = box30316_4_gram20_run32 :=
  run_from_eq row30316Orientation.signs 32 3 0x432121303120321043b942a932a921a931a8b49893a792a5319591a4819498a3a293a98391a24251321042ba21a954b831a8b498a39893a7a39598a48194a29391a2a3923210 box30316_4_gram20_run0_eq (box30316_4_gram20_run32_eq)

def box30316_4_gram20 : Tree 12 := .close 35 0x432121303120321043b942a932a921a931a8b49893a792a5319591a4819498a3a293a98391a24251321042ba21a954b831a8b498a39893a7a39598a48194a29391a2a3923210
private theorem box30316_4_gram20_checked : box30316_4_gram20.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box30316_4_gram20_run (by decide +kernel)

def box30316_4_gram18 : Tree 12 := .split 37 0x21a931a88194a29391a2a972b293a293321021a942b831a8b498319581948593b293985391a2321021a931a854a753a7a3878194829391a28792a9727598539892a5a29582959184a983 9 10 (90277922120617) box30316_4_gram19 box30316_4_gram20
private theorem box30316_4_gram18_checked : box30316_4_gram18.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30316_4_gram18_run box30316_4_gram18_left_eq box30316_4_gram18_right_eq box30316_4_gram19_checked box30316_4_gram20_checked

def box30316_4_gram0 : Tree 12 := .split 13 0xb265a26565ba85a686b5ba6565ba85a6ba6565ba61a5ba6565a2 8 9 (111435476357254) box30316_4_gram1 box30316_4_gram18
private theorem box30316_4_gram0_checked : box30316_4_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_4_start = true :=
  Tree.checkToFrom_split_eq box30316_4_gram0_run box30316_4_gram0_left_eq box30316_4_gram0_right_eq box30316_4_gram1_checked box30316_4_gram18_checked

def box30316_4 : CoherenceTree 12 := .box box30316_4_gram0

theorem box30316_4_checked : box30316_4.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30316_4_gram0)
    box30316_4_start_eq box30316_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
