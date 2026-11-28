module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30316Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30316 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30316_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30316Pattern row30316Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30316_3_start : Option (Grid 12) := box30316_3_startRows.map Grid.ofRows
private theorem box30316_3_start_eq : (some (angleStart row30316Pattern row30316Cuts (204896190859312, 205265626766245))) = box30316_3_start := by decide +kernel

private def box30316_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_start.bind (run row30316Orientation.signs 8 0x85a6b2a5ba65a26565ba61a5ba6565a2))).map Grid.toRows)
private def box30316_3_gram0_run0 : Option (Grid 12) := box30316_3_gram0_run0Rows.map Grid.ofRows
private theorem box30316_3_gram0_run0_eq : (box30316_3_start.bind (run row30316Orientation.signs 8 0x85a6b2a5ba65a26565ba61a5ba6565a2)) = box30316_3_gram0_run0 := by decide +kernel

private theorem box30316_3_gram0_run : box30316_3_start.bind (run row30316Orientation.signs 8 0x85a6b2a5ba65a26565ba61a5ba6565a2) = box30316_3_gram0_run0 :=
  box30316_3_gram0_run0_eq

private def box30316_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram0_run0 0 0 8 9 (111046945961443) false).map Grid.toRows)
private def box30316_3_gram0_left : Option (Grid 12) := box30316_3_gram0_leftRows.map Grid.ofRows
private theorem box30316_3_gram0_left_eq : splitChild? row30316Orientation.signs box30316_3_gram0_run0 0 0 8 9 (111046945961443) false = box30316_3_gram0_left := by decide +kernel

private def box30316_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram0_run0 0 0 8 9 (111046945961443) true).map Grid.toRows)
private def box30316_3_gram0_right : Option (Grid 12) := box30316_3_gram0_rightRows.map Grid.ofRows
private theorem box30316_3_gram0_right_eq : splitChild? row30316Orientation.signs box30316_3_gram0_run0 0 0 8 9 (111046945961443) true = box30316_3_gram0_right := by decide +kernel

private def box30316_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram0_left.bind (run row30316Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30316_3_gram1_run0 : Option (Grid 12) := box30316_3_gram1_run0Rows.map Grid.ofRows
private theorem box30316_3_gram1_run0_eq : (box30316_3_gram0_left.bind (run row30316Orientation.signs 1 0xb498)) = box30316_3_gram1_run0 := by decide +kernel

private theorem box30316_3_gram1_run : box30316_3_gram0_left.bind (run row30316Orientation.signs 1 0xb498) = box30316_3_gram1_run0 :=
  box30316_3_gram1_run0_eq

private def box30316_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram1_run0 0 0 9 10 (115069730649504) false).map Grid.toRows)
private def box30316_3_gram1_left : Option (Grid 12) := box30316_3_gram1_leftRows.map Grid.ofRows
private theorem box30316_3_gram1_left_eq : splitChild? row30316Orientation.signs box30316_3_gram1_run0 0 0 9 10 (115069730649504) false = box30316_3_gram1_left := by decide +kernel

private def box30316_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram1_run0 0 0 9 10 (115069730649504) true).map Grid.toRows)
private def box30316_3_gram1_right : Option (Grid 12) := box30316_3_gram1_rightRows.map Grid.ofRows
private theorem box30316_3_gram1_right_eq : splitChild? row30316Orientation.signs box30316_3_gram1_run0 0 0 9 10 (115069730649504) true = box30316_3_gram1_right := by decide +kernel

private def box30316_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram1_left.bind (run row30316Orientation.signs 8 0x31bab19465a291a2a972a39792a5a295))).map Grid.toRows)
private def box30316_3_gram2_run0 : Option (Grid 12) := box30316_3_gram2_run0Rows.map Grid.ofRows
private theorem box30316_3_gram2_run0_eq : (box30316_3_gram1_left.bind (run row30316Orientation.signs 8 0x31bab19465a291a2a972a39792a5a295)) = box30316_3_gram2_run0 := by decide +kernel

private theorem box30316_3_gram2_run : box30316_3_gram1_left.bind (run row30316Orientation.signs 8 0x31bab19465a291a2a972a39792a5a295) = box30316_3_gram2_run0 :=
  box30316_3_gram2_run0_eq

private def box30316_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram2_run0 0 0 8 9 (63937605559042) false).map Grid.toRows)
private def box30316_3_gram2_left : Option (Grid 12) := box30316_3_gram2_leftRows.map Grid.ofRows
private theorem box30316_3_gram2_left_eq : splitChild? row30316Orientation.signs box30316_3_gram2_run0 0 0 8 9 (63937605559042) false = box30316_3_gram2_left := by decide +kernel

private def box30316_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram2_run0 0 0 8 9 (63937605559042) true).map Grid.toRows)
private def box30316_3_gram2_right : Option (Grid 12) := box30316_3_gram2_rightRows.map Grid.ofRows
private theorem box30316_3_gram2_right_eq : splitChild? row30316Orientation.signs box30316_3_gram2_run0 0 0 8 9 (63937605559042) true = box30316_3_gram2_right := by decide +kernel

private def box30316_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram2_left.bind (run row30316Orientation.signs 5 0x321031ba32a921a9a398))).map Grid.toRows)
private def box30316_3_gram3_run0 : Option (Grid 12) := box30316_3_gram3_run0Rows.map Grid.ofRows
private theorem box30316_3_gram3_run0_eq : (box30316_3_gram2_left.bind (run row30316Orientation.signs 5 0x321031ba32a921a9a398)) = box30316_3_gram3_run0 := by decide +kernel

private theorem box30316_3_gram3_run : box30316_3_gram2_left.bind (run row30316Orientation.signs 5 0x321031ba32a921a9a398) = box30316_3_gram3_run0 :=
  box30316_3_gram3_run0_eq

def box30316_3_gram3 : Tree 12 := .close 5 0x321031ba32a921a9a398
private theorem box30316_3_gram3_checked : box30316_3_gram3.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30316_3_gram3_run (by decide +kernel)

private def box30316_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram2_right.bind (run row30316Orientation.signs 7 0x21a931a8819491a2a392321021a9))).map Grid.toRows)
private def box30316_3_gram4_run0 : Option (Grid 12) := box30316_3_gram4_run0Rows.map Grid.ofRows
private theorem box30316_3_gram4_run0_eq : (box30316_3_gram2_right.bind (run row30316Orientation.signs 7 0x21a931a8819491a2a392321021a9)) = box30316_3_gram4_run0 := by decide +kernel

private theorem box30316_3_gram4_run : box30316_3_gram2_right.bind (run row30316Orientation.signs 7 0x21a931a8819491a2a392321021a9) = box30316_3_gram4_run0 :=
  box30316_3_gram4_run0_eq

private def box30316_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram4_run0 0 0 9 10 (79450114111656) false).map Grid.toRows)
private def box30316_3_gram4_left : Option (Grid 12) := box30316_3_gram4_leftRows.map Grid.ofRows
private theorem box30316_3_gram4_left_eq : splitChild? row30316Orientation.signs box30316_3_gram4_run0 0 0 9 10 (79450114111656) false = box30316_3_gram4_left := by decide +kernel

private def box30316_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram4_run0 0 0 9 10 (79450114111656) true).map Grid.toRows)
private def box30316_3_gram4_right : Option (Grid 12) := box30316_3_gram4_rightRows.map Grid.ofRows
private theorem box30316_3_gram4_right_eq : splitChild? row30316Orientation.signs box30316_3_gram4_run0 0 0 9 10 (79450114111656) true = box30316_3_gram4_right := by decide +kernel

private def box30316_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram4_left.bind (run row30316Orientation.signs 4 0x21a5a295a19591a4))).map Grid.toRows)
private def box30316_3_gram5_run0 : Option (Grid 12) := box30316_3_gram5_run0Rows.map Grid.ofRows
private theorem box30316_3_gram5_run0_eq : (box30316_3_gram4_left.bind (run row30316Orientation.signs 4 0x21a5a295a19591a4)) = box30316_3_gram5_run0 := by decide +kernel

private theorem box30316_3_gram5_run : box30316_3_gram4_left.bind (run row30316Orientation.signs 4 0x21a5a295a19591a4) = box30316_3_gram5_run0 :=
  box30316_3_gram5_run0_eq

def box30316_3_gram5 : Tree 12 := .close 4 0x21a5a295a19591a4
private theorem box30316_3_gram5_checked : box30316_3_gram5.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box30316_3_gram5_run (by decide +kernel)

private def box30316_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram4_right.bind (run row30316Orientation.signs 16 0x932121303120321032a931a921a993a792a5a26591a4a29391a2a39231203210))).map Grid.toRows)
private def box30316_3_gram6_run0 : Option (Grid 12) := box30316_3_gram6_run0Rows.map Grid.ofRows
private theorem box30316_3_gram6_run0_eq : (box30316_3_gram4_right.bind (run row30316Orientation.signs 16 0x932121303120321032a931a921a993a792a5a26591a4a29391a2a39231203210)) = box30316_3_gram6_run0 := by decide +kernel

private theorem box30316_3_gram6_run : box30316_3_gram4_right.bind (run row30316Orientation.signs 16 0x932121303120321032a931a921a993a792a5a26591a4a29391a2a39231203210) = box30316_3_gram6_run0 :=
  box30316_3_gram6_run0_eq

def box30316_3_gram6 : Tree 12 := .close 16 0x932121303120321032a931a921a993a792a5a26591a4a29391a2a39231203210
private theorem box30316_3_gram6_checked : box30316_3_gram6.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box30316_3_gram6_run (by decide +kernel)

def box30316_3_gram4 : Tree 12 := .split 7 0x21a931a8819491a2a392321021a9 9 10 (79450114111656) box30316_3_gram5 box30316_3_gram6
private theorem box30316_3_gram4_checked : box30316_3_gram4.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30316_3_gram4_run box30316_3_gram4_left_eq box30316_3_gram4_right_eq box30316_3_gram5_checked box30316_3_gram6_checked

def box30316_3_gram2 : Tree 12 := .split 8 0x31bab19465a291a2a972a39792a5a295 8 9 (63937605559042) box30316_3_gram3 box30316_3_gram4
private theorem box30316_3_gram2_checked : box30316_3_gram2.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30316_3_gram2_run box30316_3_gram2_left_eq box30316_3_gram2_right_eq box30316_3_gram3_checked box30316_3_gram4_checked

private def box30316_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram1_right.bind (run row30316Orientation.signs 1 0x96ba))).map Grid.toRows)
private def box30316_3_gram7_run0 : Option (Grid 12) := box30316_3_gram7_run0Rows.map Grid.ofRows
private theorem box30316_3_gram7_run0_eq : (box30316_3_gram1_right.bind (run row30316Orientation.signs 1 0x96ba)) = box30316_3_gram7_run0 := by decide +kernel

private theorem box30316_3_gram7_run : box30316_3_gram1_right.bind (run row30316Orientation.signs 1 0x96ba) = box30316_3_gram7_run0 :=
  box30316_3_gram7_run0_eq

private def box30316_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram7_run0 0 0 8 9 (63937605559042) false).map Grid.toRows)
private def box30316_3_gram7_left : Option (Grid 12) := box30316_3_gram7_leftRows.map Grid.ofRows
private theorem box30316_3_gram7_left_eq : splitChild? row30316Orientation.signs box30316_3_gram7_run0 0 0 8 9 (63937605559042) false = box30316_3_gram7_left := by decide +kernel

private def box30316_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram7_run0 0 0 8 9 (63937605559042) true).map Grid.toRows)
private def box30316_3_gram7_right : Option (Grid 12) := box30316_3_gram7_rightRows.map Grid.ofRows
private theorem box30316_3_gram7_right_eq : splitChild? row30316Orientation.signs box30316_3_gram7_run0 0 0 8 9 (63937605559042) true = box30316_3_gram7_right := by decide +kernel

private def box30316_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram7_left.bind (run row30316Orientation.signs 32 0x53ba31ba21baba98b498b26598b4b1a4a2b3b293a392321065ba31ba21baba98b498b39893a7a9b498b4a2b3b293321031ba21bab498b39893a7b265a265a9b498b4b1a4b19465baba98b49898b4b49898b4b49853a798b475a97598b498a398a9b498b4b49898b4b49898b464b943b9b498))).map Grid.toRows)
private def box30316_3_gram8_run0 : Option (Grid 12) := box30316_3_gram8_run0Rows.map Grid.ofRows
private theorem box30316_3_gram8_run0_eq : (box30316_3_gram7_left.bind (run row30316Orientation.signs 32 0x53ba31ba21baba98b498b26598b4b1a4a2b3b293a392321065ba31ba21baba98b498b39893a7a9b498b4a2b3b293321031ba21bab498b39893a7b265a265a9b498b4b1a4b19465baba98b49898b4b49898b4b49853a798b475a97598b498a398a9b498b4b49898b4b49898b464b943b9b498)) = box30316_3_gram8_run0 := by decide +kernel

private def box30316_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram8_run0.bind (run row30316Orientation.signs 25 0x53ba31ba21baba98b498b26598b4b1a4a2b3b293a392321065ba31ba21baba98b498b39893a7a9b498b4a2b3b293321031ba))).map Grid.toRows)
private def box30316_3_gram8_run32 : Option (Grid 12) := box30316_3_gram8_run32Rows.map Grid.ofRows
private theorem box30316_3_gram8_run32_eq : (box30316_3_gram8_run0.bind (run row30316Orientation.signs 25 0x53ba31ba21baba98b498b26598b4b1a4a2b3b293a392321065ba31ba21baba98b498b39893a7a9b498b4a2b3b293321031ba)) = box30316_3_gram8_run32 := by decide +kernel

private theorem box30316_3_gram8_run : box30316_3_gram7_left.bind (run row30316Orientation.signs 57 0x53ba31ba21baba98b498b26598b4b1a4a2b3b293a392321065ba31ba21baba98b498b39893a7a9b498b4a2b3b293321031ba21bab498b39893a7b265a265a9b498b4b1a4b19465baba98b49898b4b49898b4b49853a798b475a97598b498a398a9b498b4b49898b4b49898b464b943b9b498) = box30316_3_gram8_run32 :=
  run_from_eq row30316Orientation.signs 32 25 0x53ba31ba21baba98b498b26598b4b1a4a2b3b293a392321065ba31ba21baba98b498b39893a7a9b498b4a2b3b293321031ba21bab498b39893a7b265a265a9b498b4b1a4b19465baba98b49898b4b49898b4b49853a798b475a97598b498a398a9b498b4b49898b4b49898b464b943b9b498 box30316_3_gram8_run0_eq (box30316_3_gram8_run32_eq)

private def box30316_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram8_run32 0 0 9 10 (146401395876680) false).map Grid.toRows)
private def box30316_3_gram8_left : Option (Grid 12) := box30316_3_gram8_leftRows.map Grid.ofRows
private theorem box30316_3_gram8_left_eq : splitChild? row30316Orientation.signs box30316_3_gram8_run32 0 0 9 10 (146401395876680) false = box30316_3_gram8_left := by decide +kernel

private def box30316_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram8_run32 0 0 9 10 (146401395876680) true).map Grid.toRows)
private def box30316_3_gram8_right : Option (Grid 12) := box30316_3_gram8_rightRows.map Grid.ofRows
private theorem box30316_3_gram8_right_eq : splitChild? row30316Orientation.signs box30316_3_gram8_run32 0 0 9 10 (146401395876680) true = box30316_3_gram8_right := by decide +kernel

private def box30316_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram8_left.bind (run row30316Orientation.signs 32 0xba41ba3131b0b130312021baba98b39893a7a195b265a26598b4b1a4b593b293a293b083804391a2a3925362b06260a1405121306120321063ba21bab498b398439893a731b592a5b26598b461a4b19454b3a0b350b3b593b293a293b0834083a073804391a2a3925362b06270326032321065ba64ba63ba31ba21ba53a9ba98b498b398439893a792a5a26598b4b1a4b293a2937293a3923210))).map Grid.toRows)
private def box30316_3_gram9_run0 : Option (Grid 12) := box30316_3_gram9_run0Rows.map Grid.ofRows
private theorem box30316_3_gram9_run0_eq : (box30316_3_gram8_left.bind (run row30316Orientation.signs 32 0xba41ba3131b0b130312021baba98b39893a7a195b265a26598b4b1a4b593b293a293b083804391a2a3925362b06260a1405121306120321063ba21bab498b398439893a731b592a5b26598b461a4b19454b3a0b350b3b593b293a293b0834083a073804391a2a3925362b06270326032321065ba64ba63ba31ba21ba53a9ba98b498b398439893a792a5a26598b4b1a4b293a2937293a3923210)) = box30316_3_gram9_run0 := by decide +kernel

private def box30316_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram9_run0.bind (run row30316Orientation.signs 32 0xba41ba3131b0b130312021baba98b39893a7a195b265a26598b4b1a4b593b293a293b083804391a2a3925362b06260a1405121306120321063ba21bab498b398439893a731b592a5b26598b461a4b19454b3a0b350b3b593b293))).map Grid.toRows)
private def box30316_3_gram9_run32 : Option (Grid 12) := box30316_3_gram9_run32Rows.map Grid.ofRows
private theorem box30316_3_gram9_run32_eq : (box30316_3_gram9_run0.bind (run row30316Orientation.signs 32 0xba41ba3131b0b130312021baba98b39893a7a195b265a26598b4b1a4b593b293a293b083804391a2a3925362b06260a1405121306120321063ba21bab498b398439893a731b592a5b26598b461a4b19454b3a0b350b3b593b293)) = box30316_3_gram9_run32 := by decide +kernel

private def box30316_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram9_run32.bind (run row30316Orientation.signs 13 0xba41ba3131b0b130312021baba98b39893a7a195b265a26598b4))).map Grid.toRows)
private def box30316_3_gram9_run64 : Option (Grid 12) := box30316_3_gram9_run64Rows.map Grid.ofRows
private theorem box30316_3_gram9_run64_eq : (box30316_3_gram9_run32.bind (run row30316Orientation.signs 13 0xba41ba3131b0b130312021baba98b39893a7a195b265a26598b4)) = box30316_3_gram9_run64 := by decide +kernel

private theorem box30316_3_gram9_run : box30316_3_gram8_left.bind (run row30316Orientation.signs 77 0xba41ba3131b0b130312021baba98b39893a7a195b265a26598b4b1a4b593b293a293b083804391a2a3925362b06260a1405121306120321063ba21bab498b398439893a731b592a5b26598b461a4b19454b3a0b350b3b593b293a293b0834083a073804391a2a3925362b06270326032321065ba64ba63ba31ba21ba53a9ba98b498b398439893a792a5a26598b4b1a4b293a2937293a3923210) = box30316_3_gram9_run64 :=
  run_from_eq row30316Orientation.signs 32 45 0xba41ba3131b0b130312021baba98b39893a7a195b265a26598b4b1a4b593b293a293b083804391a2a3925362b06260a1405121306120321063ba21bab498b398439893a731b592a5b26598b461a4b19454b3a0b350b3b593b293a293b0834083a073804391a2a3925362b06270326032321065ba64ba63ba31ba21ba53a9ba98b498b398439893a792a5a26598b4b1a4b293a2937293a3923210 box30316_3_gram9_run0_eq (run_from_eq row30316Orientation.signs 32 13 0xba41ba3131b0b130312021baba98b39893a7a195b265a26598b4b1a4b593b293a293b083804391a2a3925362b06260a1405121306120321063ba21bab498b398439893a731b592a5b26598b461a4b19454b3a0b350b3b593b293 box30316_3_gram9_run32_eq (box30316_3_gram9_run64_eq))

def box30316_3_gram9 : Tree 12 := .close 77 0xba41ba3131b0b130312021baba98b39893a7a195b265a26598b4b1a4b593b293a293b083804391a2a3925362b06260a1405121306120321063ba21bab498b398439893a731b592a5b26598b461a4b19454b3a0b350b3b593b293a293b0834083a073804391a2a3925362b06270326032321065ba64ba63ba31ba21ba53a9ba98b498b398439893a792a5a26598b4b1a4b293a2937293a3923210
private theorem box30316_3_gram9_checked : box30316_3_gram9.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box30316_3_gram9_run (by decide +kernel)

private def box30316_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram8_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_3_gram10_run0 : Option (Grid 12) := box30316_3_gram10_run0Rows.map Grid.ofRows
private theorem box30316_3_gram10_run0_eq : (box30316_3_gram8_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_3_gram10_run0 := by decide +kernel

private theorem box30316_3_gram10_run : box30316_3_gram8_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_3_gram10_run0 :=
  box30316_3_gram10_run0_eq

def box30316_3_gram10 : Tree 12 := .close 1 0xa098
private theorem box30316_3_gram10_checked : box30316_3_gram10.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box30316_3_gram10_run (by decide +kernel)

def box30316_3_gram8 : Tree 12 := .split 57 0x53ba31ba21baba98b498b26598b4b1a4a2b3b293a392321065ba31ba21baba98b498b39893a7a9b498b4a2b3b293321031ba21bab498b39893a7b265a265a9b498b4b1a4b19465baba98b49898b4b49898b4b49853a798b475a97598b498a398a9b498b4b49898b4b49898b464b943b9b498 9 10 (146401395876680) box30316_3_gram9 box30316_3_gram10
private theorem box30316_3_gram8_checked : box30316_3_gram8.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box30316_3_gram8_run box30316_3_gram8_left_eq box30316_3_gram8_right_eq box30316_3_gram9_checked box30316_3_gram10_checked

private def box30316_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram7_right.bind (run row30316Orientation.signs 2 0xa3988295))).map Grid.toRows)
private def box30316_3_gram11_run0 : Option (Grid 12) := box30316_3_gram11_run0Rows.map Grid.ofRows
private theorem box30316_3_gram11_run0_eq : (box30316_3_gram7_right.bind (run row30316Orientation.signs 2 0xa3988295)) = box30316_3_gram11_run0 := by decide +kernel

private theorem box30316_3_gram11_run : box30316_3_gram7_right.bind (run row30316Orientation.signs 2 0xa3988295) = box30316_3_gram11_run0 :=
  box30316_3_gram11_run0_eq

private def box30316_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram11_run0 0 0 9 10 (148177608432896) false).map Grid.toRows)
private def box30316_3_gram11_left : Option (Grid 12) := box30316_3_gram11_leftRows.map Grid.ofRows
private theorem box30316_3_gram11_left_eq : splitChild? row30316Orientation.signs box30316_3_gram11_run0 0 0 9 10 (148177608432896) false = box30316_3_gram11_left := by decide +kernel

private def box30316_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram11_run0 0 0 9 10 (148177608432896) true).map Grid.toRows)
private def box30316_3_gram11_right : Option (Grid 12) := box30316_3_gram11_rightRows.map Grid.ofRows
private theorem box30316_3_gram11_right_eq : splitChild? row30316Orientation.signs box30316_3_gram11_run0 0 0 9 10 (148177608432896) true = box30316_3_gram11_right := by decide +kernel

private def box30316_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram11_left.bind (run row30316Orientation.signs 6 0x91a221a953a775a996a5a295))).map Grid.toRows)
private def box30316_3_gram12_run0 : Option (Grid 12) := box30316_3_gram12_run0Rows.map Grid.ofRows
private theorem box30316_3_gram12_run0_eq : (box30316_3_gram11_left.bind (run row30316Orientation.signs 6 0x91a221a953a775a996a5a295)) = box30316_3_gram12_run0 := by decide +kernel

private theorem box30316_3_gram12_run : box30316_3_gram11_left.bind (run row30316Orientation.signs 6 0x91a221a953a775a996a5a295) = box30316_3_gram12_run0 :=
  box30316_3_gram12_run0_eq

private def box30316_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram12_run0 0 0 8 9 (87492275760242) false).map Grid.toRows)
private def box30316_3_gram12_left : Option (Grid 12) := box30316_3_gram12_leftRows.map Grid.ofRows
private theorem box30316_3_gram12_left_eq : splitChild? row30316Orientation.signs box30316_3_gram12_run0 0 0 8 9 (87492275760242) false = box30316_3_gram12_left := by decide +kernel

private def box30316_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram12_run0 0 0 8 9 (87492275760242) true).map Grid.toRows)
private def box30316_3_gram12_right : Option (Grid 12) := box30316_3_gram12_rightRows.map Grid.ofRows
private theorem box30316_3_gram12_right_eq : splitChild? row30316Orientation.signs box30316_3_gram12_run0 0 0 8 9 (87492275760242) true = box30316_3_gram12_right := by decide +kernel

private def box30316_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram12_left.bind (run row30316Orientation.signs 10 0xb2a121a992a5a265b1a4b19465baba98b498a398))).map Grid.toRows)
private def box30316_3_gram13_run0 : Option (Grid 12) := box30316_3_gram13_run0Rows.map Grid.ofRows
private theorem box30316_3_gram13_run0_eq : (box30316_3_gram12_left.bind (run row30316Orientation.signs 10 0xb2a121a992a5a265b1a4b19465baba98b498a398)) = box30316_3_gram13_run0 := by decide +kernel

private theorem box30316_3_gram13_run : box30316_3_gram12_left.bind (run row30316Orientation.signs 10 0xb2a121a992a5a265b1a4b19465baba98b498a398) = box30316_3_gram13_run0 :=
  box30316_3_gram13_run0_eq

private def box30316_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram13_run0 0 0 9 10 (131623669541200) false).map Grid.toRows)
private def box30316_3_gram13_left : Option (Grid 12) := box30316_3_gram13_leftRows.map Grid.ofRows
private theorem box30316_3_gram13_left_eq : splitChild? row30316Orientation.signs box30316_3_gram13_run0 0 0 9 10 (131623669541200) false = box30316_3_gram13_left := by decide +kernel

private def box30316_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram13_run0 0 0 9 10 (131623669541200) true).map Grid.toRows)
private def box30316_3_gram13_right : Option (Grid 12) := box30316_3_gram13_rightRows.map Grid.ofRows
private theorem box30316_3_gram13_right_eq : splitChild? row30316Orientation.signs box30316_3_gram13_run0 0 0 9 10 (131623669541200) true = box30316_3_gram13_right := by decide +kernel

private def box30316_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram13_left.bind (run row30316Orientation.signs 32 0x432131b02130321032a921a8429893a731b592a5a195a265b1a482948194a293829365a2b1a291a2a3924392b562b062b0326032b2a142a142512130321042ba32a921a9b39893a792a5a1953195b265a265b1a4a29365a2b1a291a2a39221303120321031ba32a921a942b854a793a753a792a5a195b1a4a293829391a2a392321031ba75a963a932a921a993a796a592a5a295a19591a2))).map Grid.toRows)
private def box30316_3_gram14_run0 : Option (Grid 12) := box30316_3_gram14_run0Rows.map Grid.ofRows
private theorem box30316_3_gram14_run0_eq : (box30316_3_gram13_left.bind (run row30316Orientation.signs 32 0x432131b02130321032a921a8429893a731b592a5a195a265b1a482948194a293829365a2b1a291a2a3924392b562b062b0326032b2a142a142512130321042ba32a921a9b39893a792a5a1953195b265a265b1a4a29365a2b1a291a2a39221303120321031ba32a921a942b854a793a753a792a5a195b1a4a293829391a2a392321031ba75a963a932a921a993a796a592a5a295a19591a2)) = box30316_3_gram14_run0 := by decide +kernel

private def box30316_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram14_run0.bind (run row30316Orientation.signs 32 0x432131b02130321032a921a8429893a731b592a5a195a265b1a482948194a293829365a2b1a291a2a3924392b562b062b0326032b2a142a142512130321042ba32a921a9b39893a792a5a1953195b265a265b1a4a29365a2))).map Grid.toRows)
private def box30316_3_gram14_run32 : Option (Grid 12) := box30316_3_gram14_run32Rows.map Grid.ofRows
private theorem box30316_3_gram14_run32_eq : (box30316_3_gram14_run0.bind (run row30316Orientation.signs 32 0x432131b02130321032a921a8429893a731b592a5a195a265b1a482948194a293829365a2b1a291a2a3924392b562b062b0326032b2a142a142512130321042ba32a921a9b39893a792a5a1953195b265a265b1a4a29365a2)) = box30316_3_gram14_run32 := by decide +kernel

private def box30316_3_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram14_run32.bind (run row30316Orientation.signs 12 0x432131b02130321032a921a8429893a731b592a5a195a265))).map Grid.toRows)
private def box30316_3_gram14_run64 : Option (Grid 12) := box30316_3_gram14_run64Rows.map Grid.ofRows
private theorem box30316_3_gram14_run64_eq : (box30316_3_gram14_run32.bind (run row30316Orientation.signs 12 0x432131b02130321032a921a8429893a731b592a5a195a265)) = box30316_3_gram14_run64 := by decide +kernel

private theorem box30316_3_gram14_run : box30316_3_gram13_left.bind (run row30316Orientation.signs 76 0x432131b02130321032a921a8429893a731b592a5a195a265b1a482948194a293829365a2b1a291a2a3924392b562b062b0326032b2a142a142512130321042ba32a921a9b39893a792a5a1953195b265a265b1a4a29365a2b1a291a2a39221303120321031ba32a921a942b854a793a753a792a5a195b1a4a293829391a2a392321031ba75a963a932a921a993a796a592a5a295a19591a2) = box30316_3_gram14_run64 :=
  run_from_eq row30316Orientation.signs 32 44 0x432131b02130321032a921a8429893a731b592a5a195a265b1a482948194a293829365a2b1a291a2a3924392b562b062b0326032b2a142a142512130321042ba32a921a9b39893a792a5a1953195b265a265b1a4a29365a2b1a291a2a39221303120321031ba32a921a942b854a793a753a792a5a195b1a4a293829391a2a392321031ba75a963a932a921a993a796a592a5a295a19591a2 box30316_3_gram14_run0_eq (run_from_eq row30316Orientation.signs 32 12 0x432131b02130321032a921a8429893a731b592a5a195a265b1a482948194a293829365a2b1a291a2a3924392b562b062b0326032b2a142a142512130321042ba32a921a9b39893a792a5a1953195b265a265b1a4a29365a2 box30316_3_gram14_run32_eq (box30316_3_gram14_run64_eq))

def box30316_3_gram14 : Tree 12 := .close 76 0x432131b02130321032a921a8429893a731b592a5a195a265b1a482948194a293829365a2b1a291a2a3924392b562b062b0326032b2a142a142512130321042ba32a921a9b39893a792a5a1953195b265a265b1a4a29365a2b1a291a2a39221303120321031ba32a921a942b854a793a753a792a5a195b1a4a293829391a2a392321031ba75a963a932a921a993a796a592a5a295a19591a2
private theorem box30316_3_gram14_checked : box30316_3_gram14.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box30316_3_gram14_run (by decide +kernel)

private def box30316_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram13_right.bind (run row30316Orientation.signs 32 0x631061baa69763b5a195b1a4968465a291a2b56286b153b164a1b2a160a1ba61a46121306120312064ba61ba31ba21ba86b9a697b1a6a195b265a265b1a48194a0b3b293a293a07391a2a392b0626152b0327032603264a1b2a12130321096ba65ba63ba61ba31ba21ba72a961a9ba98b398a39893a7a69761a5a19591a4))).map Grid.toRows)
private def box30316_3_gram15_run0 : Option (Grid 12) := box30316_3_gram15_run0Rows.map Grid.ofRows
private theorem box30316_3_gram15_run0_eq : (box30316_3_gram13_right.bind (run row30316Orientation.signs 32 0x631061baa69763b5a195b1a4968465a291a2b56286b153b164a1b2a160a1ba61a46121306120312064ba61ba31ba21ba86b9a697b1a6a195b265a265b1a48194a0b3b293a293a07391a2a392b0626152b0327032603264a1b2a12130321096ba65ba63ba61ba31ba21ba72a961a9ba98b398a39893a7a69761a5a19591a4)) = box30316_3_gram15_run0 := by decide +kernel

private def box30316_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram15_run0.bind (run row30316Orientation.signs 31 0x631061baa69763b5a195b1a4968465a291a2b56286b153b164a1b2a160a1ba61a46121306120312064ba61ba31ba21ba86b9a697b1a6a195b265a265b1a4))).map Grid.toRows)
private def box30316_3_gram15_run32 : Option (Grid 12) := box30316_3_gram15_run32Rows.map Grid.ofRows
private theorem box30316_3_gram15_run32_eq : (box30316_3_gram15_run0.bind (run row30316Orientation.signs 31 0x631061baa69763b5a195b1a4968465a291a2b56286b153b164a1b2a160a1ba61a46121306120312064ba61ba31ba21ba86b9a697b1a6a195b265a265b1a4)) = box30316_3_gram15_run32 := by decide +kernel

private theorem box30316_3_gram15_run : box30316_3_gram13_right.bind (run row30316Orientation.signs 63 0x631061baa69763b5a195b1a4968465a291a2b56286b153b164a1b2a160a1ba61a46121306120312064ba61ba31ba21ba86b9a697b1a6a195b265a265b1a48194a0b3b293a293a07391a2a392b0626152b0327032603264a1b2a12130321096ba65ba63ba61ba31ba21ba72a961a9ba98b398a39893a7a69761a5a19591a4) = box30316_3_gram15_run32 :=
  run_from_eq row30316Orientation.signs 32 31 0x631061baa69763b5a195b1a4968465a291a2b56286b153b164a1b2a160a1ba61a46121306120312064ba61ba31ba21ba86b9a697b1a6a195b265a265b1a48194a0b3b293a293a07391a2a392b0626152b0327032603264a1b2a12130321096ba65ba63ba61ba31ba21ba72a961a9ba98b398a39893a7a69761a5a19591a4 box30316_3_gram15_run0_eq (box30316_3_gram15_run32_eq)

def box30316_3_gram15 : Tree 12 := .close 63 0x631061baa69763b5a195b1a4968465a291a2b56286b153b164a1b2a160a1ba61a46121306120312064ba61ba31ba21ba86b9a697b1a6a195b265a265b1a48194a0b3b293a293a07391a2a392b0626152b0327032603264a1b2a12130321096ba65ba63ba61ba31ba21ba72a961a9ba98b398a39893a7a69761a5a19591a4
private theorem box30316_3_gram15_checked : box30316_3_gram15.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box30316_3_gram15_run (by decide +kernel)

def box30316_3_gram13 : Tree 12 := .split 10 0xb2a121a992a5a265b1a4b19465baba98b498a398 9 10 (131623669541200) box30316_3_gram14 box30316_3_gram15
private theorem box30316_3_gram13_checked : box30316_3_gram13.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box30316_3_gram13_run box30316_3_gram13_left_eq box30316_3_gram13_right_eq box30316_3_gram14_checked box30316_3_gram15_checked

private def box30316_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram12_right.bind (run row30316Orientation.signs 32 0xb094908490b3b0538043b0624062904250b164a1b2a142a160a140a1405150212130612042ba61ba31ba21ba43b961a940a6b265a0b350b3b593b293a293a983a073b1a2b0626132b0326032b2a14251321054ba63ba31ba21ba53a9b39893a7b265a265b1a4b19465ba64ba64b9ba98b498a3985398))).map Grid.toRows)
private def box30316_3_gram16_run0 : Option (Grid 12) := box30316_3_gram16_run0Rows.map Grid.ofRows
private theorem box30316_3_gram16_run0_eq : (box30316_3_gram12_right.bind (run row30316Orientation.signs 32 0xb094908490b3b0538043b0624062904250b164a1b2a142a160a140a1405150212130612042ba61ba31ba21ba43b961a940a6b265a0b350b3b593b293a293a983a073b1a2b0626132b0326032b2a14251321054ba63ba31ba21ba53a9b39893a7b265a265b1a4b19465ba64ba64b9ba98b498a3985398)) = box30316_3_gram16_run0 := by decide +kernel

private def box30316_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram16_run0.bind (run row30316Orientation.signs 27 0xb094908490b3b0538043b0624062904250b164a1b2a142a160a140a1405150212130612042ba61ba31ba21ba43b961a940a6b265a0b3))).map Grid.toRows)
private def box30316_3_gram16_run32 : Option (Grid 12) := box30316_3_gram16_run32Rows.map Grid.ofRows
private theorem box30316_3_gram16_run32_eq : (box30316_3_gram16_run0.bind (run row30316Orientation.signs 27 0xb094908490b3b0538043b0624062904250b164a1b2a142a160a140a1405150212130612042ba61ba31ba21ba43b961a940a6b265a0b3)) = box30316_3_gram16_run32 := by decide +kernel

private theorem box30316_3_gram16_run : box30316_3_gram12_right.bind (run row30316Orientation.signs 59 0xb094908490b3b0538043b0624062904250b164a1b2a142a160a140a1405150212130612042ba61ba31ba21ba43b961a940a6b265a0b350b3b593b293a293a983a073b1a2b0626132b0326032b2a14251321054ba63ba31ba21ba53a9b39893a7b265a265b1a4b19465ba64ba64b9ba98b498a3985398) = box30316_3_gram16_run32 :=
  run_from_eq row30316Orientation.signs 32 27 0xb094908490b3b0538043b0624062904250b164a1b2a142a160a140a1405150212130612042ba61ba31ba21ba43b961a940a6b265a0b350b3b593b293a293a983a073b1a2b0626132b0326032b2a14251321054ba63ba31ba21ba53a9b39893a7b265a265b1a4b19465ba64ba64b9ba98b498a3985398 box30316_3_gram16_run0_eq (box30316_3_gram16_run32_eq)

def box30316_3_gram16 : Tree 12 := .close 59 0xb094908490b3b0538043b0624062904250b164a1b2a142a160a140a1405150212130612042ba61ba31ba21ba43b961a940a6b265a0b350b3b593b293a293a983a073b1a2b0626132b0326032b2a14251321054ba63ba31ba21ba53a9b39893a7b265a265b1a4b19465ba64ba64b9ba98b498a3985398
private theorem box30316_3_gram16_checked : box30316_3_gram16.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box30316_3_gram16_run (by decide +kernel)

def box30316_3_gram12 : Tree 12 := .split 6 0x91a221a953a775a996a5a295 8 9 (87492275760242) box30316_3_gram13 box30316_3_gram16
private theorem box30316_3_gram12_checked : box30316_3_gram12.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box30316_3_gram12_run box30316_3_gram12_left_eq box30316_3_gram12_right_eq box30316_3_gram13_checked box30316_3_gram16_checked

private def box30316_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram11_right.bind (run row30316Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30316_3_gram17_run0 : Option (Grid 12) := box30316_3_gram17_run0Rows.map Grid.ofRows
private theorem box30316_3_gram17_run0_eq : (box30316_3_gram11_right.bind (run row30316Orientation.signs 1 0xa098)) = box30316_3_gram17_run0 := by decide +kernel

private theorem box30316_3_gram17_run : box30316_3_gram11_right.bind (run row30316Orientation.signs 1 0xa098) = box30316_3_gram17_run0 :=
  box30316_3_gram17_run0_eq

def box30316_3_gram17 : Tree 12 := .close 1 0xa098
private theorem box30316_3_gram17_checked : box30316_3_gram17.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box30316_3_gram17_run (by decide +kernel)

def box30316_3_gram11 : Tree 12 := .split 2 0xa3988295 9 10 (148177608432896) box30316_3_gram12 box30316_3_gram17
private theorem box30316_3_gram11_checked : box30316_3_gram11.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box30316_3_gram11_run box30316_3_gram11_left_eq box30316_3_gram11_right_eq box30316_3_gram12_checked box30316_3_gram17_checked

def box30316_3_gram7 : Tree 12 := .split 1 0x96ba 8 9 (63937605559042) box30316_3_gram8 box30316_3_gram11
private theorem box30316_3_gram7_checked : box30316_3_gram7.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30316_3_gram7_run box30316_3_gram7_left_eq box30316_3_gram7_right_eq box30316_3_gram8_checked box30316_3_gram11_checked

def box30316_3_gram1 : Tree 12 := .split 1 0xb498 9 10 (115069730649504) box30316_3_gram2 box30316_3_gram7
private theorem box30316_3_gram1_checked : box30316_3_gram1.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30316_3_gram1_run box30316_3_gram1_left_eq box30316_3_gram1_right_eq box30316_3_gram2_checked box30316_3_gram7_checked

private def box30316_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram0_right.bind (run row30316Orientation.signs 25 0x21a931a8819491a2a293a392321021a931a88194985391a221a954a753a7a38782938792a972759892a5a29582959184a983))).map Grid.toRows)
private def box30316_3_gram18_run0 : Option (Grid 12) := box30316_3_gram18_run0Rows.map Grid.ofRows
private theorem box30316_3_gram18_run0_eq : (box30316_3_gram0_right.bind (run row30316Orientation.signs 25 0x21a931a8819491a2a293a392321021a931a88194985391a221a954a753a7a38782938792a972759892a5a29582959184a983)) = box30316_3_gram18_run0 := by decide +kernel

private theorem box30316_3_gram18_run : box30316_3_gram0_right.bind (run row30316Orientation.signs 25 0x21a931a8819491a2a293a392321021a931a88194985391a221a954a753a7a38782938792a972759892a5a29582959184a983) = box30316_3_gram18_run0 :=
  box30316_3_gram18_run0_eq

private def box30316_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram18_run0 0 0 9 10 (89286784893555) false).map Grid.toRows)
private def box30316_3_gram18_left : Option (Grid 12) := box30316_3_gram18_leftRows.map Grid.ofRows
private theorem box30316_3_gram18_left_eq : splitChild? row30316Orientation.signs box30316_3_gram18_run0 0 0 9 10 (89286784893555) false = box30316_3_gram18_left := by decide +kernel

private def box30316_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30316Orientation.signs box30316_3_gram18_run0 0 0 9 10 (89286784893555) true).map Grid.toRows)
private def box30316_3_gram18_right : Option (Grid 12) := box30316_3_gram18_rightRows.map Grid.ofRows
private theorem box30316_3_gram18_right_eq : splitChild? row30316Orientation.signs box30316_3_gram18_run0 0 0 9 10 (89286784893555) true = box30316_3_gram18_right := by decide +kernel

private def box30316_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram18_left.bind (run row30316Orientation.signs 9 0x21a8a29792a521a5a295a19591a4819491a2))).map Grid.toRows)
private def box30316_3_gram19_run0 : Option (Grid 12) := box30316_3_gram19_run0Rows.map Grid.ofRows
private theorem box30316_3_gram19_run0_eq : (box30316_3_gram18_left.bind (run row30316Orientation.signs 9 0x21a8a29792a521a5a295a19591a4819491a2)) = box30316_3_gram19_run0 := by decide +kernel

private theorem box30316_3_gram19_run : box30316_3_gram18_left.bind (run row30316Orientation.signs 9 0x21a8a29792a521a5a295a19591a4819491a2) = box30316_3_gram19_run0 :=
  box30316_3_gram19_run0_eq

def box30316_3_gram19 : Tree 12 := .close 9 0x21a8a29792a521a5a295a19591a4819491a2
private theorem box30316_3_gram19_checked : box30316_3_gram19.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box30316_3_gram19_run (by decide +kernel)

private def box30316_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram18_right.bind (run row30316Orientation.signs 32 0x9842983242a18251425182312130312042ba32a921a954b831a893a792a591a48194b5938593b293a2938293a98391a221a942b8b498a398539893a798a4a293a3923210))).map Grid.toRows)
private def box30316_3_gram20_run0 : Option (Grid 12) := box30316_3_gram20_run0Rows.map Grid.ofRows
private theorem box30316_3_gram20_run0_eq : (box30316_3_gram18_right.bind (run row30316Orientation.signs 32 0x9842983242a18251425182312130312042ba32a921a954b831a893a792a591a48194b5938593b293a2938293a98391a221a942b8b498a398539893a798a4a293a3923210)) = box30316_3_gram20_run0 := by decide +kernel

private def box30316_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30316_3_gram20_run0.bind (run row30316Orientation.signs 2 0x98429832))).map Grid.toRows)
private def box30316_3_gram20_run32 : Option (Grid 12) := box30316_3_gram20_run32Rows.map Grid.ofRows
private theorem box30316_3_gram20_run32_eq : (box30316_3_gram20_run0.bind (run row30316Orientation.signs 2 0x98429832)) = box30316_3_gram20_run32 := by decide +kernel

private theorem box30316_3_gram20_run : box30316_3_gram18_right.bind (run row30316Orientation.signs 34 0x9842983242a18251425182312130312042ba32a921a954b831a893a792a591a48194b5938593b293a2938293a98391a221a942b8b498a398539893a798a4a293a3923210) = box30316_3_gram20_run32 :=
  run_from_eq row30316Orientation.signs 32 2 0x9842983242a18251425182312130312042ba32a921a954b831a893a792a591a48194b5938593b293a2938293a98391a221a942b8b498a398539893a798a4a293a3923210 box30316_3_gram20_run0_eq (box30316_3_gram20_run32_eq)

def box30316_3_gram20 : Tree 12 := .close 34 0x9842983242a18251425182312130312042ba32a921a954b831a893a792a591a48194b5938593b293a2938293a98391a221a942b8b498a398539893a798a4a293a3923210
private theorem box30316_3_gram20_checked : box30316_3_gram20.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box30316_3_gram20_run (by decide +kernel)

def box30316_3_gram18 : Tree 12 := .split 25 0x21a931a8819491a2a293a392321021a931a88194985391a221a954a753a7a38782938792a972759892a5a29582959184a983 9 10 (89286784893555) box30316_3_gram19 box30316_3_gram20
private theorem box30316_3_gram18_checked : box30316_3_gram18.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30316_3_gram18_run box30316_3_gram18_left_eq box30316_3_gram18_right_eq box30316_3_gram19_checked box30316_3_gram20_checked

def box30316_3_gram0 : Tree 12 := .split 8 0x85a6b2a5ba65a26565ba61a5ba6565a2 8 9 (111046945961443) box30316_3_gram1 box30316_3_gram18
private theorem box30316_3_gram0_checked : box30316_3_gram0.checkToFrom row30316Orientation.signs (fun _ => false) box30316_3_start = true :=
  Tree.checkToFrom_split_eq box30316_3_gram0_run box30316_3_gram0_left_eq box30316_3_gram0_right_eq box30316_3_gram1_checked box30316_3_gram18_checked

def box30316_3 : CoherenceTree 12 := .box box30316_3_gram0

theorem box30316_3_checked : box30316_3.withAngles row30316Pattern row30316Orientation.signs row30316Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30316Pattern) (s := row30316Orientation.signs) (cuts := row30316Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30316_3_gram0)
    box30316_3_start_eq box30316_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
