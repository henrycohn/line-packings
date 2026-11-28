module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11157_13_start : Option (Grid 12) := box11157_13_startRows.map Grid.ofRows
private theorem box11157_13_start_eq : (some (angleStart row11157Pattern row11157Cuts (209329421742506, 209698857649439))) = box11157_13_start := by decide +kernel

private def box11157_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_13_start.bind (run row11157Orientation.signs 4 0x95a895ba84a9a385))).map Grid.toRows)
private def box11157_13_gram0_run0 : Option (Grid 12) := box11157_13_gram0_run0Rows.map Grid.ofRows
private theorem box11157_13_gram0_run0_eq : (box11157_13_start.bind (run row11157Orientation.signs 4 0x95a895ba84a9a385)) = box11157_13_gram0_run0 := by decide +kernel

private theorem box11157_13_gram0_run : box11157_13_start.bind (run row11157Orientation.signs 4 0x95a895ba84a9a385) = box11157_13_gram0_run0 :=
  box11157_13_gram0_run0_eq

private def box11157_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_13_gram0_run0 0 0 4 8 (97753605639841) false).map Grid.toRows)
private def box11157_13_gram0_left : Option (Grid 12) := box11157_13_gram0_leftRows.map Grid.ofRows
private theorem box11157_13_gram0_left_eq : splitChild? row11157Orientation.signs box11157_13_gram0_run0 0 0 4 8 (97753605639841) false = box11157_13_gram0_left := by decide +kernel

private def box11157_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_13_gram0_run0 0 0 4 8 (97753605639841) true).map Grid.toRows)
private def box11157_13_gram0_right : Option (Grid 12) := box11157_13_gram0_rightRows.map Grid.ofRows
private theorem box11157_13_gram0_right_eq : splitChild? row11157Orientation.signs box11157_13_gram0_run0 0 0 4 8 (97753605639841) true = box11157_13_gram0_right := by decide +kernel

private theorem box11157_13_gram1_run : box11157_13_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_13_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_13_gram0_left

private def box11157_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_13_gram0_left 0 0 4 8 (63814988796721) false).map Grid.toRows)
private def box11157_13_gram1_left : Option (Grid 12) := box11157_13_gram1_leftRows.map Grid.ofRows
private theorem box11157_13_gram1_left_eq : splitChild? row11157Orientation.signs box11157_13_gram0_left 0 0 4 8 (63814988796721) false = box11157_13_gram1_left := by decide +kernel

private def box11157_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_13_gram0_left 0 0 4 8 (63814988796721) true).map Grid.toRows)
private def box11157_13_gram1_right : Option (Grid 12) := box11157_13_gram1_rightRows.map Grid.ofRows
private theorem box11157_13_gram1_right_eq : splitChild? row11157Orientation.signs box11157_13_gram0_left 0 0 4 8 (63814988796721) true = box11157_13_gram1_right := by decide +kernel

private def box11157_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_13_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_13_gram2_run0 : Option (Grid 12) := box11157_13_gram2_run0Rows.map Grid.ofRows
private theorem box11157_13_gram2_run0_eq : (box11157_13_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_13_gram2_run0 := by decide +kernel

private theorem box11157_13_gram2_run : box11157_13_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_13_gram2_run0 :=
  box11157_13_gram2_run0_eq

def box11157_13_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_13_gram2_checked : box11157_13_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_13_gram2_run (by decide +kernel)

private theorem box11157_13_gram3_run : box11157_13_gram1_right.bind (run row11157Orientation.signs 0 0x0) = box11157_13_gram1_right :=
  run_from_zero row11157Orientation.signs 0 box11157_13_gram1_right

private def box11157_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_13_gram1_right 0 0 4 8 (80784297218281) false).map Grid.toRows)
private def box11157_13_gram3_left : Option (Grid 12) := box11157_13_gram3_leftRows.map Grid.ofRows
private theorem box11157_13_gram3_left_eq : splitChild? row11157Orientation.signs box11157_13_gram1_right 0 0 4 8 (80784297218281) false = box11157_13_gram3_left := by decide +kernel

private def box11157_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_13_gram1_right 0 0 4 8 (80784297218281) true).map Grid.toRows)
private def box11157_13_gram3_right : Option (Grid 12) := box11157_13_gram3_rightRows.map Grid.ofRows
private theorem box11157_13_gram3_right_eq : splitChild? row11157Orientation.signs box11157_13_gram1_right 0 0 4 8 (80784297218281) true = box11157_13_gram3_right := by decide +kernel

private def box11157_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_13_gram3_left.bind (run row11157Orientation.signs 7 0xb4a884b5b4a5b48554a854868694))).map Grid.toRows)
private def box11157_13_gram4_run0 : Option (Grid 12) := box11157_13_gram4_run0Rows.map Grid.ofRows
private theorem box11157_13_gram4_run0_eq : (box11157_13_gram3_left.bind (run row11157Orientation.signs 7 0xb4a884b5b4a5b48554a854868694)) = box11157_13_gram4_run0 := by decide +kernel

private theorem box11157_13_gram4_run : box11157_13_gram3_left.bind (run row11157Orientation.signs 7 0xb4a884b5b4a5b48554a854868694) = box11157_13_gram4_run0 :=
  box11157_13_gram4_run0_eq

def box11157_13_gram4 : Tree 12 := .close 7 0xb4a884b5b4a5b48554a854868694
private theorem box11157_13_gram4_checked : box11157_13_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11157_13_gram4_run (by decide +kernel)

private def box11157_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_13_gram3_right.bind (run row11157Orientation.signs 25 0xb64161b7b176b1a4b69461848163b67163b7b386b4a5b1a4b69454bab4a8a176b4a5b485a684a7b9b9a854a854868694a984))).map Grid.toRows)
private def box11157_13_gram5_run0 : Option (Grid 12) := box11157_13_gram5_run0Rows.map Grid.ofRows
private theorem box11157_13_gram5_run0_eq : (box11157_13_gram3_right.bind (run row11157Orientation.signs 25 0xb64161b7b176b1a4b69461848163b67163b7b386b4a5b1a4b69454bab4a8a176b4a5b485a684a7b9b9a854a854868694a984)) = box11157_13_gram5_run0 := by decide +kernel

private theorem box11157_13_gram5_run : box11157_13_gram3_right.bind (run row11157Orientation.signs 25 0xb64161b7b176b1a4b69461848163b67163b7b386b4a5b1a4b69454bab4a8a176b4a5b485a684a7b9b9a854a854868694a984) = box11157_13_gram5_run0 :=
  box11157_13_gram5_run0_eq

def box11157_13_gram5 : Tree 12 := .close 25 0xb64161b7b176b1a4b69461848163b67163b7b386b4a5b1a4b69454bab4a8a176b4a5b485a684a7b9b9a854a854868694a984
private theorem box11157_13_gram5_checked : box11157_13_gram5.checkToFrom row11157Orientation.signs (fun _ => false) box11157_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box11157_13_gram5_run (by decide +kernel)

def box11157_13_gram3 : Tree 12 := .split 0 0x0 4 8 (80784297218281) box11157_13_gram4 box11157_13_gram5
private theorem box11157_13_gram3_checked : box11157_13_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11157_13_gram3_run box11157_13_gram3_left_eq box11157_13_gram3_right_eq box11157_13_gram4_checked box11157_13_gram5_checked

def box11157_13_gram1 : Tree 12 := .split 0 0x0 4 8 (63814988796721) box11157_13_gram2 box11157_13_gram3
private theorem box11157_13_gram1_checked : box11157_13_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_13_gram1_run box11157_13_gram1_left_eq box11157_13_gram1_right_eq box11157_13_gram2_checked box11157_13_gram3_checked

private def box11157_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_13_gram0_right.bind (run row11157Orientation.signs 32 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a197849643864286b176a685b2858694a684918461842184a964926482648254816340314310a7b9b9a8b6a8b3a863b781a68496b386a38643864286b685a68563758694a68465846184a9648254b1838163403181a68496b38643864286b685a68563754365b1a48694a68465848496869484968694b4a863a8849686948496928586948254))).map Grid.toRows)
private def box11157_13_gram6_run0 : Option (Grid 12) := box11157_13_gram6_run0Rows.map Grid.ofRows
private theorem box11157_13_gram6_run0_eq : (box11157_13_gram0_right.bind (run row11157Orientation.signs 32 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a197849643864286b176a685b2858694a684918461842184a964926482648254816340314310a7b9b9a8b6a8b3a863b781a68496b386a38643864286b685a68563758694a68465846184a9648254b1838163403181a68496b38643864286b685a68563754365b1a48694a68465848496869484968694b4a863a8849686948496928586948254)) = box11157_13_gram6_run0 := by decide +kernel

private def box11157_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_13_gram6_run0.bind (run row11157Orientation.signs 32 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a197849643864286b176a685b2858694a684918461842184a964926482648254816340314310a7b9b9a8b6a8b3a863b781a68496b386a38643864286b685a68563758694a684))).map Grid.toRows)
private def box11157_13_gram6_run32 : Option (Grid 12) := box11157_13_gram6_run32Rows.map Grid.ofRows
private theorem box11157_13_gram6_run32_eq : (box11157_13_gram6_run0.bind (run row11157Orientation.signs 32 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a197849643864286b176a685b2858694a684918461842184a964926482648254816340314310a7b9b9a8b6a8b3a863b781a68496b386a38643864286b685a68563758694a684)) = box11157_13_gram6_run32 := by decide +kernel

private def box11157_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_13_gram6_run32.bind (run row11157Orientation.signs 32 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a19784964386))).map Grid.toRows)
private def box11157_13_gram6_run64 : Option (Grid 12) := box11157_13_gram6_run64Rows.map Grid.ofRows
private theorem box11157_13_gram6_run64_eq : (box11157_13_gram6_run32.bind (run row11157Orientation.signs 32 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a19784964386)) = box11157_13_gram6_run64 := by decide +kernel

private def box11157_13_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_13_gram6_run64.bind (run row11157Orientation.signs 3 0xb24121303210))).map Grid.toRows)
private def box11157_13_gram6_run96 : Option (Grid 12) := box11157_13_gram6_run96Rows.map Grid.ofRows
private theorem box11157_13_gram6_run96_eq : (box11157_13_gram6_run64.bind (run row11157Orientation.signs 3 0xb24121303210)) = box11157_13_gram6_run96 := by decide +kernel

private theorem box11157_13_gram6_run : box11157_13_gram0_right.bind (run row11157Orientation.signs 99 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a197849643864286b176a685b2858694a684918461842184a964926482648254816340314310a7b9b9a8b6a8b3a863b781a68496b386a38643864286b685a68563758694a68465846184a9648254b1838163403181a68496b38643864286b685a68563754365b1a48694a68465848496869484968694b4a863a8849686948496928586948254) = box11157_13_gram6_run96 :=
  run_from_eq row11157Orientation.signs 32 67 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a197849643864286b176a685b2858694a684918461842184a964926482648254816340314310a7b9b9a8b6a8b3a863b781a68496b386a38643864286b685a68563758694a68465846184a9648254b1838163403181a68496b38643864286b685a68563754365b1a48694a68465848496869484968694b4a863a8849686948496928586948254 box11157_13_gram6_run0_eq (run_from_eq row11157Orientation.signs 32 35 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a197849643864286b176a685b2858694a684918461842184a964926482648254816340314310a7b9b9a8b6a8b3a863b781a68496b386a38643864286b685a68563758694a684 box11157_13_gram6_run32_eq (run_from_eq row11157Orientation.signs 32 3 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a19784964386 box11157_13_gram6_run64_eq (box11157_13_gram6_run96_eq)))

def box11157_13_gram6 : Tree 12 := .close 99 0xb2412130321021b9b1a932b8b9a8b4a8b3a88496a386a186b176b285869461949184a964926482648254816391b2b142a34121404310b1a9b9a8b6a8b4a863b7a197849643864286b176a685b2858694a684918461842184a964926482648254816340314310a7b9b9a8b6a8b3a863b781a68496b386a38643864286b685a68563758694a68465846184a9648254b1838163403181a68496b38643864286b685a68563754365b1a48694a68465848496869484968694b4a863a8849686948496928586948254
private theorem box11157_13_gram6_checked : box11157_13_gram6.checkToFrom row11157Orientation.signs (fun _ => false) box11157_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_13_gram6_run (by decide +kernel)

def box11157_13_gram0 : Tree 12 := .split 4 0x95a895ba84a9a385 4 8 (97753605639841) box11157_13_gram1 box11157_13_gram6
private theorem box11157_13_gram0_checked : box11157_13_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_13_start = true :=
  Tree.checkToFrom_split_eq box11157_13_gram0_run box11157_13_gram0_left_eq box11157_13_gram0_right_eq box11157_13_gram1_checked box11157_13_gram6_checked

def box11157_13 : CoherenceTree 12 := .box box11157_13_gram0

theorem box11157_13_checked : box11157_13.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11157_13_gram0)
    box11157_13_start_eq box11157_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
