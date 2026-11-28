module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11391_3_start : Option (Grid 12) := box11391_3_startRows.map Grid.ofRows
private theorem box11391_3_start_eq : (some (angleStart row11391Pattern row11391Cuts (204896190859312, 205265626766245))) = box11391_3_start := by decide +kernel

private def box11391_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_start.bind (run row11391Orientation.signs 11 0x213040313270a2b6b2767081a384a1848143b3724381))).map Grid.toRows)
private def box11391_3_gram0_run0 : Option (Grid 12) := box11391_3_gram0_run0Rows.map Grid.ofRows
private theorem box11391_3_gram0_run0_eq : (box11391_3_start.bind (run row11391Orientation.signs 11 0x213040313270a2b6b2767081a384a1848143b3724381)) = box11391_3_gram0_run0 := by decide +kernel

private theorem box11391_3_gram0_run : box11391_3_start.bind (run row11391Orientation.signs 11 0x213040313270a2b6b2767081a384a1848143b3724381) = box11391_3_gram0_run0 :=
  box11391_3_gram0_run0_eq

private def box11391_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram0_run0 0 0 5 10 (111046945961443) false).map Grid.toRows)
private def box11391_3_gram0_left : Option (Grid 12) := box11391_3_gram0_leftRows.map Grid.ofRows
private theorem box11391_3_gram0_left_eq : splitChild? row11391Orientation.signs box11391_3_gram0_run0 0 0 5 10 (111046945961443) false = box11391_3_gram0_left := by decide +kernel

private def box11391_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram0_run0 0 0 5 10 (111046945961443) true).map Grid.toRows)
private def box11391_3_gram0_right : Option (Grid 12) := box11391_3_gram0_rightRows.map Grid.ofRows
private theorem box11391_3_gram0_right_eq : splitChild? row11391Orientation.signs box11391_3_gram0_run0 0 0 5 10 (111046945961443) true = box11391_3_gram0_right := by decide +kernel

private theorem box11391_3_gram1_run : box11391_3_gram0_left.bind (run row11391Orientation.signs 0 0x0) = box11391_3_gram0_left :=
  run_from_zero row11391Orientation.signs 0 box11391_3_gram0_left

private def box11391_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram0_left 0 0 5 11 (-108991267979341) false).map Grid.toRows)
private def box11391_3_gram1_left : Option (Grid 12) := box11391_3_gram1_leftRows.map Grid.ofRows
private theorem box11391_3_gram1_left_eq : splitChild? row11391Orientation.signs box11391_3_gram0_left 0 0 5 11 (-108991267979341) false = box11391_3_gram1_left := by decide +kernel

private def box11391_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram0_left 0 0 5 11 (-108991267979341) true).map Grid.toRows)
private def box11391_3_gram1_right : Option (Grid 12) := box11391_3_gram1_rightRows.map Grid.ofRows
private theorem box11391_3_gram1_right_eq : splitChild? row11391Orientation.signs box11391_3_gram0_left 0 0 5 11 (-108991267979341) true = box11391_3_gram1_right := by decide +kernel

private def box11391_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram1_left.bind (run row11391Orientation.signs 1 0x65ba))).map Grid.toRows)
private def box11391_3_gram2_run0 : Option (Grid 12) := box11391_3_gram2_run0Rows.map Grid.ofRows
private theorem box11391_3_gram2_run0_eq : (box11391_3_gram1_left.bind (run row11391Orientation.signs 1 0x65ba)) = box11391_3_gram2_run0 := by decide +kernel

private theorem box11391_3_gram2_run : box11391_3_gram1_left.bind (run row11391Orientation.signs 1 0x65ba) = box11391_3_gram2_run0 :=
  box11391_3_gram2_run0_eq

private def box11391_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram2_run0 0 0 5 10 (63937605559042) false).map Grid.toRows)
private def box11391_3_gram2_left : Option (Grid 12) := box11391_3_gram2_leftRows.map Grid.ofRows
private theorem box11391_3_gram2_left_eq : splitChild? row11391Orientation.signs box11391_3_gram2_run0 0 0 5 10 (63937605559042) false = box11391_3_gram2_left := by decide +kernel

private def box11391_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram2_run0 0 0 5 10 (63937605559042) true).map Grid.toRows)
private def box11391_3_gram2_right : Option (Grid 12) := box11391_3_gram2_rightRows.map Grid.ofRows
private theorem box11391_3_gram2_right_eq : splitChild? row11391Orientation.signs box11391_3_gram2_run0 0 0 5 10 (63937605559042) true = box11391_3_gram2_right := by decide +kernel

private def box11391_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram2_left.bind (run row11391Orientation.signs 15 0x86a998a66120b4a995a6b4a686a5a465875395ba65ba53b7b5a695a6a785))).map Grid.toRows)
private def box11391_3_gram3_run0 : Option (Grid 12) := box11391_3_gram3_run0Rows.map Grid.ofRows
private theorem box11391_3_gram3_run0_eq : (box11391_3_gram2_left.bind (run row11391Orientation.signs 15 0x86a998a66120b4a995a6b4a686a5a465875395ba65ba53b7b5a695a6a785)) = box11391_3_gram3_run0 := by decide +kernel

private theorem box11391_3_gram3_run : box11391_3_gram2_left.bind (run row11391Orientation.signs 15 0x86a998a66120b4a995a6b4a686a5a465875395ba65ba53b7b5a695a6a785) = box11391_3_gram3_run0 :=
  box11391_3_gram3_run0_eq

private def box11391_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram3_run0 0 0 5 11 (-139720444813974) false).map Grid.toRows)
private def box11391_3_gram3_left : Option (Grid 12) := box11391_3_gram3_leftRows.map Grid.ofRows
private theorem box11391_3_gram3_left_eq : splitChild? row11391Orientation.signs box11391_3_gram3_run0 0 0 5 11 (-139720444813974) false = box11391_3_gram3_left := by decide +kernel

private def box11391_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram3_run0 0 0 5 11 (-139720444813974) true).map Grid.toRows)
private def box11391_3_gram3_right : Option (Grid 12) := box11391_3_gram3_rightRows.map Grid.ofRows
private theorem box11391_3_gram3_right_eq : splitChild? row11391Orientation.signs box11391_3_gram3_run0 0 0 5 11 (-139720444813974) true = box11391_3_gram3_right := by decide +kernel

private def box11391_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram3_left.bind (run row11391Orientation.signs 32 0x654165ba64a961a9a4b8a5b751b7b5a7b1a7a7b5b1a5a785b875a17591756175a7b476b4a794b194a194719451949154875397b2917295ba65ba76b9a4b953b7a5b697b574b5b275b465))).map Grid.toRows)
private def box11391_3_gram4_run0 : Option (Grid 12) := box11391_3_gram4_run0Rows.map Grid.ofRows
private theorem box11391_3_gram4_run0_eq : (box11391_3_gram3_left.bind (run row11391Orientation.signs 32 0x654165ba64a961a9a4b8a5b751b7b5a7b1a7a7b5b1a5a785b875a17591756175a7b476b4a794b194a194719451949154875397b2917295ba65ba76b9a4b953b7a5b697b574b5b275b465)) = box11391_3_gram4_run0 := by decide +kernel

private def box11391_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram4_run0.bind (run row11391Orientation.signs 5 0x654165ba64a961a9a4b8))).map Grid.toRows)
private def box11391_3_gram4_run32 : Option (Grid 12) := box11391_3_gram4_run32Rows.map Grid.ofRows
private theorem box11391_3_gram4_run32_eq : (box11391_3_gram4_run0.bind (run row11391Orientation.signs 5 0x654165ba64a961a9a4b8)) = box11391_3_gram4_run32 := by decide +kernel

private theorem box11391_3_gram4_run : box11391_3_gram3_left.bind (run row11391Orientation.signs 37 0x654165ba64a961a9a4b8a5b751b7b5a7b1a7a7b5b1a5a785b875a17591756175a7b476b4a794b194a194719451949154875397b2917295ba65ba76b9a4b953b7a5b697b574b5b275b465) = box11391_3_gram4_run32 :=
  run_from_eq row11391Orientation.signs 32 5 0x654165ba64a961a9a4b8a5b751b7b5a7b1a7a7b5b1a5a785b875a17591756175a7b476b4a794b194a194719451949154875397b2917295ba65ba76b9a4b953b7a5b697b574b5b275b465 box11391_3_gram4_run0_eq (box11391_3_gram4_run32_eq)

def box11391_3_gram4 : Tree 12 := .close 37 0x654165ba64a961a9a4b8a5b751b7b5a7b1a7a7b5b1a5a785b875a17591756175a7b476b4a794b194a194719451949154875397b2917295ba65ba76b9a4b953b7a5b697b574b5b275b465
private theorem box11391_3_gram4_checked : box11391_3_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_3_gram4_run (by decide +kernel)

private def box11391_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram3_right.bind (run row11391Orientation.signs 22 0x86ba86b986a998a6b87587b486b4b86486a9b4a9a4b898a686b4b86486a998a686b486a998a674b5b8a5b875))).map Grid.toRows)
private def box11391_3_gram5_run0 : Option (Grid 12) := box11391_3_gram5_run0Rows.map Grid.ofRows
private theorem box11391_3_gram5_run0_eq : (box11391_3_gram3_right.bind (run row11391Orientation.signs 22 0x86ba86b986a998a6b87587b486b4b86486a9b4a9a4b898a686b4b86486a998a686b486a998a674b5b8a5b875)) = box11391_3_gram5_run0 := by decide +kernel

private theorem box11391_3_gram5_run : box11391_3_gram3_right.bind (run row11391Orientation.signs 22 0x86ba86b986a998a6b87587b486b4b86486a9b4a9a4b898a686b4b86486a998a686b486a998a674b5b8a5b875) = box11391_3_gram5_run0 :=
  box11391_3_gram5_run0_eq

def box11391_3_gram5 : Tree 12 := .close 22 0x86ba86b986a998a6b87587b486b4b86486a9b4a9a4b898a686b4b86486a998a686b486a998a674b5b8a5b875
private theorem box11391_3_gram5_checked : box11391_3_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram5_run (by decide +kernel)

def box11391_3_gram3 : Tree 12 := .split 15 0x86a998a66120b4a995a6b4a686a5a465875395ba65ba53b7b5a695a6a785 5 11 (-139720444813974) box11391_3_gram4 box11391_3_gram5
private theorem box11391_3_gram3_checked : box11391_3_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_3_gram3_run box11391_3_gram3_left_eq box11391_3_gram3_right_eq box11391_3_gram4_checked box11391_3_gram5_checked

private def box11391_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram2_right.bind (run row11391Orientation.signs 1 0x65ba))).map Grid.toRows)
private def box11391_3_gram6_run0 : Option (Grid 12) := box11391_3_gram6_run0Rows.map Grid.ofRows
private theorem box11391_3_gram6_run0_eq : (box11391_3_gram2_right.bind (run row11391Orientation.signs 1 0x65ba)) = box11391_3_gram6_run0 := by decide +kernel

private theorem box11391_3_gram6_run : box11391_3_gram2_right.bind (run row11391Orientation.signs 1 0x65ba) = box11391_3_gram6_run0 :=
  box11391_3_gram6_run0_eq

private def box11391_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram6_run0 0 0 5 11 (-153255169287014) false).map Grid.toRows)
private def box11391_3_gram6_left : Option (Grid 12) := box11391_3_gram6_leftRows.map Grid.ofRows
private theorem box11391_3_gram6_left_eq : splitChild? row11391Orientation.signs box11391_3_gram6_run0 0 0 5 11 (-153255169287014) false = box11391_3_gram6_left := by decide +kernel

private def box11391_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram6_run0 0 0 5 11 (-153255169287014) true).map Grid.toRows)
private def box11391_3_gram6_right : Option (Grid 12) := box11391_3_gram6_rightRows.map Grid.ofRows
private theorem box11391_3_gram6_right_eq : splitChild? row11391Orientation.signs box11391_3_gram6_run0 0 0 5 11 (-153255169287014) true = box11391_3_gram6_right := by decide +kernel

private def box11391_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram6_left.bind (run row11391Orientation.signs 17 0xb2a7a297a7b6a796a7b976b976a9a785a794875397b2a4b953b7a4b674b5b275b465))).map Grid.toRows)
private def box11391_3_gram7_run0 : Option (Grid 12) := box11391_3_gram7_run0Rows.map Grid.ofRows
private theorem box11391_3_gram7_run0_eq : (box11391_3_gram6_left.bind (run row11391Orientation.signs 17 0xb2a7a297a7b6a796a7b976b976a9a785a794875397b2a4b953b7a4b674b5b275b465)) = box11391_3_gram7_run0 := by decide +kernel

private theorem box11391_3_gram7_run : box11391_3_gram6_left.bind (run row11391Orientation.signs 17 0xb2a7a297a7b6a796a7b976b976a9a785a794875397b2a4b953b7a4b674b5b275b465) = box11391_3_gram7_run0 :=
  box11391_3_gram7_run0_eq

def box11391_3_gram7 : Tree 12 := .close 17 0xb2a7a297a7b6a796a7b976b976a9a785a794875397b2a4b953b7a4b674b5b275b465
private theorem box11391_3_gram7_checked : box11391_3_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box11391_3_gram7_run (by decide +kernel)

private def box11391_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram6_right.bind (run row11391Orientation.signs 6 0xa7b997b5b875875395ba53b7))).map Grid.toRows)
private def box11391_3_gram8_run0 : Option (Grid 12) := box11391_3_gram8_run0Rows.map Grid.ofRows
private theorem box11391_3_gram8_run0_eq : (box11391_3_gram6_right.bind (run row11391Orientation.signs 6 0xa7b997b5b875875395ba53b7)) = box11391_3_gram8_run0 := by decide +kernel

private theorem box11391_3_gram8_run : box11391_3_gram6_right.bind (run row11391Orientation.signs 6 0xa7b997b5b875875395ba53b7) = box11391_3_gram8_run0 :=
  box11391_3_gram8_run0_eq

private def box11391_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram8_run0 0 0 5 10 (87492275760242) false).map Grid.toRows)
private def box11391_3_gram8_left : Option (Grid 12) := box11391_3_gram8_leftRows.map Grid.ofRows
private theorem box11391_3_gram8_left_eq : splitChild? row11391Orientation.signs box11391_3_gram8_run0 0 0 5 10 (87492275760242) false = box11391_3_gram8_left := by decide +kernel

private def box11391_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram8_run0 0 0 5 10 (87492275760242) true).map Grid.toRows)
private def box11391_3_gram8_right : Option (Grid 12) := box11391_3_gram8_rightRows.map Grid.ofRows
private theorem box11391_3_gram8_right_eq : splitChild? row11391Orientation.signs box11391_3_gram8_run0 0 0 5 10 (87492275760242) true = box11391_3_gram8_right := by decide +kernel

private def box11391_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram8_left.bind (run row11391Orientation.signs 6 0x96b797b697ba76baa7b5a785))).map Grid.toRows)
private def box11391_3_gram9_run0 : Option (Grid 12) := box11391_3_gram9_run0Rows.map Grid.ofRows
private theorem box11391_3_gram9_run0_eq : (box11391_3_gram8_left.bind (run row11391Orientation.signs 6 0x96b797b697ba76baa7b5a785)) = box11391_3_gram9_run0 := by decide +kernel

private theorem box11391_3_gram9_run : box11391_3_gram8_left.bind (run row11391Orientation.signs 6 0x96b797b697ba76baa7b5a785) = box11391_3_gram9_run0 :=
  box11391_3_gram9_run0_eq

def box11391_3_gram9 : Tree 12 := .close 6 0x96b797b697ba76baa7b5a785
private theorem box11391_3_gram9_checked : box11391_3_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_3_gram9_run (by decide +kernel)

private def box11391_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram8_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5))).map Grid.toRows)
private def box11391_3_gram10_run0 : Option (Grid 12) := box11391_3_gram10_run0Rows.map Grid.ofRows
private theorem box11391_3_gram10_run0_eq : (box11391_3_gram8_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5)) = box11391_3_gram10_run0 := by decide +kernel

private theorem box11391_3_gram10_run : box11391_3_gram8_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5) = box11391_3_gram10_run0 :=
  box11391_3_gram10_run0_eq

def box11391_3_gram10 : Tree 12 := .close 5 0x84a998b6b8a6b8a586a5
private theorem box11391_3_gram10_checked : box11391_3_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram10_run (by decide +kernel)

def box11391_3_gram8 : Tree 12 := .split 6 0xa7b997b5b875875395ba53b7 5 10 (87492275760242) box11391_3_gram9 box11391_3_gram10
private theorem box11391_3_gram8_checked : box11391_3_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box11391_3_gram8_run box11391_3_gram8_left_eq box11391_3_gram8_right_eq box11391_3_gram9_checked box11391_3_gram10_checked

def box11391_3_gram6 : Tree 12 := .split 1 0x65ba 5 11 (-153255169287014) box11391_3_gram7 box11391_3_gram8
private theorem box11391_3_gram6_checked : box11391_3_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_3_gram6_run box11391_3_gram6_left_eq box11391_3_gram6_right_eq box11391_3_gram7_checked box11391_3_gram8_checked

def box11391_3_gram2 : Tree 12 := .split 1 0x65ba 5 10 (63937605559042) box11391_3_gram3 box11391_3_gram6
private theorem box11391_3_gram2_checked : box11391_3_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_3_gram2_run box11391_3_gram2_left_eq box11391_3_gram2_right_eq box11391_3_gram3_checked box11391_3_gram6_checked

private theorem box11391_3_gram11_run : box11391_3_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_3_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_3_gram1_right

private def box11391_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram1_right 0 0 5 10 (63937605559042) false).map Grid.toRows)
private def box11391_3_gram11_left : Option (Grid 12) := box11391_3_gram11_leftRows.map Grid.ofRows
private theorem box11391_3_gram11_left_eq : splitChild? row11391Orientation.signs box11391_3_gram1_right 0 0 5 10 (63937605559042) false = box11391_3_gram11_left := by decide +kernel

private def box11391_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram1_right 0 0 5 10 (63937605559042) true).map Grid.toRows)
private def box11391_3_gram11_right : Option (Grid 12) := box11391_3_gram11_rightRows.map Grid.ofRows
private theorem box11391_3_gram11_right_eq : splitChild? row11391Orientation.signs box11391_3_gram1_right 0 0 5 10 (63937605559042) true = box11391_3_gram11_right := by decide +kernel

private def box11391_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram11_left.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_3_gram12_run0 : Option (Grid 12) := box11391_3_gram12_run0Rows.map Grid.ofRows
private theorem box11391_3_gram12_run0_eq : (box11391_3_gram11_left.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_3_gram12_run0 := by decide +kernel

private theorem box11391_3_gram12_run : box11391_3_gram11_left.bind (run row11391Orientation.signs 1 0x95ba) = box11391_3_gram12_run0 :=
  box11391_3_gram12_run0_eq

private def box11391_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram12_run0 0 0 5 11 (-62909766567992) false).map Grid.toRows)
private def box11391_3_gram12_left : Option (Grid 12) := box11391_3_gram12_leftRows.map Grid.ofRows
private theorem box11391_3_gram12_left_eq : splitChild? row11391Orientation.signs box11391_3_gram12_run0 0 0 5 11 (-62909766567992) false = box11391_3_gram12_left := by decide +kernel

private def box11391_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram12_run0 0 0 5 11 (-62909766567992) true).map Grid.toRows)
private def box11391_3_gram12_right : Option (Grid 12) := box11391_3_gram12_rightRows.map Grid.ofRows
private theorem box11391_3_gram12_right_eq : splitChild? row11391Orientation.signs box11391_3_gram12_run0 0 0 5 11 (-62909766567992) true = box11391_3_gram12_right := by decide +kernel

private def box11391_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram12_left.bind (run row11391Orientation.signs 6 0x86a998a686a998a686a565ba))).map Grid.toRows)
private def box11391_3_gram13_run0 : Option (Grid 12) := box11391_3_gram13_run0Rows.map Grid.ofRows
private theorem box11391_3_gram13_run0_eq : (box11391_3_gram12_left.bind (run row11391Orientation.signs 6 0x86a998a686a998a686a565ba)) = box11391_3_gram13_run0 := by decide +kernel

private theorem box11391_3_gram13_run : box11391_3_gram12_left.bind (run row11391Orientation.signs 6 0x86a998a686a998a686a565ba) = box11391_3_gram13_run0 :=
  box11391_3_gram13_run0_eq

private def box11391_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram13_run0 0 0 5 10 (40382935357842) false).map Grid.toRows)
private def box11391_3_gram13_left : Option (Grid 12) := box11391_3_gram13_leftRows.map Grid.ofRows
private theorem box11391_3_gram13_left_eq : splitChild? row11391Orientation.signs box11391_3_gram13_run0 0 0 5 10 (40382935357842) false = box11391_3_gram13_left := by decide +kernel

private def box11391_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram13_run0 0 0 5 10 (40382935357842) true).map Grid.toRows)
private def box11391_3_gram13_right : Option (Grid 12) := box11391_3_gram13_rightRows.map Grid.ofRows
private theorem box11391_3_gram13_right_eq : splitChild? row11391Orientation.signs box11391_3_gram13_run0 0 0 5 10 (40382935357842) true = box11391_3_gram13_right := by decide +kernel

private def box11391_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram13_left.bind (run row11391Orientation.signs 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5))).map Grid.toRows)
private def box11391_3_gram14_run0 : Option (Grid 12) := box11391_3_gram14_run0Rows.map Grid.ofRows
private theorem box11391_3_gram14_run0_eq : (box11391_3_gram13_left.bind (run row11391Orientation.signs 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5)) = box11391_3_gram14_run0 := by decide +kernel

private theorem box11391_3_gram14_run : box11391_3_gram13_left.bind (run row11391Orientation.signs 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5) = box11391_3_gram14_run0 :=
  box11391_3_gram14_run0_eq

def box11391_3_gram14 : Tree 12 := .close 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5
private theorem box11391_3_gram14_checked : box11391_3_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box11391_3_gram14_run (by decide +kernel)

private def box11391_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram13_right.bind (run row11391Orientation.signs 21 0xba85b87587b4b5a874b5b8a5b875b8648792b8a986a9b4a998a697b5a4b586a582a5b495a26595ba65ba))).map Grid.toRows)
private def box11391_3_gram15_run0 : Option (Grid 12) := box11391_3_gram15_run0Rows.map Grid.ofRows
private theorem box11391_3_gram15_run0_eq : (box11391_3_gram13_right.bind (run row11391Orientation.signs 21 0xba85b87587b4b5a874b5b8a5b875b8648792b8a986a9b4a998a697b5a4b586a582a5b495a26595ba65ba)) = box11391_3_gram15_run0 := by decide +kernel

private theorem box11391_3_gram15_run : box11391_3_gram13_right.bind (run row11391Orientation.signs 21 0xba85b87587b4b5a874b5b8a5b875b8648792b8a986a9b4a998a697b5a4b586a582a5b495a26595ba65ba) = box11391_3_gram15_run0 :=
  box11391_3_gram15_run0_eq

def box11391_3_gram15 : Tree 12 := .close 21 0xba85b87587b4b5a874b5b8a5b875b8648792b8a986a9b4a998a697b5a4b586a582a5b495a26595ba65ba
private theorem box11391_3_gram15_checked : box11391_3_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram15_run (by decide +kernel)

def box11391_3_gram13 : Tree 12 := .split 6 0x86a998a686a998a686a565ba 5 10 (40382935357842) box11391_3_gram14 box11391_3_gram15
private theorem box11391_3_gram13_checked : box11391_3_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box11391_3_gram13_run box11391_3_gram13_left_eq box11391_3_gram13_right_eq box11391_3_gram14_checked box11391_3_gram15_checked

private def box11391_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram12_right.bind (run row11391Orientation.signs 30 0xa785a5b28792a7b997b6a2b692b698a6b276b2a582a5a79276b986a9a7b697b6a2b6b2a576b997b6a2b698a697b586a5b2a5a26595ba65ba76b997b5))).map Grid.toRows)
private def box11391_3_gram16_run0 : Option (Grid 12) := box11391_3_gram16_run0Rows.map Grid.ofRows
private theorem box11391_3_gram16_run0_eq : (box11391_3_gram12_right.bind (run row11391Orientation.signs 30 0xa785a5b28792a7b997b6a2b692b698a6b276b2a582a5a79276b986a9a7b697b6a2b6b2a576b997b6a2b698a697b586a5b2a5a26595ba65ba76b997b5)) = box11391_3_gram16_run0 := by decide +kernel

private theorem box11391_3_gram16_run : box11391_3_gram12_right.bind (run row11391Orientation.signs 30 0xa785a5b28792a7b997b6a2b692b698a6b276b2a582a5a79276b986a9a7b697b6a2b6b2a576b997b6a2b698a697b586a5b2a5a26595ba65ba76b997b5) = box11391_3_gram16_run0 :=
  box11391_3_gram16_run0_eq

def box11391_3_gram16 : Tree 12 := .close 30 0xa785a5b28792a7b997b6a2b692b698a6b276b2a582a5a79276b986a9a7b697b6a2b6b2a576b997b6a2b698a697b586a5b2a5a26595ba65ba76b997b5
private theorem box11391_3_gram16_checked : box11391_3_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram16_run (by decide +kernel)

def box11391_3_gram12 : Tree 12 := .split 1 0x95ba 5 11 (-62909766567992) box11391_3_gram13 box11391_3_gram16
private theorem box11391_3_gram12_checked : box11391_3_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box11391_3_gram12_run box11391_3_gram12_left_eq box11391_3_gram12_right_eq box11391_3_gram13_checked box11391_3_gram16_checked

private def box11391_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram11_right.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_3_gram17_run0 : Option (Grid 12) := box11391_3_gram17_run0Rows.map Grid.ofRows
private theorem box11391_3_gram17_run0_eq : (box11391_3_gram11_right.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_3_gram17_run0 := by decide +kernel

private theorem box11391_3_gram17_run : box11391_3_gram11_right.bind (run row11391Orientation.signs 1 0x95ba) = box11391_3_gram17_run0 :=
  box11391_3_gram17_run0_eq

private def box11391_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram17_run0 0 0 5 11 (-62909766567992) false).map Grid.toRows)
private def box11391_3_gram17_left : Option (Grid 12) := box11391_3_gram17_leftRows.map Grid.ofRows
private theorem box11391_3_gram17_left_eq : splitChild? row11391Orientation.signs box11391_3_gram17_run0 0 0 5 11 (-62909766567992) false = box11391_3_gram17_left := by decide +kernel

private def box11391_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram17_run0 0 0 5 11 (-62909766567992) true).map Grid.toRows)
private def box11391_3_gram17_right : Option (Grid 12) := box11391_3_gram17_rightRows.map Grid.ofRows
private theorem box11391_3_gram17_right_eq : splitChild? row11391Orientation.signs box11391_3_gram17_run0 0 0 5 11 (-62909766567992) true = box11391_3_gram17_right := by decide +kernel

private theorem box11391_3_gram18_run : box11391_3_gram17_left.bind (run row11391Orientation.signs 0 0x0) = box11391_3_gram17_left :=
  run_from_zero row11391Orientation.signs 0 box11391_3_gram17_left

private def box11391_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram17_left 0 0 5 10 (87492275760242) false).map Grid.toRows)
private def box11391_3_gram18_left : Option (Grid 12) := box11391_3_gram18_leftRows.map Grid.ofRows
private theorem box11391_3_gram18_left_eq : splitChild? row11391Orientation.signs box11391_3_gram17_left 0 0 5 10 (87492275760242) false = box11391_3_gram18_left := by decide +kernel

private def box11391_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram17_left 0 0 5 10 (87492275760242) true).map Grid.toRows)
private def box11391_3_gram18_right : Option (Grid 12) := box11391_3_gram18_rightRows.map Grid.ofRows
private theorem box11391_3_gram18_right_eq : splitChild? row11391Orientation.signs box11391_3_gram17_left 0 0 5 10 (87492275760242) true = box11391_3_gram18_right := by decide +kernel

private def box11391_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram18_left.bind (run row11391Orientation.signs 11 0xb5a8b896b8758792b8a998a697b586a582a5a26565ba))).map Grid.toRows)
private def box11391_3_gram19_run0 : Option (Grid 12) := box11391_3_gram19_run0Rows.map Grid.ofRows
private theorem box11391_3_gram19_run0_eq : (box11391_3_gram18_left.bind (run row11391Orientation.signs 11 0xb5a8b896b8758792b8a998a697b586a582a5a26565ba)) = box11391_3_gram19_run0 := by decide +kernel

private theorem box11391_3_gram19_run : box11391_3_gram18_left.bind (run row11391Orientation.signs 11 0xb5a8b896b8758792b8a998a697b586a582a5a26565ba) = box11391_3_gram19_run0 :=
  box11391_3_gram19_run0_eq

def box11391_3_gram19 : Tree 12 := .close 11 0xb5a8b896b8758792b8a998a697b586a582a5a26565ba
private theorem box11391_3_gram19_checked : box11391_3_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box11391_3_gram19_run (by decide +kernel)

private def box11391_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram18_right.bind (run row11391Orientation.signs 9 0x8792b8a698a697b586a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_3_gram20_run0 : Option (Grid 12) := box11391_3_gram20_run0Rows.map Grid.ofRows
private theorem box11391_3_gram20_run0_eq : (box11391_3_gram18_right.bind (run row11391Orientation.signs 9 0x8792b8a698a697b586a582a5a26595ba65ba)) = box11391_3_gram20_run0 := by decide +kernel

private theorem box11391_3_gram20_run : box11391_3_gram18_right.bind (run row11391Orientation.signs 9 0x8792b8a698a697b586a582a5a26595ba65ba) = box11391_3_gram20_run0 :=
  box11391_3_gram20_run0_eq

private def box11391_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram20_run0 0 0 5 11 (-85950517273667) false).map Grid.toRows)
private def box11391_3_gram20_left : Option (Grid 12) := box11391_3_gram20_leftRows.map Grid.ofRows
private theorem box11391_3_gram20_left_eq : splitChild? row11391Orientation.signs box11391_3_gram20_run0 0 0 5 11 (-85950517273667) false = box11391_3_gram20_left := by decide +kernel

private def box11391_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram20_run0 0 0 5 11 (-85950517273667) true).map Grid.toRows)
private def box11391_3_gram20_right : Option (Grid 12) := box11391_3_gram20_rightRows.map Grid.ofRows
private theorem box11391_3_gram20_right_eq : splitChild? row11391Orientation.signs box11391_3_gram20_run0 0 0 5 11 (-85950517273667) true = box11391_3_gram20_right := by decide +kernel

private def box11391_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram20_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875))).map Grid.toRows)
private def box11391_3_gram21_run0 : Option (Grid 12) := box11391_3_gram21_run0Rows.map Grid.ofRows
private theorem box11391_3_gram21_run0_eq : (box11391_3_gram20_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875)) = box11391_3_gram21_run0 := by decide +kernel

private theorem box11391_3_gram21_run : box11391_3_gram20_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875) = box11391_3_gram21_run0 :=
  box11391_3_gram21_run0_eq

def box11391_3_gram21 : Tree 12 := .close 4 0xb98686b5b8a5b875
private theorem box11391_3_gram21_checked : box11391_3_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box11391_3_gram21_run (by decide +kernel)

private def box11391_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram20_right.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875))).map Grid.toRows)
private def box11391_3_gram22_run0 : Option (Grid 12) := box11391_3_gram22_run0Rows.map Grid.ofRows
private theorem box11391_3_gram22_run0_eq : (box11391_3_gram20_right.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875)) = box11391_3_gram22_run0 := by decide +kernel

private theorem box11391_3_gram22_run : box11391_3_gram20_right.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875) = box11391_3_gram22_run0 :=
  box11391_3_gram22_run0_eq

def box11391_3_gram22 : Tree 12 := .close 4 0xb89686b5b8a5b875
private theorem box11391_3_gram22_checked : box11391_3_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram22_run (by decide +kernel)

def box11391_3_gram20 : Tree 12 := .split 9 0x8792b8a698a697b586a582a5a26595ba65ba 5 11 (-85950517273667) box11391_3_gram21 box11391_3_gram22
private theorem box11391_3_gram20_checked : box11391_3_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box11391_3_gram20_run box11391_3_gram20_left_eq box11391_3_gram20_right_eq box11391_3_gram21_checked box11391_3_gram22_checked

def box11391_3_gram18 : Tree 12 := .split 0 0x0 5 10 (87492275760242) box11391_3_gram19 box11391_3_gram20
private theorem box11391_3_gram18_checked : box11391_3_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box11391_3_gram18_run box11391_3_gram18_left_eq box11391_3_gram18_right_eq box11391_3_gram19_checked box11391_3_gram20_checked

private def box11391_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram17_right.bind (run row11391Orientation.signs 32 0x108381438092817290626052873290414031432140212130321098ba65ba82ba72baa5b850b8b5a84298b2a721a7a2b692b6b276b8a5b2a582a572a5a785b875b084b8a298a287a2b5a2a792a172917276b9b8a997b6a2b692b6b276a7b5b2a582a598a2985276b997b6a2b692b6b276b2a582a5b07276b997b6a2b6b276b2a576b997b6a2b6b27697b5b2a5a26595ba65ba76b997b5b875))).map Grid.toRows)
private def box11391_3_gram23_run0 : Option (Grid 12) := box11391_3_gram23_run0Rows.map Grid.ofRows
private theorem box11391_3_gram23_run0_eq : (box11391_3_gram17_right.bind (run row11391Orientation.signs 32 0x108381438092817290626052873290414031432140212130321098ba65ba82ba72baa5b850b8b5a84298b2a721a7a2b692b6b276b8a5b2a582a572a5a785b875b084b8a298a287a2b5a2a792a172917276b9b8a997b6a2b692b6b276a7b5b2a582a598a2985276b997b6a2b692b6b276b2a582a5b07276b997b6a2b6b276b2a576b997b6a2b6b27697b5b2a5a26595ba65ba76b997b5b875)) = box11391_3_gram23_run0 := by decide +kernel

private def box11391_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram23_run0.bind (run row11391Orientation.signs 32 0x108381438092817290626052873290414031432140212130321098ba65ba82ba72baa5b850b8b5a84298b2a721a7a2b692b6b276b8a5b2a582a572a5a785b875b084b8a298a287a2b5a2a792a172917276b9b8a997b6a2b6))).map Grid.toRows)
private def box11391_3_gram23_run32 : Option (Grid 12) := box11391_3_gram23_run32Rows.map Grid.ofRows
private theorem box11391_3_gram23_run32_eq : (box11391_3_gram23_run0.bind (run row11391Orientation.signs 32 0x108381438092817290626052873290414031432140212130321098ba65ba82ba72baa5b850b8b5a84298b2a721a7a2b692b6b276b8a5b2a582a572a5a785b875b084b8a298a287a2b5a2a792a172917276b9b8a997b6a2b6)) = box11391_3_gram23_run32 := by decide +kernel

private def box11391_3_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram23_run32.bind (run row11391Orientation.signs 12 0x108381438092817290626052873290414031432140212130))).map Grid.toRows)
private def box11391_3_gram23_run64 : Option (Grid 12) := box11391_3_gram23_run64Rows.map Grid.ofRows
private theorem box11391_3_gram23_run64_eq : (box11391_3_gram23_run32.bind (run row11391Orientation.signs 12 0x108381438092817290626052873290414031432140212130)) = box11391_3_gram23_run64 := by decide +kernel

private theorem box11391_3_gram23_run : box11391_3_gram17_right.bind (run row11391Orientation.signs 76 0x108381438092817290626052873290414031432140212130321098ba65ba82ba72baa5b850b8b5a84298b2a721a7a2b692b6b276b8a5b2a582a572a5a785b875b084b8a298a287a2b5a2a792a172917276b9b8a997b6a2b692b6b276a7b5b2a582a598a2985276b997b6a2b692b6b276b2a582a5b07276b997b6a2b6b276b2a576b997b6a2b6b27697b5b2a5a26595ba65ba76b997b5b875) = box11391_3_gram23_run64 :=
  run_from_eq row11391Orientation.signs 32 44 0x108381438092817290626052873290414031432140212130321098ba65ba82ba72baa5b850b8b5a84298b2a721a7a2b692b6b276b8a5b2a582a572a5a785b875b084b8a298a287a2b5a2a792a172917276b9b8a997b6a2b692b6b276a7b5b2a582a598a2985276b997b6a2b692b6b276b2a582a5b07276b997b6a2b6b276b2a576b997b6a2b6b27697b5b2a5a26595ba65ba76b997b5b875 box11391_3_gram23_run0_eq (run_from_eq row11391Orientation.signs 32 12 0x108381438092817290626052873290414031432140212130321098ba65ba82ba72baa5b850b8b5a84298b2a721a7a2b692b6b276b8a5b2a582a572a5a785b875b084b8a298a287a2b5a2a792a172917276b9b8a997b6a2b6 box11391_3_gram23_run32_eq (box11391_3_gram23_run64_eq))

def box11391_3_gram23 : Tree 12 := .close 76 0x108381438092817290626052873290414031432140212130321098ba65ba82ba72baa5b850b8b5a84298b2a721a7a2b692b6b276b8a5b2a582a572a5a785b875b084b8a298a287a2b5a2a792a172917276b9b8a997b6a2b692b6b276a7b5b2a582a598a2985276b997b6a2b692b6b276b2a582a5b07276b997b6a2b6b276b2a576b997b6a2b6b27697b5b2a5a26595ba65ba76b997b5b875
private theorem box11391_3_gram23_checked : box11391_3_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram23_run (by decide +kernel)

def box11391_3_gram17 : Tree 12 := .split 1 0x95ba 5 11 (-62909766567992) box11391_3_gram18 box11391_3_gram23
private theorem box11391_3_gram17_checked : box11391_3_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box11391_3_gram17_run box11391_3_gram17_left_eq box11391_3_gram17_right_eq box11391_3_gram18_checked box11391_3_gram23_checked

def box11391_3_gram11 : Tree 12 := .split 0 0x0 5 10 (63937605559042) box11391_3_gram12 box11391_3_gram17
private theorem box11391_3_gram11_checked : box11391_3_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_3_gram11_run box11391_3_gram11_left_eq box11391_3_gram11_right_eq box11391_3_gram12_checked box11391_3_gram17_checked

def box11391_3_gram1 : Tree 12 := .split 0 0x0 5 11 (-108991267979341) box11391_3_gram2 box11391_3_gram11
private theorem box11391_3_gram1_checked : box11391_3_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_3_gram1_run box11391_3_gram1_left_eq box11391_3_gram1_right_eq box11391_3_gram2_checked box11391_3_gram11_checked

private def box11391_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8))).map Grid.toRows)
private def box11391_3_gram24_run0 : Option (Grid 12) := box11391_3_gram24_run0Rows.map Grid.ofRows
private theorem box11391_3_gram24_run0_eq : (box11391_3_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8)) = box11391_3_gram24_run0 := by decide +kernel

private theorem box11391_3_gram24_run : box11391_3_gram0_right.bind (run row11391Orientation.signs 3 0x8271875353a8) = box11391_3_gram24_run0 :=
  box11391_3_gram24_run0_eq

private def box11391_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram24_run0 0 0 5 11 (-111046945961444) false).map Grid.toRows)
private def box11391_3_gram24_left : Option (Grid 12) := box11391_3_gram24_leftRows.map Grid.ofRows
private theorem box11391_3_gram24_left_eq : splitChild? row11391Orientation.signs box11391_3_gram24_run0 0 0 5 11 (-111046945961444) false = box11391_3_gram24_left := by decide +kernel

private def box11391_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram24_run0 0 0 5 11 (-111046945961444) true).map Grid.toRows)
private def box11391_3_gram24_right : Option (Grid 12) := box11391_3_gram24_rightRows.map Grid.ofRows
private theorem box11391_3_gram24_right_eq : splitChild? row11391Orientation.signs box11391_3_gram24_run0 0 0 5 11 (-111046945961444) true = box11391_3_gram24_right := by decide +kernel

private theorem box11391_3_gram25_run : box11391_3_gram24_left.bind (run row11391Orientation.signs 0 0x0) = box11391_3_gram24_left :=
  run_from_zero row11391Orientation.signs 0 box11391_3_gram24_left

private def box11391_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram24_left 0 0 5 10 (158156286363844) false).map Grid.toRows)
private def box11391_3_gram25_left : Option (Grid 12) := box11391_3_gram25_leftRows.map Grid.ofRows
private theorem box11391_3_gram25_left_eq : splitChild? row11391Orientation.signs box11391_3_gram24_left 0 0 5 10 (158156286363844) false = box11391_3_gram25_left := by decide +kernel

private def box11391_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram24_left 0 0 5 10 (158156286363844) true).map Grid.toRows)
private def box11391_3_gram25_right : Option (Grid 12) := box11391_3_gram25_rightRows.map Grid.ofRows
private theorem box11391_3_gram25_right_eq : splitChild? row11391Orientation.signs box11391_3_gram24_left 0 0 5 10 (158156286363844) true = box11391_3_gram25_right := by decide +kernel

private def box11391_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram25_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5))).map Grid.toRows)
private def box11391_3_gram26_run0 : Option (Grid 12) := box11391_3_gram26_run0Rows.map Grid.ofRows
private theorem box11391_3_gram26_run0_eq : (box11391_3_gram25_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5)) = box11391_3_gram26_run0 := by decide +kernel

private theorem box11391_3_gram26_run : box11391_3_gram25_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5) = box11391_3_gram26_run0 :=
  box11391_3_gram26_run0_eq

private def box11391_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram26_run0 0 0 5 11 (-158156286363845) false).map Grid.toRows)
private def box11391_3_gram26_left : Option (Grid 12) := box11391_3_gram26_leftRows.map Grid.ofRows
private theorem box11391_3_gram26_left_eq : splitChild? row11391Orientation.signs box11391_3_gram26_run0 0 0 5 11 (-158156286363845) false = box11391_3_gram26_left := by decide +kernel

private def box11391_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram26_run0 0 0 5 11 (-158156286363845) true).map Grid.toRows)
private def box11391_3_gram26_right : Option (Grid 12) := box11391_3_gram26_rightRows.map Grid.ofRows
private theorem box11391_3_gram26_right_eq : splitChild? row11391Orientation.signs box11391_3_gram26_run0 0 0 5 11 (-158156286363845) true = box11391_3_gram26_right := by decide +kernel

private def box11391_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram26_left.bind (run row11391Orientation.signs 16 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b85253b774b5b275b465))).map Grid.toRows)
private def box11391_3_gram27_run0 : Option (Grid 12) := box11391_3_gram27_run0Rows.map Grid.ofRows
private theorem box11391_3_gram27_run0_eq : (box11391_3_gram26_left.bind (run row11391Orientation.signs 16 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b85253b774b5b275b465)) = box11391_3_gram27_run0 := by decide +kernel

private theorem box11391_3_gram27_run : box11391_3_gram26_left.bind (run row11391Orientation.signs 16 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b85253b774b5b275b465) = box11391_3_gram27_run0 :=
  box11391_3_gram27_run0_eq

def box11391_3_gram27 : Tree 12 := .close 16 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b85253b774b5b275b465
private theorem box11391_3_gram27_checked : box11391_3_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box11391_3_gram27_run (by decide +kernel)

private def box11391_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram26_right.bind (run row11391Orientation.signs 2 0x74b5b875))).map Grid.toRows)
private def box11391_3_gram28_run0 : Option (Grid 12) := box11391_3_gram28_run0Rows.map Grid.ofRows
private theorem box11391_3_gram28_run0_eq : (box11391_3_gram26_right.bind (run row11391Orientation.signs 2 0x74b5b875)) = box11391_3_gram28_run0 := by decide +kernel

private theorem box11391_3_gram28_run : box11391_3_gram26_right.bind (run row11391Orientation.signs 2 0x74b5b875) = box11391_3_gram28_run0 :=
  box11391_3_gram28_run0_eq

private def box11391_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram28_run0 0 0 5 10 (134601616162643) false).map Grid.toRows)
private def box11391_3_gram28_left : Option (Grid 12) := box11391_3_gram28_leftRows.map Grid.ofRows
private theorem box11391_3_gram28_left_eq : splitChild? row11391Orientation.signs box11391_3_gram28_run0 0 0 5 10 (134601616162643) false = box11391_3_gram28_left := by decide +kernel

private def box11391_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram28_run0 0 0 5 10 (134601616162643) true).map Grid.toRows)
private def box11391_3_gram28_right : Option (Grid 12) := box11391_3_gram28_rightRows.map Grid.ofRows
private theorem box11391_3_gram28_right_eq : splitChild? row11391Orientation.signs box11391_3_gram28_run0 0 0 5 10 (134601616162643) true = box11391_3_gram28_right := by decide +kernel

private def box11391_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram28_left.bind (run row11391Orientation.signs 7 0x86b9b8a998b6b8a698a6b8a586a5))).map Grid.toRows)
private def box11391_3_gram29_run0 : Option (Grid 12) := box11391_3_gram29_run0Rows.map Grid.ofRows
private theorem box11391_3_gram29_run0_eq : (box11391_3_gram28_left.bind (run row11391Orientation.signs 7 0x86b9b8a998b6b8a698a6b8a586a5)) = box11391_3_gram29_run0 := by decide +kernel

private theorem box11391_3_gram29_run : box11391_3_gram28_left.bind (run row11391Orientation.signs 7 0x86b9b8a998b6b8a698a6b8a586a5) = box11391_3_gram29_run0 :=
  box11391_3_gram29_run0_eq

def box11391_3_gram29 : Tree 12 := .close 7 0x86b9b8a998b6b8a698a6b8a586a5
private theorem box11391_3_gram29_checked : box11391_3_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box11391_3_gram29_run (by decide +kernel)

private def box11391_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram28_right.bind (run row11391Orientation.signs 11 0xa4b7b4a7b486a7b586a574a5a785b875875353a8a485))).map Grid.toRows)
private def box11391_3_gram30_run0 : Option (Grid 12) := box11391_3_gram30_run0Rows.map Grid.ofRows
private theorem box11391_3_gram30_run0_eq : (box11391_3_gram28_right.bind (run row11391Orientation.signs 11 0xa4b7b4a7b486a7b586a574a5a785b875875353a8a485)) = box11391_3_gram30_run0 := by decide +kernel

private theorem box11391_3_gram30_run : box11391_3_gram28_right.bind (run row11391Orientation.signs 11 0xa4b7b4a7b486a7b586a574a5a785b875875353a8a485) = box11391_3_gram30_run0 :=
  box11391_3_gram30_run0_eq

def box11391_3_gram30 : Tree 12 := .close 11 0xa4b7b4a7b486a7b586a574a5a785b875875353a8a485
private theorem box11391_3_gram30_checked : box11391_3_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram30_run (by decide +kernel)

def box11391_3_gram28 : Tree 12 := .split 2 0x74b5b875 5 10 (134601616162643) box11391_3_gram29 box11391_3_gram30
private theorem box11391_3_gram28_checked : box11391_3_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box11391_3_gram28_run box11391_3_gram28_left_eq box11391_3_gram28_right_eq box11391_3_gram29_checked box11391_3_gram30_checked

def box11391_3_gram26 : Tree 12 := .split 5 0xa785875365ba53a882a5 5 11 (-158156286363845) box11391_3_gram27 box11391_3_gram28
private theorem box11391_3_gram26_checked : box11391_3_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box11391_3_gram26_run box11391_3_gram26_left_eq box11391_3_gram26_right_eq box11391_3_gram27_checked box11391_3_gram28_checked

private def box11391_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram25_right.bind (run row11391Orientation.signs 31 0x87438741431084ba74bab4a9a4b8b4a84086a7b4b8a486a440314310a4b9b4a8b896408674a5a785b87598a486a48753b85253a8b4a6b2a682a5a485a285))).map Grid.toRows)
private def box11391_3_gram31_run0 : Option (Grid 12) := box11391_3_gram31_run0Rows.map Grid.ofRows
private theorem box11391_3_gram31_run0_eq : (box11391_3_gram25_right.bind (run row11391Orientation.signs 31 0x87438741431084ba74bab4a9a4b8b4a84086a7b4b8a486a440314310a4b9b4a8b896408674a5a785b87598a486a48753b85253a8b4a6b2a682a5a485a285)) = box11391_3_gram31_run0 := by decide +kernel

private theorem box11391_3_gram31_run : box11391_3_gram25_right.bind (run row11391Orientation.signs 31 0x87438741431084ba74bab4a9a4b8b4a84086a7b4b8a486a440314310a4b9b4a8b896408674a5a785b87598a486a48753b85253a8b4a6b2a682a5a485a285) = box11391_3_gram31_run0 :=
  box11391_3_gram31_run0_eq

def box11391_3_gram31 : Tree 12 := .close 31 0x87438741431084ba74bab4a9a4b8b4a84086a7b4b8a486a440314310a4b9b4a8b896408674a5a785b87598a486a48753b85253a8b4a6b2a682a5a485a285
private theorem box11391_3_gram31_checked : box11391_3_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram31_run (by decide +kernel)

def box11391_3_gram25 : Tree 12 := .split 0 0x0 5 10 (158156286363844) box11391_3_gram26 box11391_3_gram31
private theorem box11391_3_gram25_checked : box11391_3_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box11391_3_gram25_run box11391_3_gram25_left_eq box11391_3_gram25_right_eq box11391_3_gram26_checked box11391_3_gram31_checked

private def box11391_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram24_right.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_3_gram32_run0 : Option (Grid 12) := box11391_3_gram32_run0Rows.map Grid.ofRows
private theorem box11391_3_gram32_run0_eq : (box11391_3_gram24_right.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_3_gram32_run0 := by decide +kernel

private theorem box11391_3_gram32_run : box11391_3_gram24_right.bind (run row11391Orientation.signs 1 0x95ba) = box11391_3_gram32_run0 :=
  box11391_3_gram32_run0_eq

private def box11391_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram32_run0 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box11391_3_gram32_left : Option (Grid 12) := box11391_3_gram32_leftRows.map Grid.ofRows
private theorem box11391_3_gram32_left_eq : splitChild? row11391Orientation.signs box11391_3_gram32_run0 0 0 5 11 (-63937605559043) false = box11391_3_gram32_left := by decide +kernel

private def box11391_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram32_run0 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box11391_3_gram32_right : Option (Grid 12) := box11391_3_gram32_rightRows.map Grid.ofRows
private theorem box11391_3_gram32_right_eq : splitChild? row11391Orientation.signs box11391_3_gram32_run0 0 0 5 11 (-63937605559043) true = box11391_3_gram32_right := by decide +kernel

private theorem box11391_3_gram33_run : box11391_3_gram32_left.bind (run row11391Orientation.signs 0 0x0) = box11391_3_gram32_left :=
  run_from_zero row11391Orientation.signs 0 box11391_3_gram32_left

private def box11391_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram32_left 0 0 5 10 (154283008278064) false).map Grid.toRows)
private def box11391_3_gram33_left : Option (Grid 12) := box11391_3_gram33_leftRows.map Grid.ofRows
private theorem box11391_3_gram33_left_eq : splitChild? row11391Orientation.signs box11391_3_gram32_left 0 0 5 10 (154283008278064) false = box11391_3_gram33_left := by decide +kernel

private def box11391_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram32_left 0 0 5 10 (154283008278064) true).map Grid.toRows)
private def box11391_3_gram33_right : Option (Grid 12) := box11391_3_gram33_rightRows.map Grid.ofRows
private theorem box11391_3_gram33_right_eq : splitChild? row11391Orientation.signs box11391_3_gram32_left 0 0 5 10 (154283008278064) true = box11391_3_gram33_right := by decide +kernel

private def box11391_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram33_left.bind (run row11391Orientation.signs 3 0x86a5a78565ba))).map Grid.toRows)
private def box11391_3_gram34_run0 : Option (Grid 12) := box11391_3_gram34_run0Rows.map Grid.ofRows
private theorem box11391_3_gram34_run0_eq : (box11391_3_gram33_left.bind (run row11391Orientation.signs 3 0x86a5a78565ba)) = box11391_3_gram34_run0 := by decide +kernel

private theorem box11391_3_gram34_run : box11391_3_gram33_left.bind (run row11391Orientation.signs 3 0x86a5a78565ba) = box11391_3_gram34_run0 :=
  box11391_3_gram34_run0_eq

private def box11391_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram34_run0 0 0 5 11 (-87492275760244) false).map Grid.toRows)
private def box11391_3_gram34_left : Option (Grid 12) := box11391_3_gram34_leftRows.map Grid.ofRows
private theorem box11391_3_gram34_left_eq : splitChild? row11391Orientation.signs box11391_3_gram34_run0 0 0 5 11 (-87492275760244) false = box11391_3_gram34_left := by decide +kernel

private def box11391_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_3_gram34_run0 0 0 5 11 (-87492275760244) true).map Grid.toRows)
private def box11391_3_gram34_right : Option (Grid 12) := box11391_3_gram34_rightRows.map Grid.ofRows
private theorem box11391_3_gram34_right_eq : splitChild? row11391Orientation.signs box11391_3_gram34_run0 0 0 5 11 (-87492275760244) true = box11391_3_gram34_right := by decide +kernel

private def box11391_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram34_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875))).map Grid.toRows)
private def box11391_3_gram35_run0 : Option (Grid 12) := box11391_3_gram35_run0Rows.map Grid.ofRows
private theorem box11391_3_gram35_run0_eq : (box11391_3_gram34_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875)) = box11391_3_gram35_run0 := by decide +kernel

private theorem box11391_3_gram35_run : box11391_3_gram34_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875) = box11391_3_gram35_run0 :=
  box11391_3_gram35_run0_eq

def box11391_3_gram35 : Tree 12 := .close 7 0x86ba86b9b8a998a686b5b8a5b875
private theorem box11391_3_gram35_checked : box11391_3_gram35.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box11391_3_gram35_run (by decide +kernel)

private def box11391_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram34_right.bind (run row11391Orientation.signs 12 0x865265ba82ba82b9b8a9a29798a6a7b597b586b5b8a5b875))).map Grid.toRows)
private def box11391_3_gram36_run0 : Option (Grid 12) := box11391_3_gram36_run0Rows.map Grid.ofRows
private theorem box11391_3_gram36_run0_eq : (box11391_3_gram34_right.bind (run row11391Orientation.signs 12 0x865265ba82ba82b9b8a9a29798a6a7b597b586b5b8a5b875)) = box11391_3_gram36_run0 := by decide +kernel

private theorem box11391_3_gram36_run : box11391_3_gram34_right.bind (run row11391Orientation.signs 12 0x865265ba82ba82b9b8a9a29798a6a7b597b586b5b8a5b875) = box11391_3_gram36_run0 :=
  box11391_3_gram36_run0_eq

def box11391_3_gram36 : Tree 12 := .close 12 0x865265ba82ba82b9b8a9a29798a6a7b597b586b5b8a5b875
private theorem box11391_3_gram36_checked : box11391_3_gram36.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram36_run (by decide +kernel)

def box11391_3_gram34 : Tree 12 := .split 3 0x86a5a78565ba 5 11 (-87492275760244) box11391_3_gram35 box11391_3_gram36
private theorem box11391_3_gram34_checked : box11391_3_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box11391_3_gram34_run box11391_3_gram34_left_eq box11391_3_gram34_right_eq box11391_3_gram35_checked box11391_3_gram36_checked

private def box11391_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram33_right.bind (run row11391Orientation.signs 10 0x84a9a4b8b4a898b6b8a6b87586a4875353a8a485))).map Grid.toRows)
private def box11391_3_gram37_run0 : Option (Grid 12) := box11391_3_gram37_run0Rows.map Grid.ofRows
private theorem box11391_3_gram37_run0_eq : (box11391_3_gram33_right.bind (run row11391Orientation.signs 10 0x84a9a4b8b4a898b6b8a6b87586a4875353a8a485)) = box11391_3_gram37_run0 := by decide +kernel

private theorem box11391_3_gram37_run : box11391_3_gram33_right.bind (run row11391Orientation.signs 10 0x84a9a4b8b4a898b6b8a6b87586a4875353a8a485) = box11391_3_gram37_run0 :=
  box11391_3_gram37_run0_eq

def box11391_3_gram37 : Tree 12 := .close 10 0x84a9a4b8b4a898b6b8a6b87586a4875353a8a485
private theorem box11391_3_gram37_checked : box11391_3_gram37.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram37_run (by decide +kernel)

def box11391_3_gram33 : Tree 12 := .split 0 0x0 5 10 (154283008278064) box11391_3_gram34 box11391_3_gram37
private theorem box11391_3_gram33_checked : box11391_3_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box11391_3_gram33_run box11391_3_gram33_left_eq box11391_3_gram33_right_eq box11391_3_gram34_checked box11391_3_gram37_checked

private def box11391_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram32_right.bind (run row11391Orientation.signs 32 0x873272818721218021308210321072baa7b9b2a721a797b6a2b6b27682a5a785814397a287a2a792a1728172438187212130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381827176b9b2a797b6a2b692b6b27682a5b295a78598a297a287a2a792985276b997b6a2b692b6b27682a5b29597a2827176b997b6a2b692b6b276b295a785875376b953a897b692b6b276a7b597b5b29595ba76b9a5b997b5))).map Grid.toRows)
private def box11391_3_gram38_run0 : Option (Grid 12) := box11391_3_gram38_run0Rows.map Grid.ofRows
private theorem box11391_3_gram38_run0_eq : (box11391_3_gram32_right.bind (run row11391Orientation.signs 32 0x873272818721218021308210321072baa7b9b2a721a797b6a2b6b27682a5a785814397a287a2a792a1728172438187212130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381827176b9b2a797b6a2b692b6b27682a5b295a78598a297a287a2a792985276b997b6a2b692b6b27682a5b29597a2827176b997b6a2b692b6b276b295a785875376b953a897b692b6b276a7b597b5b29595ba76b9a5b997b5)) = box11391_3_gram38_run0 := by decide +kernel

private def box11391_3_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram38_run0.bind (run row11391Orientation.signs 32 0x873272818721218021308210321072baa7b9b2a721a797b6a2b6b27682a5a785814397a287a2a792a1728172438187212130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381827176b9b2a797b6a2b692b6b27682a5b295a78598a297a2))).map Grid.toRows)
private def box11391_3_gram38_run32 : Option (Grid 12) := box11391_3_gram38_run32Rows.map Grid.ofRows
private theorem box11391_3_gram38_run32_eq : (box11391_3_gram38_run0.bind (run row11391Orientation.signs 32 0x873272818721218021308210321072baa7b9b2a721a797b6a2b6b27682a5a785814397a287a2a792a1728172438187212130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381827176b9b2a797b6a2b692b6b27682a5b295a78598a297a2)) = box11391_3_gram38_run32 := by decide +kernel

private def box11391_3_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_3_gram38_run32.bind (run row11391Orientation.signs 21 0x873272818721218021308210321072baa7b9b2a721a797b6a2b6b27682a5a785814397a287a2a792a172))).map Grid.toRows)
private def box11391_3_gram38_run64 : Option (Grid 12) := box11391_3_gram38_run64Rows.map Grid.ofRows
private theorem box11391_3_gram38_run64_eq : (box11391_3_gram38_run32.bind (run row11391Orientation.signs 21 0x873272818721218021308210321072baa7b9b2a721a797b6a2b6b27682a5a785814397a287a2a792a172)) = box11391_3_gram38_run64 := by decide +kernel

private theorem box11391_3_gram38_run : box11391_3_gram32_right.bind (run row11391Orientation.signs 85 0x873272818721218021308210321072baa7b9b2a721a797b6a2b6b27682a5a785814397a287a2a792a1728172438187212130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381827176b9b2a797b6a2b692b6b27682a5b295a78598a297a287a2a792985276b997b6a2b692b6b27682a5b29597a2827176b997b6a2b692b6b276b295a785875376b953a897b692b6b276a7b597b5b29595ba76b9a5b997b5) = box11391_3_gram38_run64 :=
  run_from_eq row11391Orientation.signs 32 53 0x873272818721218021308210321072baa7b9b2a721a797b6a2b6b27682a5a785814397a287a2a792a1728172438187212130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381827176b9b2a797b6a2b692b6b27682a5b295a78598a297a287a2a792985276b997b6a2b692b6b27682a5b29597a2827176b997b6a2b692b6b276b295a785875376b953a897b692b6b276a7b597b5b29595ba76b9a5b997b5 box11391_3_gram38_run0_eq (run_from_eq row11391Orientation.signs 32 21 0x873272818721218021308210321072baa7b9b2a721a797b6a2b6b27682a5a785814397a287a2a792a1728172438187212130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381827176b9b2a797b6a2b692b6b27682a5b295a78598a297a2 box11391_3_gram38_run32_eq (box11391_3_gram38_run64_eq))

def box11391_3_gram38 : Tree 12 := .close 85 0x873272818721218021308210321072baa7b9b2a721a797b6a2b6b27682a5a785814397a287a2a792a1728172438187212130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381827176b9b2a797b6a2b692b6b27682a5b295a78598a297a287a2a792985276b997b6a2b692b6b27682a5b29597a2827176b997b6a2b692b6b276b295a785875376b953a897b692b6b276a7b597b5b29595ba76b9a5b997b5
private theorem box11391_3_gram38_checked : box11391_3_gram38.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box11391_3_gram38_run (by decide +kernel)

def box11391_3_gram32 : Tree 12 := .split 1 0x95ba 5 11 (-63937605559043) box11391_3_gram33 box11391_3_gram38
private theorem box11391_3_gram32_checked : box11391_3_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box11391_3_gram32_run box11391_3_gram32_left_eq box11391_3_gram32_right_eq box11391_3_gram33_checked box11391_3_gram38_checked

def box11391_3_gram24 : Tree 12 := .split 3 0x8271875353a8 5 11 (-111046945961444) box11391_3_gram25 box11391_3_gram32
private theorem box11391_3_gram24_checked : box11391_3_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_3_gram24_run box11391_3_gram24_left_eq box11391_3_gram24_right_eq box11391_3_gram25_checked box11391_3_gram32_checked

def box11391_3_gram0 : Tree 12 := .split 11 0x213040313270a2b6b2767081a384a1848143b3724381 5 10 (111046945961443) box11391_3_gram1 box11391_3_gram24
private theorem box11391_3_gram0_checked : box11391_3_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_3_start = true :=
  Tree.checkToFrom_split_eq box11391_3_gram0_run box11391_3_gram0_left_eq box11391_3_gram0_right_eq box11391_3_gram1_checked box11391_3_gram24_checked

def box11391_3 : CoherenceTree 12 := .box box11391_3_gram0

theorem box11391_3_checked : box11391_3.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11391_3_gram0)
    box11391_3_start_eq box11391_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
