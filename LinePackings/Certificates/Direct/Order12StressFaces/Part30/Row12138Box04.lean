module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12138_4_start : Option (Grid 12) := box12138_4_startRows.map Grid.ofRows
private theorem box12138_4_start_eq : (some (angleStart row12138Pattern row12138Cuts (206743370393976, 207112806300908))) = box12138_4_start := by decide +kernel

private def box12138_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_start.bind (run row12138Orientation.signs 32 0x6497219772b6b27696719271904140312130612043103210219772b6b27672b6b276927140312130321043912130321096a764a761a772b6b2a686b592b5b194a9749174b083b1732130))).map Grid.toRows)
private def box12138_4_gram0_run0 : Option (Grid 12) := box12138_4_gram0_run0Rows.map Grid.ofRows
private theorem box12138_4_gram0_run0_eq : (box12138_4_start.bind (run row12138Orientation.signs 32 0x6497219772b6b27696719271904140312130612043103210219772b6b27672b6b276927140312130321043912130321096a764a761a772b6b2a686b592b5b194a9749174b083b1732130)) = box12138_4_gram0_run0 := by decide +kernel

private def box12138_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram0_run0.bind (run row12138Orientation.signs 5 0x6497219772b6b2769671))).map Grid.toRows)
private def box12138_4_gram0_run32 : Option (Grid 12) := box12138_4_gram0_run32Rows.map Grid.ofRows
private theorem box12138_4_gram0_run32_eq : (box12138_4_gram0_run0.bind (run row12138Orientation.signs 5 0x6497219772b6b2769671)) = box12138_4_gram0_run32 := by decide +kernel

private theorem box12138_4_gram0_run : box12138_4_start.bind (run row12138Orientation.signs 37 0x6497219772b6b27696719271904140312130612043103210219772b6b27672b6b276927140312130321043912130321096a764a761a772b6b2a686b592b5b194a9749174b083b1732130) = box12138_4_gram0_run32 :=
  run_from_eq row12138Orientation.signs 32 5 0x6497219772b6b27696719271904140312130612043103210219772b6b27672b6b276927140312130321043912130321096a764a761a772b6b2a686b592b5b194a9749174b083b1732130 box12138_4_gram0_run0_eq (box12138_4_gram0_run32_eq)

private def box12138_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram0_run32 0 0 8 10 (-112791124089860) false).map Grid.toRows)
private def box12138_4_gram0_left : Option (Grid 12) := box12138_4_gram0_leftRows.map Grid.ofRows
private theorem box12138_4_gram0_left_eq : splitChild? row12138Orientation.signs box12138_4_gram0_run32 0 0 8 10 (-112791124089860) false = box12138_4_gram0_left := by decide +kernel

private def box12138_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram0_run32 0 0 8 10 (-112791124089860) true).map Grid.toRows)
private def box12138_4_gram0_right : Option (Grid 12) := box12138_4_gram0_rightRows.map Grid.ofRows
private theorem box12138_4_gram0_right_eq : splitChild? row12138Orientation.signs box12138_4_gram0_run32 0 0 8 10 (-112791124089860) true = box12138_4_gram0_right := by decide +kernel

private def box12138_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram0_left.bind (run row12138Orientation.signs 32 0x86416120619884a6819460848674849187418490864096baa9b684a686a4819496719041403184908640213061204310321086ba64bab4a861a7a197219784a6a98592719041403184909580213043103210))).map Grid.toRows)
private def box12138_4_gram1_run0 : Option (Grid 12) := box12138_4_gram1_run0Rows.map Grid.ofRows
private theorem box12138_4_gram1_run0_eq : (box12138_4_gram0_left.bind (run row12138Orientation.signs 32 0x86416120619884a6819460848674849187418490864096baa9b684a686a4819496719041403184908640213061204310321086ba64bab4a861a7a197219784a6a98592719041403184909580213043103210)) = box12138_4_gram1_run0 := by decide +kernel

private def box12138_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram1_run0.bind (run row12138Orientation.signs 9 0x86416120619884a681946084867484918741))).map Grid.toRows)
private def box12138_4_gram1_run32 : Option (Grid 12) := box12138_4_gram1_run32Rows.map Grid.ofRows
private theorem box12138_4_gram1_run32_eq : (box12138_4_gram1_run0.bind (run row12138Orientation.signs 9 0x86416120619884a681946084867484918741)) = box12138_4_gram1_run32 := by decide +kernel

private theorem box12138_4_gram1_run : box12138_4_gram0_left.bind (run row12138Orientation.signs 41 0x86416120619884a6819460848674849187418490864096baa9b684a686a4819496719041403184908640213061204310321086ba64bab4a861a7a197219784a6a98592719041403184909580213043103210) = box12138_4_gram1_run32 :=
  run_from_eq row12138Orientation.signs 32 9 0x86416120619884a6819460848674849187418490864096baa9b684a686a4819496719041403184908640213061204310321086ba64bab4a861a7a197219784a6a98592719041403184909580213043103210 box12138_4_gram1_run0_eq (box12138_4_gram1_run32_eq)

def box12138_4_gram1 : Tree 12 := .close 41 0x86416120619884a6819460848674849187418490864096baa9b684a686a4819496719041403184908640213061204310321086ba64bab4a861a7a197219784a6a98592719041403184909580213043103210
private theorem box12138_4_gram1_checked : box12138_4_gram1.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box12138_4_gram1_run (by decide +kernel)

private def box12138_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram0_right.bind (run row12138Orientation.signs 16 0xa074927140318490958021304310321042972197927190414031213043103210))).map Grid.toRows)
private def box12138_4_gram2_run0 : Option (Grid 12) := box12138_4_gram2_run0Rows.map Grid.ofRows
private theorem box12138_4_gram2_run0_eq : (box12138_4_gram0_right.bind (run row12138Orientation.signs 16 0xa074927140318490958021304310321042972197927190414031213043103210)) = box12138_4_gram2_run0 := by decide +kernel

private theorem box12138_4_gram2_run : box12138_4_gram0_right.bind (run row12138Orientation.signs 16 0xa074927140318490958021304310321042972197927190414031213043103210) = box12138_4_gram2_run0 :=
  box12138_4_gram2_run0_eq

private def box12138_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram2_run0 0 0 8 11 (-111026841004724) false).map Grid.toRows)
private def box12138_4_gram2_left : Option (Grid 12) := box12138_4_gram2_leftRows.map Grid.ofRows
private theorem box12138_4_gram2_left_eq : splitChild? row12138Orientation.signs box12138_4_gram2_run0 0 0 8 11 (-111026841004724) false = box12138_4_gram2_left := by decide +kernel

private def box12138_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram2_run0 0 0 8 11 (-111026841004724) true).map Grid.toRows)
private def box12138_4_gram2_right : Option (Grid 12) := box12138_4_gram2_rightRows.map Grid.ofRows
private theorem box12138_4_gram2_right_eq : splitChild? row12138Orientation.signs box12138_4_gram2_run0 0 0 8 11 (-111026841004724) true = box12138_4_gram2_right := by decide +kernel

private def box12138_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram2_left.bind (run row12138Orientation.signs 1 0xb598))).map Grid.toRows)
private def box12138_4_gram3_run0 : Option (Grid 12) := box12138_4_gram3_run0Rows.map Grid.ofRows
private theorem box12138_4_gram3_run0_eq : (box12138_4_gram2_left.bind (run row12138Orientation.signs 1 0xb598)) = box12138_4_gram3_run0 := by decide +kernel

private theorem box12138_4_gram3_run : box12138_4_gram2_left.bind (run row12138Orientation.signs 1 0xb598) = box12138_4_gram3_run0 :=
  box12138_4_gram3_run0_eq

def box12138_4_gram3 : Tree 12 := .close 1 0xb598
private theorem box12138_4_gram3_checked : box12138_4_gram3.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box12138_4_gram3_run (by decide +kernel)

private theorem box12138_4_gram4_run : box12138_4_gram2_right.bind (run row12138Orientation.signs 0 0x0) = box12138_4_gram2_right :=
  run_from_zero row12138Orientation.signs 0 box12138_4_gram2_right

private def box12138_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram2_right 0 0 8 10 (-67511079243976) false).map Grid.toRows)
private def box12138_4_gram4_left : Option (Grid 12) := box12138_4_gram4_leftRows.map Grid.ofRows
private theorem box12138_4_gram4_left_eq : splitChild? row12138Orientation.signs box12138_4_gram2_right 0 0 8 10 (-67511079243976) false = box12138_4_gram4_left := by decide +kernel

private def box12138_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram2_right 0 0 8 10 (-67511079243976) true).map Grid.toRows)
private def box12138_4_gram4_right : Option (Grid 12) := box12138_4_gram4_rightRows.map Grid.ofRows
private theorem box12138_4_gram4_right_eq : splitChild? row12138Orientation.signs box12138_4_gram2_right 0 0 8 10 (-67511079243976) true = box12138_4_gram4_right := by decide +kernel

private def box12138_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba))).map Grid.toRows)
private def box12138_4_gram5_run0 : Option (Grid 12) := box12138_4_gram5_run0Rows.map Grid.ofRows
private theorem box12138_4_gram5_run0_eq : (box12138_4_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba)) = box12138_4_gram5_run0 := by decide +kernel

private theorem box12138_4_gram5_run : box12138_4_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba) = box12138_4_gram5_run0 :=
  box12138_4_gram5_run0_eq

private def box12138_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram5_run0 0 0 8 11 (-66628937701408) false).map Grid.toRows)
private def box12138_4_gram5_left : Option (Grid 12) := box12138_4_gram5_leftRows.map Grid.ofRows
private theorem box12138_4_gram5_left_eq : splitChild? row12138Orientation.signs box12138_4_gram5_run0 0 0 8 11 (-66628937701408) false = box12138_4_gram5_left := by decide +kernel

private def box12138_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram5_run0 0 0 8 11 (-66628937701408) true).map Grid.toRows)
private def box12138_4_gram5_right : Option (Grid 12) := box12138_4_gram5_rightRows.map Grid.ofRows
private theorem box12138_4_gram5_right_eq : splitChild? row12138Orientation.signs box12138_4_gram5_run0 0 0 8 11 (-66628937701408) true = box12138_4_gram5_right := by decide +kernel

private def box12138_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198))).map Grid.toRows)
private def box12138_4_gram6_run0 : Option (Grid 12) := box12138_4_gram6_run0Rows.map Grid.ofRows
private theorem box12138_4_gram6_run0_eq : (box12138_4_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198)) = box12138_4_gram6_run0 := by decide +kernel

private theorem box12138_4_gram6_run : box12138_4_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198) = box12138_4_gram6_run0 :=
  box12138_4_gram6_run0_eq

def box12138_4_gram6 : Tree 12 := .close 8 0x91848174849187ba84b981b9b4a8b198
private theorem box12138_4_gram6_checked : box12138_4_gram6.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12138_4_gram6_run (by decide +kernel)

private def box12138_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram5_right.bind (run row12138Orientation.signs 4 0x64979671612087ba))).map Grid.toRows)
private def box12138_4_gram7_run0 : Option (Grid 12) := box12138_4_gram7_run0Rows.map Grid.ofRows
private theorem box12138_4_gram7_run0_eq : (box12138_4_gram5_right.bind (run row12138Orientation.signs 4 0x64979671612087ba)) = box12138_4_gram7_run0 := by decide +kernel

private theorem box12138_4_gram7_run : box12138_4_gram5_right.bind (run row12138Orientation.signs 4 0x64979671612087ba) = box12138_4_gram7_run0 :=
  box12138_4_gram7_run0_eq

private def box12138_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram7_run0 0 0 8 10 (-90151101666918) false).map Grid.toRows)
private def box12138_4_gram7_left : Option (Grid 12) := box12138_4_gram7_leftRows.map Grid.ofRows
private theorem box12138_4_gram7_left_eq : splitChild? row12138Orientation.signs box12138_4_gram7_run0 0 0 8 10 (-90151101666918) false = box12138_4_gram7_left := by decide +kernel

private def box12138_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram7_run0 0 0 8 10 (-90151101666918) true).map Grid.toRows)
private def box12138_4_gram7_right : Option (Grid 12) := box12138_4_gram7_rightRows.map Grid.ofRows
private theorem box12138_4_gram7_right_eq : splitChild? row12138Orientation.signs box12138_4_gram7_run0 0 0 8 10 (-90151101666918) true = box12138_4_gram7_right := by decide +kernel

private def box12138_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram7_left.bind (run row12138Orientation.signs 23 0x8641648084608640612061b8b198649784a68194608496718640612061a7a19784a66084864086baa9b886a784a6))).map Grid.toRows)
private def box12138_4_gram8_run0 : Option (Grid 12) := box12138_4_gram8_run0Rows.map Grid.ofRows
private theorem box12138_4_gram8_run0_eq : (box12138_4_gram7_left.bind (run row12138Orientation.signs 23 0x8641648084608640612061b8b198649784a68194608496718640612061a7a19784a66084864086baa9b886a784a6)) = box12138_4_gram8_run0 := by decide +kernel

private theorem box12138_4_gram8_run : box12138_4_gram7_left.bind (run row12138Orientation.signs 23 0x8641648084608640612061b8b198649784a68194608496718640612061a7a19784a66084864086baa9b886a784a6) = box12138_4_gram8_run0 :=
  box12138_4_gram8_run0_eq

def box12138_4_gram8 : Tree 12 := .close 23 0x8641648084608640612061b8b198649784a68194608496718640612061a7a19784a66084864086baa9b886a784a6
private theorem box12138_4_gram8_checked : box12138_4_gram8.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box12138_4_gram8_run (by decide +kernel)

private def box12138_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram7_right.bind (run row12138Orientation.signs 31 0x70a4a0947094a964906296716471927197617261403196ba43ba61a961a7a1979671a980b4806120a3b8b0a860a8a38784a6a086608487ba86ba86a7a085))).map Grid.toRows)
private def box12138_4_gram9_run0 : Option (Grid 12) := box12138_4_gram9_run0Rows.map Grid.ofRows
private theorem box12138_4_gram9_run0_eq : (box12138_4_gram7_right.bind (run row12138Orientation.signs 31 0x70a4a0947094a964906296716471927197617261403196ba43ba61a961a7a1979671a980b4806120a3b8b0a860a8a38784a6a086608487ba86ba86a7a085)) = box12138_4_gram9_run0 := by decide +kernel

private theorem box12138_4_gram9_run : box12138_4_gram7_right.bind (run row12138Orientation.signs 31 0x70a4a0947094a964906296716471927197617261403196ba43ba61a961a7a1979671a980b4806120a3b8b0a860a8a38784a6a086608487ba86ba86a7a085) = box12138_4_gram9_run0 :=
  box12138_4_gram9_run0_eq

def box12138_4_gram9 : Tree 12 := .close 31 0x70a4a0947094a964906296716471927197617261403196ba43ba61a961a7a1979671a980b4806120a3b8b0a860a8a38784a6a086608487ba86ba86a7a085
private theorem box12138_4_gram9_checked : box12138_4_gram9.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box12138_4_gram9_run (by decide +kernel)

def box12138_4_gram7 : Tree 12 := .split 4 0x64979671612087ba 8 10 (-90151101666918) box12138_4_gram8 box12138_4_gram9
private theorem box12138_4_gram7_checked : box12138_4_gram7.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box12138_4_gram7_run box12138_4_gram7_left_eq box12138_4_gram7_right_eq box12138_4_gram8_checked box12138_4_gram9_checked

def box12138_4_gram5 : Tree 12 := .split 3 0x819484a686ba 8 11 (-66628937701408) box12138_4_gram6 box12138_4_gram7
private theorem box12138_4_gram5_checked : box12138_4_gram5.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box12138_4_gram5_run box12138_4_gram5_left_eq box12138_4_gram5_right_eq box12138_4_gram6_checked box12138_4_gram7_checked

private def box12138_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085))).map Grid.toRows)
private def box12138_4_gram10_run0 : Option (Grid 12) := box12138_4_gram10_run0Rows.map Grid.ofRows
private theorem box12138_4_gram10_run0_eq : (box12138_4_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085)) = box12138_4_gram10_run0 := by decide +kernel

private theorem box12138_4_gram10_run : box12138_4_gram4_right.bind (run row12138Orientation.signs 2 0x86a5a085) = box12138_4_gram10_run0 :=
  box12138_4_gram10_run0_eq

private def box12138_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram10_run0 0 0 8 11 (-66628937701408) false).map Grid.toRows)
private def box12138_4_gram10_left : Option (Grid 12) := box12138_4_gram10_leftRows.map Grid.ofRows
private theorem box12138_4_gram10_left_eq : splitChild? row12138Orientation.signs box12138_4_gram10_run0 0 0 8 11 (-66628937701408) false = box12138_4_gram10_left := by decide +kernel

private def box12138_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_4_gram10_run0 0 0 8 11 (-66628937701408) true).map Grid.toRows)
private def box12138_4_gram10_right : Option (Grid 12) := box12138_4_gram10_rightRows.map Grid.ofRows
private theorem box12138_4_gram10_right_eq : splitChild? row12138Orientation.signs box12138_4_gram10_run0 0 0 8 11 (-66628937701408) true = box12138_4_gram10_right := by decide +kernel

private def box12138_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram10_left.bind (run row12138Orientation.signs 12 0xb32121303210b198219772b6819484b981b9b4a8b29882b5))).map Grid.toRows)
private def box12138_4_gram11_run0 : Option (Grid 12) := box12138_4_gram11_run0Rows.map Grid.ofRows
private theorem box12138_4_gram11_run0_eq : (box12138_4_gram10_left.bind (run row12138Orientation.signs 12 0xb32121303210b198219772b6819484b981b9b4a8b29882b5)) = box12138_4_gram11_run0 := by decide +kernel

private theorem box12138_4_gram11_run : box12138_4_gram10_left.bind (run row12138Orientation.signs 12 0xb32121303210b198219772b6819484b981b9b4a8b29882b5) = box12138_4_gram11_run0 :=
  box12138_4_gram11_run0_eq

def box12138_4_gram11 : Tree 12 := .close 12 0xb32121303210b198219772b6819484b981b9b4a8b29882b5
private theorem box12138_4_gram11_checked : box12138_4_gram11.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box12138_4_gram11_run (by decide +kernel)

private def box12138_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_4_gram10_right.bind (run row12138Orientation.signs 26 0xb176b1a461a46174a1646132b48064808460a140642063a8b0a860a842a6a086a2858265612086ba65a860a886a7a38587ba53b8))).map Grid.toRows)
private def box12138_4_gram12_run0 : Option (Grid 12) := box12138_4_gram12_run0Rows.map Grid.ofRows
private theorem box12138_4_gram12_run0_eq : (box12138_4_gram10_right.bind (run row12138Orientation.signs 26 0xb176b1a461a46174a1646132b48064808460a140642063a8b0a860a842a6a086a2858265612086ba65a860a886a7a38587ba53b8)) = box12138_4_gram12_run0 := by decide +kernel

private theorem box12138_4_gram12_run : box12138_4_gram10_right.bind (run row12138Orientation.signs 26 0xb176b1a461a46174a1646132b48064808460a140642063a8b0a860a842a6a086a2858265612086ba65a860a886a7a38587ba53b8) = box12138_4_gram12_run0 :=
  box12138_4_gram12_run0_eq

def box12138_4_gram12 : Tree 12 := .close 26 0xb176b1a461a46174a1646132b48064808460a140642063a8b0a860a842a6a086a2858265612086ba65a860a886a7a38587ba53b8
private theorem box12138_4_gram12_checked : box12138_4_gram12.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box12138_4_gram12_run (by decide +kernel)

def box12138_4_gram10 : Tree 12 := .split 2 0x86a5a085 8 11 (-66628937701408) box12138_4_gram11 box12138_4_gram12
private theorem box12138_4_gram10_checked : box12138_4_gram10.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box12138_4_gram10_run box12138_4_gram10_left_eq box12138_4_gram10_right_eq box12138_4_gram11_checked box12138_4_gram12_checked

def box12138_4_gram4 : Tree 12 := .split 0 0x0 8 10 (-67511079243976) box12138_4_gram5 box12138_4_gram10
private theorem box12138_4_gram4_checked : box12138_4_gram4.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12138_4_gram4_run box12138_4_gram4_left_eq box12138_4_gram4_right_eq box12138_4_gram5_checked box12138_4_gram10_checked

def box12138_4_gram2 : Tree 12 := .split 16 0xa074927140318490958021304310321042972197927190414031213043103210 8 11 (-111026841004724) box12138_4_gram3 box12138_4_gram4
private theorem box12138_4_gram2_checked : box12138_4_gram2.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12138_4_gram2_run box12138_4_gram2_left_eq box12138_4_gram2_right_eq box12138_4_gram3_checked box12138_4_gram4_checked

def box12138_4_gram0 : Tree 12 := .split 37 0x6497219772b6b27696719271904140312130612043103210219772b6b27672b6b276927140312130321043912130321096a764a761a772b6b2a686b592b5b194a9749174b083b1732130 8 10 (-112791124089860) box12138_4_gram1 box12138_4_gram2
private theorem box12138_4_gram0_checked : box12138_4_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_4_start = true :=
  Tree.checkToFrom_split_eq box12138_4_gram0_run box12138_4_gram0_left_eq box12138_4_gram0_right_eq box12138_4_gram1_checked box12138_4_gram2_checked

def box12138_4 : CoherenceTree 12 := .box box12138_4_gram0

theorem box12138_4_checked : box12138_4.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12138_4_gram0)
    box12138_4_start_eq box12138_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
