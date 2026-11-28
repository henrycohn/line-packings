module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box28249_13_start : Option (Grid 12) := box28249_13_startRows.map Grid.ofRows
private theorem box28249_13_start_eq : (some (angleStart row28249Pattern row28249Cuts (208590549928640, 208959985835573))) = box28249_13_start := by decide +kernel

private def box28249_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_start.bind (run row28249Orientation.signs 5 0x6390a083904395318230))).map Grid.toRows)
private def box28249_13_gram0_run0 : Option (Grid 12) := box28249_13_gram0_run0Rows.map Grid.ofRows
private theorem box28249_13_gram0_run0_eq : (box28249_13_start.bind (run row28249Orientation.signs 5 0x6390a083904395318230)) = box28249_13_gram0_run0 := by decide +kernel

private theorem box28249_13_gram0_run : box28249_13_start.bind (run row28249Orientation.signs 5 0x6390a083904395318230) = box28249_13_gram0_run0 :=
  box28249_13_gram0_run0_eq

private def box28249_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram0_run0 0 0 0 10 (-80929937215118) false).map Grid.toRows)
private def box28249_13_gram0_left : Option (Grid 12) := box28249_13_gram0_leftRows.map Grid.ofRows
private theorem box28249_13_gram0_left_eq : splitChild? row28249Orientation.signs box28249_13_gram0_run0 0 0 0 10 (-80929937215118) false = box28249_13_gram0_left := by decide +kernel

private def box28249_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram0_run0 0 0 0 10 (-80929937215118) true).map Grid.toRows)
private def box28249_13_gram0_right : Option (Grid 12) := box28249_13_gram0_rightRows.map Grid.ofRows
private theorem box28249_13_gram0_right_eq : splitChild? row28249Orientation.signs box28249_13_gram0_run0 0 0 0 10 (-80929937215118) true = box28249_13_gram0_right := by decide +kernel

private theorem box28249_13_gram1_run : box28249_13_gram0_left.bind (run row28249Orientation.signs 0 0x0) = box28249_13_gram0_left :=
  run_from_zero row28249Orientation.signs 0 box28249_13_gram0_left

private def box28249_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram0_left 0 0 0 7 (82138144403877) false).map Grid.toRows)
private def box28249_13_gram1_left : Option (Grid 12) := box28249_13_gram1_leftRows.map Grid.ofRows
private theorem box28249_13_gram1_left_eq : splitChild? row28249Orientation.signs box28249_13_gram0_left 0 0 0 7 (82138144403877) false = box28249_13_gram1_left := by decide +kernel

private def box28249_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram0_left 0 0 0 7 (82138144403877) true).map Grid.toRows)
private def box28249_13_gram1_right : Option (Grid 12) := box28249_13_gram1_rightRows.map Grid.ofRows
private theorem box28249_13_gram1_right_eq : splitChild? row28249Orientation.signs box28249_13_gram0_left 0 0 0 7 (82138144403877) true = box28249_13_gram1_right := by decide +kernel

private def box28249_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram1_left.bind (run row28249Orientation.signs 3 0xa95387939740))).map Grid.toRows)
private def box28249_13_gram2_run0 : Option (Grid 12) := box28249_13_gram2_run0Rows.map Grid.ofRows
private theorem box28249_13_gram2_run0_eq : (box28249_13_gram1_left.bind (run row28249Orientation.signs 3 0xa95387939740)) = box28249_13_gram2_run0 := by decide +kernel

private theorem box28249_13_gram2_run : box28249_13_gram1_left.bind (run row28249Orientation.signs 3 0xa95387939740) = box28249_13_gram2_run0 :=
  box28249_13_gram2_run0_eq

private def box28249_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram2_run0 0 0 0 10 (-128026125591137) false).map Grid.toRows)
private def box28249_13_gram2_left : Option (Grid 12) := box28249_13_gram2_leftRows.map Grid.ofRows
private theorem box28249_13_gram2_left_eq : splitChild? row28249Orientation.signs box28249_13_gram2_run0 0 0 0 10 (-128026125591137) false = box28249_13_gram2_left := by decide +kernel

private def box28249_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram2_run0 0 0 0 10 (-128026125591137) true).map Grid.toRows)
private def box28249_13_gram2_right : Option (Grid 12) := box28249_13_gram2_rightRows.map Grid.ofRows
private theorem box28249_13_gram2_right_eq : splitChild? row28249Orientation.signs box28249_13_gram2_run0 0 0 0 10 (-128026125591137) true = box28249_13_gram2_right := by decide +kernel

private def box28249_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram2_left.bind (run row28249Orientation.signs 6 0xa981a190a970974070a8a091))).map Grid.toRows)
private def box28249_13_gram3_run0 : Option (Grid 12) := box28249_13_gram3_run0Rows.map Grid.ofRows
private theorem box28249_13_gram3_run0_eq : (box28249_13_gram2_left.bind (run row28249Orientation.signs 6 0xa981a190a970974070a8a091)) = box28249_13_gram3_run0 := by decide +kernel

private theorem box28249_13_gram3_run : box28249_13_gram2_left.bind (run row28249Orientation.signs 6 0xa981a190a970974070a8a091) = box28249_13_gram3_run0 :=
  box28249_13_gram3_run0_eq

def box28249_13_gram3 : Tree 12 := .close 6 0xa981a190a970974070a8a091
private theorem box28249_13_gram3_checked : box28249_13_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box28249_13_gram3_run (by decide +kernel)

private def box28249_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram2_right.bind (run row28249Orientation.signs 3 0x73a8a390a970))).map Grid.toRows)
private def box28249_13_gram4_run0 : Option (Grid 12) := box28249_13_gram4_run0Rows.map Grid.ofRows
private theorem box28249_13_gram4_run0_eq : (box28249_13_gram2_right.bind (run row28249Orientation.signs 3 0x73a8a390a970)) = box28249_13_gram4_run0 := by decide +kernel

private theorem box28249_13_gram4_run : box28249_13_gram2_right.bind (run row28249Orientation.signs 3 0x73a8a390a970) = box28249_13_gram4_run0 :=
  box28249_13_gram4_run0_eq

def box28249_13_gram4 : Tree 12 := .close 3 0x73a8a390a970
private theorem box28249_13_gram4_checked : box28249_13_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box28249_13_gram4_run (by decide +kernel)

def box28249_13_gram2 : Tree 12 := .split 3 0xa95387939740 0 10 (-128026125591137) box28249_13_gram3 box28249_13_gram4
private theorem box28249_13_gram2_checked : box28249_13_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box28249_13_gram2_run box28249_13_gram2_left_eq box28249_13_gram2_right_eq box28249_13_gram3_checked box28249_13_gram4_checked

private def box28249_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram1_right.bind (run row28249Orientation.signs 1 0x7032))).map Grid.toRows)
private def box28249_13_gram5_run0 : Option (Grid 12) := box28249_13_gram5_run0Rows.map Grid.ofRows
private theorem box28249_13_gram5_run0_eq : (box28249_13_gram1_right.bind (run row28249Orientation.signs 1 0x7032)) = box28249_13_gram5_run0 := by decide +kernel

private theorem box28249_13_gram5_run : box28249_13_gram1_right.bind (run row28249Orientation.signs 1 0x7032) = box28249_13_gram5_run0 :=
  box28249_13_gram5_run0_eq

private def box28249_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram5_run0 0 0 0 10 (-128867753950755) false).map Grid.toRows)
private def box28249_13_gram5_left : Option (Grid 12) := box28249_13_gram5_leftRows.map Grid.ofRows
private theorem box28249_13_gram5_left_eq : splitChild? row28249Orientation.signs box28249_13_gram5_run0 0 0 0 10 (-128867753950755) false = box28249_13_gram5_left := by decide +kernel

private def box28249_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram5_run0 0 0 0 10 (-128867753950755) true).map Grid.toRows)
private def box28249_13_gram5_right : Option (Grid 12) := box28249_13_gram5_rightRows.map Grid.ofRows
private theorem box28249_13_gram5_right_eq : splitChild? row28249Orientation.signs box28249_13_gram5_run0 0 0 0 10 (-128867753950755) true = box28249_13_gram5_right := by decide +kernel

private def box28249_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram5_left.bind (run row28249Orientation.signs 2 0xa091a981))).map Grid.toRows)
private def box28249_13_gram6_run0 : Option (Grid 12) := box28249_13_gram6_run0Rows.map Grid.ofRows
private theorem box28249_13_gram6_run0_eq : (box28249_13_gram5_left.bind (run row28249Orientation.signs 2 0xa091a981)) = box28249_13_gram6_run0 := by decide +kernel

private theorem box28249_13_gram6_run : box28249_13_gram5_left.bind (run row28249Orientation.signs 2 0xa091a981) = box28249_13_gram6_run0 :=
  box28249_13_gram6_run0_eq

private def box28249_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram6_run0 0 0 0 7 (108150025088925) false).map Grid.toRows)
private def box28249_13_gram6_left : Option (Grid 12) := box28249_13_gram6_leftRows.map Grid.ofRows
private theorem box28249_13_gram6_left_eq : splitChild? row28249Orientation.signs box28249_13_gram6_run0 0 0 0 7 (108150025088925) false = box28249_13_gram6_left := by decide +kernel

private def box28249_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram6_run0 0 0 0 7 (108150025088925) true).map Grid.toRows)
private def box28249_13_gram6_right : Option (Grid 12) := box28249_13_gram6_rightRows.map Grid.ofRows
private theorem box28249_13_gram6_right_eq : splitChild? row28249Orientation.signs box28249_13_gram6_run0 0 0 0 7 (108150025088925) true = box28249_13_gram6_right := by decide +kernel

private def box28249_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram6_left.bind (run row28249Orientation.signs 10 0x80748793807387a187a0a1907190a97097407340))).map Grid.toRows)
private def box28249_13_gram7_run0 : Option (Grid 12) := box28249_13_gram7_run0Rows.map Grid.ofRows
private theorem box28249_13_gram7_run0_eq : (box28249_13_gram6_left.bind (run row28249Orientation.signs 10 0x80748793807387a187a0a1907190a97097407340)) = box28249_13_gram7_run0 := by decide +kernel

private theorem box28249_13_gram7_run : box28249_13_gram6_left.bind (run row28249Orientation.signs 10 0x80748793807387a187a0a1907190a97097407340) = box28249_13_gram7_run0 :=
  box28249_13_gram7_run0_eq

def box28249_13_gram7 : Tree 12 := .close 10 0x80748793807387a187a0a1907190a97097407340
private theorem box28249_13_gram7_checked : box28249_13_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box28249_13_gram7_run (by decide +kernel)

private def box28249_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram6_right.bind (run row28249Orientation.signs 22 0x5210a091a97071402130a27032702173703232707032a091a971a190327071949743703287a0327097407320))).map Grid.toRows)
private def box28249_13_gram8_run0 : Option (Grid 12) := box28249_13_gram8_run0Rows.map Grid.ofRows
private theorem box28249_13_gram8_run0_eq : (box28249_13_gram6_right.bind (run row28249Orientation.signs 22 0x5210a091a97071402130a27032702173703232707032a091a971a190327071949743703287a0327097407320)) = box28249_13_gram8_run0 := by decide +kernel

private theorem box28249_13_gram8_run : box28249_13_gram6_right.bind (run row28249Orientation.signs 22 0x5210a091a97071402130a27032702173703232707032a091a971a190327071949743703287a0327097407320) = box28249_13_gram8_run0 :=
  box28249_13_gram8_run0_eq

private def box28249_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram8_run0 0 0 0 10 (-148943681384013) false).map Grid.toRows)
private def box28249_13_gram8_left : Option (Grid 12) := box28249_13_gram8_leftRows.map Grid.ofRows
private theorem box28249_13_gram8_left_eq : splitChild? row28249Orientation.signs box28249_13_gram8_run0 0 0 0 10 (-148943681384013) false = box28249_13_gram8_left := by decide +kernel

private def box28249_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram8_run0 0 0 0 10 (-148943681384013) true).map Grid.toRows)
private def box28249_13_gram8_right : Option (Grid 12) := box28249_13_gram8_rightRows.map Grid.ofRows
private theorem box28249_13_gram8_right_eq : splitChild? row28249Orientation.signs box28249_13_gram8_run0 0 0 0 10 (-148943681384013) true = box28249_13_gram8_right := by decide +kernel

private def box28249_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram8_left.bind (run row28249Orientation.signs 32 0xb852853282a1a2715321a19052402140213054204210321050a952b852a74287b29671848273817387a1a9818541a93192a032a0a190a970a270b9502140a2302130a3209510921052104210321050a9b0a8428721877184827381738073ba5387a195a175a154a1a391a091a981a481a190a970a270a320))).map Grid.toRows)
private def box28249_13_gram9_run0 : Option (Grid 12) := box28249_13_gram9_run0Rows.map Grid.ofRows
private theorem box28249_13_gram9_run0_eq : (box28249_13_gram8_left.bind (run row28249Orientation.signs 32 0xb852853282a1a2715321a19052402140213054204210321050a952b852a74287b29671848273817387a1a9818541a93192a032a0a190a970a270b9502140a2302130a3209510921052104210321050a9b0a8428721877184827381738073ba5387a195a175a154a1a391a091a981a481a190a970a270a320)) = box28249_13_gram9_run0 := by decide +kernel

private def box28249_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram9_run0.bind (run row28249Orientation.signs 28 0xb852853282a1a2715321a19052402140213054204210321050a952b852a74287b29671848273817387a1a9818541a93192a032a0a190a970))).map Grid.toRows)
private def box28249_13_gram9_run32 : Option (Grid 12) := box28249_13_gram9_run32Rows.map Grid.ofRows
private theorem box28249_13_gram9_run32_eq : (box28249_13_gram9_run0.bind (run row28249Orientation.signs 28 0xb852853282a1a2715321a19052402140213054204210321050a952b852a74287b29671848273817387a1a9818541a93192a032a0a190a970)) = box28249_13_gram9_run32 := by decide +kernel

private theorem box28249_13_gram9_run : box28249_13_gram8_left.bind (run row28249Orientation.signs 60 0xb852853282a1a2715321a19052402140213054204210321050a952b852a74287b29671848273817387a1a9818541a93192a032a0a190a970a270b9502140a2302130a3209510921052104210321050a9b0a8428721877184827381738073ba5387a195a175a154a1a391a091a981a481a190a970a270a320) = box28249_13_gram9_run32 :=
  run_from_eq row28249Orientation.signs 32 28 0xb852853282a1a2715321a19052402140213054204210321050a952b852a74287b29671848273817387a1a9818541a93192a032a0a190a970a270b9502140a2302130a3209510921052104210321050a9b0a8428721877184827381738073ba5387a195a175a154a1a391a091a981a481a190a970a270a320 box28249_13_gram9_run0_eq (box28249_13_gram9_run32_eq)

def box28249_13_gram9 : Tree 12 := .close 60 0xb852853282a1a2715321a19052402140213054204210321050a952b852a74287b29671848273817387a1a9818541a93192a032a0a190a970a270b9502140a2302130a3209510921052104210321050a9b0a8428721877184827381738073ba5387a195a175a154a1a391a091a981a481a190a970a270a320
private theorem box28249_13_gram9_checked : box28249_13_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box28249_13_gram9_run (by decide +kernel)

private def box28249_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram8_right.bind (run row28249Orientation.signs 32 0xa38232a0a2702130a32075a382738073ba53703232a0a270a320951050a9703287a1a98132a0a190a970a270703232a0a2707140a320a382703282a182a0a190a270))).map Grid.toRows)
private def box28249_13_gram10_run0 : Option (Grid 12) := box28249_13_gram10_run0Rows.map Grid.ofRows
private theorem box28249_13_gram10_run0_eq : (box28249_13_gram8_right.bind (run row28249Orientation.signs 32 0xa38232a0a2702130a32075a382738073ba53703232a0a270a320951050a9703287a1a98132a0a190a970a270703232a0a2707140a320a382703282a182a0a190a270)) = box28249_13_gram10_run0 := by decide +kernel

private def box28249_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram10_run0.bind (run row28249Orientation.signs 1 0xa382))).map Grid.toRows)
private def box28249_13_gram10_run32 : Option (Grid 12) := box28249_13_gram10_run32Rows.map Grid.ofRows
private theorem box28249_13_gram10_run32_eq : (box28249_13_gram10_run0.bind (run row28249Orientation.signs 1 0xa382)) = box28249_13_gram10_run32 := by decide +kernel

private theorem box28249_13_gram10_run : box28249_13_gram8_right.bind (run row28249Orientation.signs 33 0xa38232a0a2702130a32075a382738073ba53703232a0a270a320951050a9703287a1a98132a0a190a970a270703232a0a2707140a320a382703282a182a0a190a270) = box28249_13_gram10_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0xa38232a0a2702130a32075a382738073ba53703232a0a270a320951050a9703287a1a98132a0a190a970a270703232a0a2707140a320a382703282a182a0a190a270 box28249_13_gram10_run0_eq (box28249_13_gram10_run32_eq)

private def box28249_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram10_run32 0 0 0 10 (-138905717667384) false).map Grid.toRows)
private def box28249_13_gram10_left : Option (Grid 12) := box28249_13_gram10_leftRows.map Grid.ofRows
private theorem box28249_13_gram10_left_eq : splitChild? row28249Orientation.signs box28249_13_gram10_run32 0 0 0 10 (-138905717667384) false = box28249_13_gram10_left := by decide +kernel

private def box28249_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram10_run32 0 0 0 10 (-138905717667384) true).map Grid.toRows)
private def box28249_13_gram10_right : Option (Grid 12) := box28249_13_gram10_rightRows.map Grid.ofRows
private theorem box28249_13_gram10_right_eq : splitChild? row28249Orientation.signs box28249_13_gram10_run32 0 0 0 10 (-138905717667384) true = box28249_13_gram10_right := by decide +kernel

private def box28249_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram10_left.bind (run row28249Orientation.signs 32 0xb2a882a7b29682a3a283a273a382ba32873292a082a032a0a270b950a940a430a230a320951050a9b3a8b0a8b296b9a595a380a3a983ba53a382703282a192a032a0a270a940a430a230a130a320))).map Grid.toRows)
private def box28249_13_gram11_run0 : Option (Grid 12) := box28249_13_gram11_run0Rows.map Grid.ofRows
private theorem box28249_13_gram11_run0_eq : (box28249_13_gram10_left.bind (run row28249Orientation.signs 32 0xb2a882a7b29682a3a283a273a382ba32873292a082a032a0a270b950a940a430a230a320951050a9b3a8b0a8b296b9a595a380a3a983ba53a382703282a192a032a0a270a940a430a230a130a320)) = box28249_13_gram11_run0 := by decide +kernel

private def box28249_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram11_run0.bind (run row28249Orientation.signs 7 0xb2a882a7b29682a3a283a273a382))).map Grid.toRows)
private def box28249_13_gram11_run32 : Option (Grid 12) := box28249_13_gram11_run32Rows.map Grid.ofRows
private theorem box28249_13_gram11_run32_eq : (box28249_13_gram11_run0.bind (run row28249Orientation.signs 7 0xb2a882a7b29682a3a283a273a382)) = box28249_13_gram11_run32 := by decide +kernel

private theorem box28249_13_gram11_run : box28249_13_gram10_left.bind (run row28249Orientation.signs 39 0xb2a882a7b29682a3a283a273a382ba32873292a082a032a0a270b950a940a430a230a320951050a9b3a8b0a8b296b9a595a380a3a983ba53a382703282a192a032a0a270a940a430a230a130a320) = box28249_13_gram11_run32 :=
  run_from_eq row28249Orientation.signs 32 7 0xb2a882a7b29682a3a283a273a382ba32873292a082a032a0a270b950a940a430a230a320951050a9b3a8b0a8b296b9a595a380a3a983ba53a382703282a192a032a0a270a940a430a230a130a320 box28249_13_gram11_run0_eq (box28249_13_gram11_run32_eq)

def box28249_13_gram11 : Tree 12 := .close 39 0xb2a882a7b29682a3a283a273a382ba32873292a082a032a0a270b950a940a430a230a320951050a9b3a8b0a8b296b9a595a380a3a983ba53a382703282a192a032a0a270a940a430a230a130a320
private theorem box28249_13_gram11_checked : box28249_13_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box28249_13_gram11_run (by decide +kernel)

private def box28249_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram10_right.bind (run row28249Orientation.signs 29 0x52b8b29682a352a3a273a382853252a192a082a032a0a270b950a230a1302130a320951050a9b0a852a380a3a9835273a382703282a032a0a270))).map Grid.toRows)
private def box28249_13_gram12_run0 : Option (Grid 12) := box28249_13_gram12_run0Rows.map Grid.ofRows
private theorem box28249_13_gram12_run0_eq : (box28249_13_gram10_right.bind (run row28249Orientation.signs 29 0x52b8b29682a352a3a273a382853252a192a082a032a0a270b950a230a1302130a320951050a9b0a852a380a3a9835273a382703282a032a0a270)) = box28249_13_gram12_run0 := by decide +kernel

private theorem box28249_13_gram12_run : box28249_13_gram10_right.bind (run row28249Orientation.signs 29 0x52b8b29682a352a3a273a382853252a192a082a032a0a270b950a230a1302130a320951050a9b0a852a380a3a9835273a382703282a032a0a270) = box28249_13_gram12_run0 :=
  box28249_13_gram12_run0_eq

def box28249_13_gram12 : Tree 12 := .close 29 0x52b8b29682a352a3a273a382853252a192a082a032a0a270b950a230a1302130a320951050a9b0a852a380a3a9835273a382703282a032a0a270
private theorem box28249_13_gram12_checked : box28249_13_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box28249_13_gram12_run (by decide +kernel)

def box28249_13_gram10 : Tree 12 := .split 33 0xa38232a0a2702130a32075a382738073ba53703232a0a270a320951050a9703287a1a98132a0a190a970a270703232a0a2707140a320a382703282a182a0a190a270 0 10 (-138905717667384) box28249_13_gram11 box28249_13_gram12
private theorem box28249_13_gram10_checked : box28249_13_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box28249_13_gram10_run box28249_13_gram10_left_eq box28249_13_gram10_right_eq box28249_13_gram11_checked box28249_13_gram12_checked

def box28249_13_gram8 : Tree 12 := .split 22 0x5210a091a97071402130a27032702173703232707032a091a971a190327071949743703287a0327097407320 0 10 (-148943681384013) box28249_13_gram9 box28249_13_gram10
private theorem box28249_13_gram8_checked : box28249_13_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box28249_13_gram8_run box28249_13_gram8_left_eq box28249_13_gram8_right_eq box28249_13_gram9_checked box28249_13_gram10_checked

def box28249_13_gram6 : Tree 12 := .split 2 0xa091a981 0 7 (108150025088925) box28249_13_gram7 box28249_13_gram8
private theorem box28249_13_gram6_checked : box28249_13_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box28249_13_gram6_run box28249_13_gram6_left_eq box28249_13_gram6_right_eq box28249_13_gram7_checked box28249_13_gram8_checked

private def box28249_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram5_right.bind (run row28249Orientation.signs 1 0xa981))).map Grid.toRows)
private def box28249_13_gram13_run0 : Option (Grid 12) := box28249_13_gram13_run0Rows.map Grid.ofRows
private theorem box28249_13_gram13_run0_eq : (box28249_13_gram5_right.bind (run row28249Orientation.signs 1 0xa981)) = box28249_13_gram13_run0 := by decide +kernel

private theorem box28249_13_gram13_run : box28249_13_gram5_right.bind (run row28249Orientation.signs 1 0xa981) = box28249_13_gram13_run0 :=
  box28249_13_gram13_run0_eq

private def box28249_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram13_run0 0 0 0 7 (108150025088925) false).map Grid.toRows)
private def box28249_13_gram13_left : Option (Grid 12) := box28249_13_gram13_leftRows.map Grid.ofRows
private theorem box28249_13_gram13_left_eq : splitChild? row28249Orientation.signs box28249_13_gram13_run0 0 0 0 7 (108150025088925) false = box28249_13_gram13_left := by decide +kernel

private def box28249_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram13_run0 0 0 0 7 (108150025088925) true).map Grid.toRows)
private def box28249_13_gram13_right : Option (Grid 12) := box28249_13_gram13_rightRows.map Grid.ofRows
private theorem box28249_13_gram13_right_eq : splitChild? row28249Orientation.signs box28249_13_gram13_run0 0 0 0 7 (108150025088925) true = box28249_13_gram13_right := by decide +kernel

private def box28249_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram13_left.bind (run row28249Orientation.signs 12 0x73a8a37073a8879373a8a3408793a470a490a97097407340))).map Grid.toRows)
private def box28249_13_gram14_run0 : Option (Grid 12) := box28249_13_gram14_run0Rows.map Grid.ofRows
private theorem box28249_13_gram14_run0_eq : (box28249_13_gram13_left.bind (run row28249Orientation.signs 12 0x73a8a37073a8879373a8a3408793a470a490a97097407340)) = box28249_13_gram14_run0 := by decide +kernel

private theorem box28249_13_gram14_run : box28249_13_gram13_left.bind (run row28249Orientation.signs 12 0x73a8a37073a8879373a8a3408793a470a490a97097407340) = box28249_13_gram14_run0 :=
  box28249_13_gram14_run0_eq

def box28249_13_gram14 : Tree 12 := .close 12 0x73a8a37073a8879373a8a3408793a470a490a97097407340
private theorem box28249_13_gram14_checked : box28249_13_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box28249_13_gram14_run (by decide +kernel)

private def box28249_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram13_right.bind (run row28249Orientation.signs 2 0x97437320))).map Grid.toRows)
private def box28249_13_gram15_run0 : Option (Grid 12) := box28249_13_gram15_run0Rows.map Grid.ofRows
private theorem box28249_13_gram15_run0_eq : (box28249_13_gram13_right.bind (run row28249Orientation.signs 2 0x97437320)) = box28249_13_gram15_run0 := by decide +kernel

private theorem box28249_13_gram15_run : box28249_13_gram13_right.bind (run row28249Orientation.signs 2 0x97437320) = box28249_13_gram15_run0 :=
  box28249_13_gram15_run0_eq

private def box28249_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram15_run0 0 0 0 10 (-104898845582937) false).map Grid.toRows)
private def box28249_13_gram15_left : Option (Grid 12) := box28249_13_gram15_leftRows.map Grid.ofRows
private theorem box28249_13_gram15_left_eq : splitChild? row28249Orientation.signs box28249_13_gram15_run0 0 0 0 10 (-104898845582937) false = box28249_13_gram15_left := by decide +kernel

private def box28249_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram15_run0 0 0 0 10 (-104898845582937) true).map Grid.toRows)
private def box28249_13_gram15_right : Option (Grid 12) := box28249_13_gram15_rightRows.map Grid.ofRows
private theorem box28249_13_gram15_right_eq : splitChild? row28249Orientation.signs box28249_13_gram15_run0 0 0 0 10 (-104898845582937) true = box28249_13_gram15_right := by decide +kernel

private def box28249_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram15_left.bind (run row28249Orientation.signs 13 0x703232a0a370a2702130703232a0a320a270703232a0a370a270))).map Grid.toRows)
private def box28249_13_gram16_run0 : Option (Grid 12) := box28249_13_gram16_run0Rows.map Grid.ofRows
private theorem box28249_13_gram16_run0_eq : (box28249_13_gram15_left.bind (run row28249Orientation.signs 13 0x703232a0a370a2702130703232a0a320a270703232a0a370a270)) = box28249_13_gram16_run0 := by decide +kernel

private theorem box28249_13_gram16_run : box28249_13_gram15_left.bind (run row28249Orientation.signs 13 0x703232a0a370a2702130703232a0a320a270703232a0a370a270) = box28249_13_gram16_run0 :=
  box28249_13_gram16_run0_eq

private def box28249_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram16_run0 0 0 0 10 (-116883299766846) false).map Grid.toRows)
private def box28249_13_gram16_left : Option (Grid 12) := box28249_13_gram16_leftRows.map Grid.ofRows
private theorem box28249_13_gram16_left_eq : splitChild? row28249Orientation.signs box28249_13_gram16_run0 0 0 0 10 (-116883299766846) false = box28249_13_gram16_left := by decide +kernel

private def box28249_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram16_run0 0 0 0 10 (-116883299766846) true).map Grid.toRows)
private def box28249_13_gram16_right : Option (Grid 12) := box28249_13_gram16_rightRows.map Grid.ofRows
private theorem box28249_13_gram16_right_eq : splitChild? row28249Orientation.signs box28249_13_gram16_run0 0 0 0 10 (-116883299766846) true = box28249_13_gram16_right := by decide +kernel

private def box28249_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram16_left.bind (run row28249Orientation.signs 32 0x52b050a952b8b0a8b29695a382a352a380a3a983a2735273a38295a175a152a1854192a032a0ba90a190a270b950a940a4308430a230a13081302130a320951050a9b0a895a375a382a380a3a9832173ba53a382703254a182a032a0a490a190a270a9407140a430a230a130a32080a3a983a382703282a182a032a0a370a270a130a320))).map Grid.toRows)
private def box28249_13_gram17_run0 : Option (Grid 12) := box28249_13_gram17_run0Rows.map Grid.ofRows
private theorem box28249_13_gram17_run0_eq : (box28249_13_gram16_left.bind (run row28249Orientation.signs 32 0x52b050a952b8b0a8b29695a382a352a380a3a983a2735273a38295a175a152a1854192a032a0ba90a190a270b950a940a4308430a230a13081302130a320951050a9b0a895a375a382a380a3a9832173ba53a382703254a182a032a0a490a190a270a9407140a430a230a130a32080a3a983a382703282a182a032a0a370a270a130a320)) = box28249_13_gram17_run0 := by decide +kernel

private def box28249_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram17_run0.bind (run row28249Orientation.signs 32 0x52b050a952b8b0a8b29695a382a352a380a3a983a2735273a38295a175a152a1854192a032a0ba90a190a270b950a940a4308430a230a13081302130a320951050a9b0a8))).map Grid.toRows)
private def box28249_13_gram17_run32 : Option (Grid 12) := box28249_13_gram17_run32Rows.map Grid.ofRows
private theorem box28249_13_gram17_run32_eq : (box28249_13_gram17_run0.bind (run row28249Orientation.signs 32 0x52b050a952b8b0a8b29695a382a352a380a3a983a2735273a38295a175a152a1854192a032a0ba90a190a270b950a940a4308430a230a13081302130a320951050a9b0a8)) = box28249_13_gram17_run32 := by decide +kernel

private def box28249_13_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram17_run32.bind (run row28249Orientation.signs 2 0x52b050a9))).map Grid.toRows)
private def box28249_13_gram17_run64 : Option (Grid 12) := box28249_13_gram17_run64Rows.map Grid.ofRows
private theorem box28249_13_gram17_run64_eq : (box28249_13_gram17_run32.bind (run row28249Orientation.signs 2 0x52b050a9)) = box28249_13_gram17_run64 := by decide +kernel

private theorem box28249_13_gram17_run : box28249_13_gram16_left.bind (run row28249Orientation.signs 66 0x52b050a952b8b0a8b29695a382a352a380a3a983a2735273a38295a175a152a1854192a032a0ba90a190a270b950a940a4308430a230a13081302130a320951050a9b0a895a375a382a380a3a9832173ba53a382703254a182a032a0a490a190a270a9407140a430a230a130a32080a3a983a382703282a182a032a0a370a270a130a320) = box28249_13_gram17_run64 :=
  run_from_eq row28249Orientation.signs 32 34 0x52b050a952b8b0a8b29695a382a352a380a3a983a2735273a38295a175a152a1854192a032a0ba90a190a270b950a940a4308430a230a13081302130a320951050a9b0a895a375a382a380a3a9832173ba53a382703254a182a032a0a490a190a270a9407140a430a230a130a32080a3a983a382703282a182a032a0a370a270a130a320 box28249_13_gram17_run0_eq (run_from_eq row28249Orientation.signs 32 2 0x52b050a952b8b0a8b29695a382a352a380a3a983a2735273a38295a175a152a1854192a032a0ba90a190a270b950a940a4308430a230a13081302130a320951050a9b0a8 box28249_13_gram17_run32_eq (box28249_13_gram17_run64_eq))

def box28249_13_gram17 : Tree 12 := .close 66 0x52b050a952b8b0a8b29695a382a352a380a3a983a2735273a38295a175a152a1854192a032a0ba90a190a270b950a940a4308430a230a13081302130a320951050a9b0a895a375a382a380a3a9832173ba53a382703254a182a032a0a490a190a270a9407140a430a230a130a32080a3a983a382703282a182a032a0a370a270a130a320
private theorem box28249_13_gram17_checked : box28249_13_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box28249_13_gram17_run (by decide +kernel)

private def box28249_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram16_right.bind (run row28249Orientation.signs 32 0xb2a8b296b9a582a3a38295a192a032a0ba90a190a970a2709740a230a320b0a882a3a983a3827032974182a032a0ba9080a3a983a382713282a182a032a0a270a9407140a430a1302130a320b0a87032ba8132a0a370a270a130))).map Grid.toRows)
private def box28249_13_gram18_run0 : Option (Grid 12) := box28249_13_gram18_run0Rows.map Grid.ofRows
private theorem box28249_13_gram18_run0_eq : (box28249_13_gram16_right.bind (run row28249Orientation.signs 32 0xb2a8b296b9a582a3a38295a192a032a0ba90a190a970a2709740a230a320b0a882a3a983a3827032974182a032a0ba9080a3a983a382713282a182a032a0a270a9407140a430a1302130a320b0a87032ba8132a0a370a270a130)) = box28249_13_gram18_run0 := by decide +kernel

private def box28249_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram18_run0.bind (run row28249Orientation.signs 13 0xb2a8b296b9a582a3a38295a192a032a0ba90a190a970a2709740))).map Grid.toRows)
private def box28249_13_gram18_run32 : Option (Grid 12) := box28249_13_gram18_run32Rows.map Grid.ofRows
private theorem box28249_13_gram18_run32_eq : (box28249_13_gram18_run0.bind (run row28249Orientation.signs 13 0xb2a8b296b9a582a3a38295a192a032a0ba90a190a970a2709740)) = box28249_13_gram18_run32 := by decide +kernel

private theorem box28249_13_gram18_run : box28249_13_gram16_right.bind (run row28249Orientation.signs 45 0xb2a8b296b9a582a3a38295a192a032a0ba90a190a970a2709740a230a320b0a882a3a983a3827032974182a032a0ba9080a3a983a382713282a182a032a0a270a9407140a430a1302130a320b0a87032ba8132a0a370a270a130) = box28249_13_gram18_run32 :=
  run_from_eq row28249Orientation.signs 32 13 0xb2a8b296b9a582a3a38295a192a032a0ba90a190a970a2709740a230a320b0a882a3a983a3827032974182a032a0ba9080a3a983a382713282a182a032a0a270a9407140a430a1302130a320b0a87032ba8132a0a370a270a130 box28249_13_gram18_run0_eq (box28249_13_gram18_run32_eq)

def box28249_13_gram18 : Tree 12 := .close 45 0xb2a8b296b9a582a3a38295a192a032a0ba90a190a970a2709740a230a320b0a882a3a983a3827032974182a032a0ba9080a3a983a382713282a182a032a0a270a9407140a430a1302130a320b0a87032ba8132a0a370a270a130
private theorem box28249_13_gram18_checked : box28249_13_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box28249_13_gram18_run (by decide +kernel)

def box28249_13_gram16 : Tree 12 := .split 13 0x703232a0a370a2702130703232a0a320a270703232a0a370a270 0 10 (-116883299766846) box28249_13_gram17 box28249_13_gram18
private theorem box28249_13_gram16_checked : box28249_13_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box28249_13_gram16_run box28249_13_gram16_left_eq box28249_13_gram16_right_eq box28249_13_gram17_checked box28249_13_gram18_checked

private def box28249_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram15_right.bind (run row28249Orientation.signs 5 0x703232a0a370a2709740))).map Grid.toRows)
private def box28249_13_gram19_run0 : Option (Grid 12) := box28249_13_gram19_run0Rows.map Grid.ofRows
private theorem box28249_13_gram19_run0_eq : (box28249_13_gram15_right.bind (run row28249Orientation.signs 5 0x703232a0a370a2709740)) = box28249_13_gram19_run0 := by decide +kernel

private theorem box28249_13_gram19_run : box28249_13_gram15_right.bind (run row28249Orientation.signs 5 0x703232a0a370a2709740) = box28249_13_gram19_run0 :=
  box28249_13_gram19_run0_eq

private def box28249_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram19_run0 0 0 0 10 (-92914391399028) false).map Grid.toRows)
private def box28249_13_gram19_left : Option (Grid 12) := box28249_13_gram19_leftRows.map Grid.ofRows
private theorem box28249_13_gram19_left_eq : splitChild? row28249Orientation.signs box28249_13_gram19_run0 0 0 0 10 (-92914391399028) false = box28249_13_gram19_left := by decide +kernel

private def box28249_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram19_run0 0 0 0 10 (-92914391399028) true).map Grid.toRows)
private def box28249_13_gram19_right : Option (Grid 12) := box28249_13_gram19_rightRows.map Grid.ofRows
private theorem box28249_13_gram19_right_eq : splitChild? row28249Orientation.signs box28249_13_gram19_run0 0 0 0 10 (-92914391399028) true = box28249_13_gram19_right := by decide +kernel

private def box28249_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram19_left.bind (run row28249Orientation.signs 32 0xb3a2b382ba32b296b9a5a983b9a195a192a032a0ba90a130a3209510b3a8b0a8b1a5a38282a150a19571ba90a190a970a27097402130b0a87132703275a132a0a190a970a2707140a1302130a320a3827032ba8182a032a0a190a270a940))).map Grid.toRows)
private def box28249_13_gram20_run0 : Option (Grid 12) := box28249_13_gram20_run0Rows.map Grid.ofRows
private theorem box28249_13_gram20_run0_eq : (box28249_13_gram19_left.bind (run row28249Orientation.signs 32 0xb3a2b382ba32b296b9a5a983b9a195a192a032a0ba90a130a3209510b3a8b0a8b1a5a38282a150a19571ba90a190a970a27097402130b0a87132703275a132a0a190a970a2707140a1302130a320a3827032ba8182a032a0a190a270a940)) = box28249_13_gram20_run0 := by decide +kernel

private def box28249_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram20_run0.bind (run row28249Orientation.signs 15 0xb3a2b382ba32b296b9a5a983b9a195a192a032a0ba90a130a3209510b3a8))).map Grid.toRows)
private def box28249_13_gram20_run32 : Option (Grid 12) := box28249_13_gram20_run32Rows.map Grid.ofRows
private theorem box28249_13_gram20_run32_eq : (box28249_13_gram20_run0.bind (run row28249Orientation.signs 15 0xb3a2b382ba32b296b9a5a983b9a195a192a032a0ba90a130a3209510b3a8)) = box28249_13_gram20_run32 := by decide +kernel

private theorem box28249_13_gram20_run : box28249_13_gram19_left.bind (run row28249Orientation.signs 47 0xb3a2b382ba32b296b9a5a983b9a195a192a032a0ba90a130a3209510b3a8b0a8b1a5a38282a150a19571ba90a190a970a27097402130b0a87132703275a132a0a190a970a2707140a1302130a320a3827032ba8182a032a0a190a270a940) = box28249_13_gram20_run32 :=
  run_from_eq row28249Orientation.signs 32 15 0xb3a2b382ba32b296b9a5a983b9a195a192a032a0ba90a130a3209510b3a8b0a8b1a5a38282a150a19571ba90a190a970a27097402130b0a87132703275a132a0a190a970a2707140a1302130a320a3827032ba8182a032a0a190a270a940 box28249_13_gram20_run0_eq (box28249_13_gram20_run32_eq)

def box28249_13_gram20 : Tree 12 := .close 47 0xb3a2b382ba32b296b9a5a983b9a195a192a032a0ba90a130a3209510b3a8b0a8b1a5a38282a150a19571ba90a190a970a27097402130b0a87132703275a132a0a190a970a2707140a1302130a320a3827032ba8182a032a0a190a270a940
private theorem box28249_13_gram20_checked : box28249_13_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box28249_13_gram20_run (by decide +kernel)

private def box28249_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram19_right.bind (run row28249Orientation.signs 32 0x92b6b983b283b3a2ba21b3212130a320b296b9a52173b9a195a1ba90a190a970a270974071409510b0a8b1a5703250a1ba8192a082a032a0a190a970a370a270))).map Grid.toRows)
private def box28249_13_gram21_run0 : Option (Grid 12) := box28249_13_gram21_run0Rows.map Grid.ofRows
private theorem box28249_13_gram21_run0_eq : (box28249_13_gram19_right.bind (run row28249Orientation.signs 32 0x92b6b983b283b3a2ba21b3212130a320b296b9a52173b9a195a1ba90a190a970a270974071409510b0a8b1a5703250a1ba8192a082a032a0a190a970a370a270)) = box28249_13_gram21_run0 := by decide +kernel

private theorem box28249_13_gram21_run : box28249_13_gram19_right.bind (run row28249Orientation.signs 32 0x92b6b983b283b3a2ba21b3212130a320b296b9a52173b9a195a1ba90a190a970a270974071409510b0a8b1a5703250a1ba8192a082a032a0a190a970a370a270) = box28249_13_gram21_run0 :=
  box28249_13_gram21_run0_eq

def box28249_13_gram21 : Tree 12 := .close 32 0x92b6b983b283b3a2ba21b3212130a320b296b9a52173b9a195a1ba90a190a970a270974071409510b0a8b1a5703250a1ba8192a082a032a0a190a970a370a270
private theorem box28249_13_gram21_checked : box28249_13_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box28249_13_gram21_run (by decide +kernel)

def box28249_13_gram19 : Tree 12 := .split 5 0x703232a0a370a2709740 0 10 (-92914391399028) box28249_13_gram20 box28249_13_gram21
private theorem box28249_13_gram19_checked : box28249_13_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box28249_13_gram19_run box28249_13_gram19_left_eq box28249_13_gram19_right_eq box28249_13_gram20_checked box28249_13_gram21_checked

def box28249_13_gram15 : Tree 12 := .split 2 0x97437320 0 10 (-104898845582937) box28249_13_gram16 box28249_13_gram19
private theorem box28249_13_gram15_checked : box28249_13_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box28249_13_gram15_run box28249_13_gram15_left_eq box28249_13_gram15_right_eq box28249_13_gram16_checked box28249_13_gram19_checked

def box28249_13_gram13 : Tree 12 := .split 1 0xa981 0 7 (108150025088925) box28249_13_gram14 box28249_13_gram15
private theorem box28249_13_gram13_checked : box28249_13_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box28249_13_gram13_run box28249_13_gram13_left_eq box28249_13_gram13_right_eq box28249_13_gram14_checked box28249_13_gram15_checked

def box28249_13_gram5 : Tree 12 := .split 1 0x7032 0 10 (-128867753950755) box28249_13_gram6 box28249_13_gram13
private theorem box28249_13_gram5_checked : box28249_13_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_13_gram5_run box28249_13_gram5_left_eq box28249_13_gram5_right_eq box28249_13_gram6_checked box28249_13_gram13_checked

def box28249_13_gram1 : Tree 12 := .split 0 0x0 0 7 (82138144403877) box28249_13_gram2 box28249_13_gram5
private theorem box28249_13_gram1_checked : box28249_13_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_13_gram1_run box28249_13_gram1_left_eq box28249_13_gram1_right_eq box28249_13_gram2_checked box28249_13_gram5_checked

private def box28249_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram0_right.bind (run row28249Orientation.signs 2 0xa930a430))).map Grid.toRows)
private def box28249_13_gram22_run0 : Option (Grid 12) := box28249_13_gram22_run0Rows.map Grid.ofRows
private theorem box28249_13_gram22_run0_eq : (box28249_13_gram0_right.bind (run row28249Orientation.signs 2 0xa930a430)) = box28249_13_gram22_run0 := by decide +kernel

private theorem box28249_13_gram22_run : box28249_13_gram0_right.bind (run row28249Orientation.signs 2 0xa930a430) = box28249_13_gram22_run0 :=
  box28249_13_gram22_run0_eq

private def box28249_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram22_run0 0 0 0 7 (82138144403877) false).map Grid.toRows)
private def box28249_13_gram22_left : Option (Grid 12) := box28249_13_gram22_leftRows.map Grid.ofRows
private theorem box28249_13_gram22_left_eq : splitChild? row28249Orientation.signs box28249_13_gram22_run0 0 0 0 7 (82138144403877) false = box28249_13_gram22_left := by decide +kernel

private def box28249_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram22_run0 0 0 0 7 (82138144403877) true).map Grid.toRows)
private def box28249_13_gram22_right : Option (Grid 12) := box28249_13_gram22_rightRows.map Grid.ofRows
private theorem box28249_13_gram22_right_eq : splitChild? row28249Orientation.signs box28249_13_gram22_run0 0 0 0 7 (82138144403877) true = box28249_13_gram22_right := by decide +kernel

private def box28249_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram22_left.bind (run row28249Orientation.signs 9 0xb0515091b781714071948793957397407340))).map Grid.toRows)
private def box28249_13_gram23_run0 : Option (Grid 12) := box28249_13_gram23_run0Rows.map Grid.ofRows
private theorem box28249_13_gram23_run0_eq : (box28249_13_gram22_left.bind (run row28249Orientation.signs 9 0xb0515091b781714071948793957397407340)) = box28249_13_gram23_run0 := by decide +kernel

private theorem box28249_13_gram23_run : box28249_13_gram22_left.bind (run row28249Orientation.signs 9 0xb0515091b781714071948793957397407340) = box28249_13_gram23_run0 :=
  box28249_13_gram23_run0_eq

private def box28249_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram23_run0 0 0 0 10 (-32639280870745) false).map Grid.toRows)
private def box28249_13_gram23_left : Option (Grid 12) := box28249_13_gram23_leftRows.map Grid.ofRows
private theorem box28249_13_gram23_left_eq : splitChild? row28249Orientation.signs box28249_13_gram23_run0 0 0 0 10 (-32639280870745) false = box28249_13_gram23_left := by decide +kernel

private def box28249_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram23_run0 0 0 0 10 (-32639280870745) true).map Grid.toRows)
private def box28249_13_gram23_right : Option (Grid 12) := box28249_13_gram23_rightRows.map Grid.ofRows
private theorem box28249_13_gram23_right_eq : splitChild? row28249Orientation.signs box28249_13_gram23_run0 0 0 0 10 (-32639280870745) true = box28249_13_gram23_right := by decide +kernel

private def box28249_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram23_left.bind (run row28249Orientation.signs 5 0x73a8879373a8a340a470))).map Grid.toRows)
private def box28249_13_gram24_run0 : Option (Grid 12) := box28249_13_gram24_run0Rows.map Grid.ofRows
private theorem box28249_13_gram24_run0_eq : (box28249_13_gram23_left.bind (run row28249Orientation.signs 5 0x73a8879373a8a340a470)) = box28249_13_gram24_run0 := by decide +kernel

private theorem box28249_13_gram24_run : box28249_13_gram23_left.bind (run row28249Orientation.signs 5 0x73a8879373a8a340a470) = box28249_13_gram24_run0 :=
  box28249_13_gram24_run0_eq

def box28249_13_gram24 : Tree 12 := .close 5 0x73a8879373a8a340a470
private theorem box28249_13_gram24_checked : box28249_13_gram24.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box28249_13_gram24_run (by decide +kernel)

private def box28249_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram23_right.bind (run row28249Orientation.signs 32 0xb9819831981081b9b1a580a3a391b981ba90a190b97098308130a9b8b7a8b0a8b1a587a380a38741ba90a190b9709840a34084308130b7a8b0a887a380a3a983ba81a190a970a470a340))).map Grid.toRows)
private def box28249_13_gram25_run0 : Option (Grid 12) := box28249_13_gram25_run0Rows.map Grid.ofRows
private theorem box28249_13_gram25_run0_eq : (box28249_13_gram23_right.bind (run row28249Orientation.signs 32 0xb9819831981081b9b1a580a3a391b981ba90a190b97098308130a9b8b7a8b0a8b1a587a380a38741ba90a190b9709840a34084308130b7a8b0a887a380a3a983ba81a190a970a470a340)) = box28249_13_gram25_run0 := by decide +kernel

private def box28249_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram25_run0.bind (run row28249Orientation.signs 5 0xb9819831981081b9b1a5))).map Grid.toRows)
private def box28249_13_gram25_run32 : Option (Grid 12) := box28249_13_gram25_run32Rows.map Grid.ofRows
private theorem box28249_13_gram25_run32_eq : (box28249_13_gram25_run0.bind (run row28249Orientation.signs 5 0xb9819831981081b9b1a5)) = box28249_13_gram25_run32 := by decide +kernel

private theorem box28249_13_gram25_run : box28249_13_gram23_right.bind (run row28249Orientation.signs 37 0xb9819831981081b9b1a580a3a391b981ba90a190b97098308130a9b8b7a8b0a8b1a587a380a38741ba90a190b9709840a34084308130b7a8b0a887a380a3a983ba81a190a970a470a340) = box28249_13_gram25_run32 :=
  run_from_eq row28249Orientation.signs 32 5 0xb9819831981081b9b1a580a3a391b981ba90a190b97098308130a9b8b7a8b0a8b1a587a380a38741ba90a190b9709840a34084308130b7a8b0a887a380a3a983ba81a190a970a470a340 box28249_13_gram25_run0_eq (box28249_13_gram25_run32_eq)

def box28249_13_gram25 : Tree 12 := .close 37 0xb9819831981081b9b1a580a3a391b981ba90a190b97098308130a9b8b7a8b0a8b1a587a380a38741ba90a190b9709840a34084308130b7a8b0a887a380a3a983ba81a190a970a470a340
private theorem box28249_13_gram25_checked : box28249_13_gram25.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box28249_13_gram25_run (by decide +kernel)

def box28249_13_gram23 : Tree 12 := .split 9 0xb0515091b781714071948793957397407340 0 10 (-32639280870745) box28249_13_gram24 box28249_13_gram25
private theorem box28249_13_gram23_checked : box28249_13_gram23.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box28249_13_gram23_run box28249_13_gram23_left_eq box28249_13_gram23_right_eq box28249_13_gram24_checked box28249_13_gram25_checked

private def box28249_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram22_right.bind (run row28249Orientation.signs 3 0x703232709740))).map Grid.toRows)
private def box28249_13_gram26_run0 : Option (Grid 12) := box28249_13_gram26_run0Rows.map Grid.ofRows
private theorem box28249_13_gram26_run0_eq : (box28249_13_gram22_right.bind (run row28249Orientation.signs 3 0x703232709740)) = box28249_13_gram26_run0 := by decide +kernel

private theorem box28249_13_gram26_run : box28249_13_gram22_right.bind (run row28249Orientation.signs 3 0x703232709740) = box28249_13_gram26_run0 :=
  box28249_13_gram26_run0_eq

private def box28249_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram26_run0 0 0 0 10 (-37427570737583) false).map Grid.toRows)
private def box28249_13_gram26_left : Option (Grid 12) := box28249_13_gram26_leftRows.map Grid.ofRows
private theorem box28249_13_gram26_left_eq : splitChild? row28249Orientation.signs box28249_13_gram26_run0 0 0 0 10 (-37427570737583) false = box28249_13_gram26_left := by decide +kernel

private def box28249_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram26_run0 0 0 0 10 (-37427570737583) true).map Grid.toRows)
private def box28249_13_gram26_right : Option (Grid 12) := box28249_13_gram26_rightRows.map Grid.ofRows
private theorem box28249_13_gram26_right_eq : splitChild? row28249Orientation.signs box28249_13_gram26_run0 0 0 0 10 (-37427570737583) true = box28249_13_gram26_right := by decide +kernel

private theorem box28249_13_gram27_run : box28249_13_gram26_left.bind (run row28249Orientation.signs 0 0x0) = box28249_13_gram26_left :=
  run_from_zero row28249Orientation.signs 0 box28249_13_gram26_left

private def box28249_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram26_left 0 0 0 7 (108041045986350) false).map Grid.toRows)
private def box28249_13_gram27_left : Option (Grid 12) := box28249_13_gram27_leftRows.map Grid.ofRows
private theorem box28249_13_gram27_left_eq : splitChild? row28249Orientation.signs box28249_13_gram26_left 0 0 0 7 (108041045986350) false = box28249_13_gram27_left := by decide +kernel

private def box28249_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram26_left 0 0 0 7 (108041045986350) true).map Grid.toRows)
private def box28249_13_gram27_right : Option (Grid 12) := box28249_13_gram27_rightRows.map Grid.ofRows
private theorem box28249_13_gram27_right_eq : splitChild? row28249Orientation.signs box28249_13_gram26_left 0 0 0 7 (108041045986350) true = box28249_13_gram27_right := by decide +kernel

private def box28249_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram27_left.bind (run row28249Orientation.signs 19 0xb0626097879376927632b7817140b0a87394719480a387939273ba81a3709270327097407340))).map Grid.toRows)
private def box28249_13_gram28_run0 : Option (Grid 12) := box28249_13_gram28_run0Rows.map Grid.ofRows
private theorem box28249_13_gram28_run0_eq : (box28249_13_gram27_left.bind (run row28249Orientation.signs 19 0xb0626097879376927632b7817140b0a87394719480a387939273ba81a3709270327097407340)) = box28249_13_gram28_run0 := by decide +kernel

private theorem box28249_13_gram28_run : box28249_13_gram27_left.bind (run row28249Orientation.signs 19 0xb0626097879376927632b7817140b0a87394719480a387939273ba81a3709270327097407340) = box28249_13_gram28_run0 :=
  box28249_13_gram28_run0_eq

private def box28249_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram28_run0 0 0 0 10 (-59178753976351) false).map Grid.toRows)
private def box28249_13_gram28_left : Option (Grid 12) := box28249_13_gram28_leftRows.map Grid.ofRows
private theorem box28249_13_gram28_left_eq : splitChild? row28249Orientation.signs box28249_13_gram28_run0 0 0 0 10 (-59178753976351) false = box28249_13_gram28_left := by decide +kernel

private def box28249_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram28_run0 0 0 0 10 (-59178753976351) true).map Grid.toRows)
private def box28249_13_gram28_right : Option (Grid 12) := box28249_13_gram28_rightRows.map Grid.ofRows
private theorem box28249_13_gram28_right_eq : splitChild? row28249Orientation.signs box28249_13_gram28_run0 0 0 0 10 (-59178753976351) true = box28249_13_gram28_right := by decide +kernel

private def box28249_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram28_left.bind (run row28249Orientation.signs 32 0xb130b3a8b0a8b1a580a3a3b2b3a2b0a2b072ba32b732b32132a0a340b7a8b3a8ba96b296a6b5b9a5b1a565737692a63295a175a187a092a0ba90a490a190b9702140a620951050a9b7a8b0a8639775a380a3a983a2739543769254a1504187a092a0ba90a190b9704270a3409510b7a8b0a880a3a983a27354a150a187a042a032a0ba90a390a190a970a470a270))).map Grid.toRows)
private def box28249_13_gram29_run0 : Option (Grid 12) := box28249_13_gram29_run0Rows.map Grid.ofRows
private theorem box28249_13_gram29_run0_eq : (box28249_13_gram28_left.bind (run row28249Orientation.signs 32 0xb130b3a8b0a8b1a580a3a3b2b3a2b0a2b072ba32b732b32132a0a340b7a8b3a8ba96b296a6b5b9a5b1a565737692a63295a175a187a092a0ba90a490a190b9702140a620951050a9b7a8b0a8639775a380a3a983a2739543769254a1504187a092a0ba90a190b9704270a3409510b7a8b0a880a3a983a27354a150a187a042a032a0ba90a390a190a970a470a270)) = box28249_13_gram29_run0 := by decide +kernel

private def box28249_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram29_run0.bind (run row28249Orientation.signs 32 0xb130b3a8b0a8b1a580a3a3b2b3a2b0a2b072ba32b732b32132a0a340b7a8b3a8ba96b296a6b5b9a5b1a565737692a63295a175a187a092a0ba90a490a190b9702140a620951050a9b7a8b0a86397))).map Grid.toRows)
private def box28249_13_gram29_run32 : Option (Grid 12) := box28249_13_gram29_run32Rows.map Grid.ofRows
private theorem box28249_13_gram29_run32_eq : (box28249_13_gram29_run0.bind (run row28249Orientation.signs 32 0xb130b3a8b0a8b1a580a3a3b2b3a2b0a2b072ba32b732b32132a0a340b7a8b3a8ba96b296a6b5b9a5b1a565737692a63295a175a187a092a0ba90a490a190b9702140a620951050a9b7a8b0a86397)) = box28249_13_gram29_run32 := by decide +kernel

private def box28249_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram29_run32.bind (run row28249Orientation.signs 7 0xb130b3a8b0a8b1a580a3a3b2b3a2))).map Grid.toRows)
private def box28249_13_gram29_run64 : Option (Grid 12) := box28249_13_gram29_run64Rows.map Grid.ofRows
private theorem box28249_13_gram29_run64_eq : (box28249_13_gram29_run32.bind (run row28249Orientation.signs 7 0xb130b3a8b0a8b1a580a3a3b2b3a2)) = box28249_13_gram29_run64 := by decide +kernel

private theorem box28249_13_gram29_run : box28249_13_gram28_left.bind (run row28249Orientation.signs 71 0xb130b3a8b0a8b1a580a3a3b2b3a2b0a2b072ba32b732b32132a0a340b7a8b3a8ba96b296a6b5b9a5b1a565737692a63295a175a187a092a0ba90a490a190b9702140a620951050a9b7a8b0a8639775a380a3a983a2739543769254a1504187a092a0ba90a190b9704270a3409510b7a8b0a880a3a983a27354a150a187a042a032a0ba90a390a190a970a470a270) = box28249_13_gram29_run64 :=
  run_from_eq row28249Orientation.signs 32 39 0xb130b3a8b0a8b1a580a3a3b2b3a2b0a2b072ba32b732b32132a0a340b7a8b3a8ba96b296a6b5b9a5b1a565737692a63295a175a187a092a0ba90a490a190b9702140a620951050a9b7a8b0a8639775a380a3a983a2739543769254a1504187a092a0ba90a190b9704270a3409510b7a8b0a880a3a983a27354a150a187a042a032a0ba90a390a190a970a470a270 box28249_13_gram29_run0_eq (run_from_eq row28249Orientation.signs 32 7 0xb130b3a8b0a8b1a580a3a3b2b3a2b0a2b072ba32b732b32132a0a340b7a8b3a8ba96b296a6b5b9a5b1a565737692a63295a175a187a092a0ba90a490a190b9702140a620951050a9b7a8b0a86397 box28249_13_gram29_run32_eq (box28249_13_gram29_run64_eq))

def box28249_13_gram29 : Tree 12 := .close 71 0xb130b3a8b0a8b1a580a3a3b2b3a2b0a2b072ba32b732b32132a0a340b7a8b3a8ba96b296a6b5b9a5b1a565737692a63295a175a187a092a0ba90a490a190b9702140a620951050a9b7a8b0a8639775a380a3a983a2739543769254a1504187a092a0ba90a190b9704270a3409510b7a8b0a880a3a983a27354a150a187a042a032a0ba90a390a190a970a470a270
private theorem box28249_13_gram29_checked : box28249_13_gram29.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box28249_13_gram29_run (by decide +kernel)

private def box28249_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram28_right.bind (run row28249Orientation.signs 32 0xb084849398b1b091b9a0b4a0ba90b490b970b0a8b1a5b091ba71b7a8b1a5b791b971ba90b796b1a5b9a0ba90a190b970a940b7a8b0a887a380a3ba90a970a470a370))).map Grid.toRows)
private def box28249_13_gram30_run0 : Option (Grid 12) := box28249_13_gram30_run0Rows.map Grid.ofRows
private theorem box28249_13_gram30_run0_eq : (box28249_13_gram28_right.bind (run row28249Orientation.signs 32 0xb084849398b1b091b9a0b4a0ba90b490b970b0a8b1a5b091ba71b7a8b1a5b791b971ba90b796b1a5b9a0ba90a190b970a940b7a8b0a887a380a3ba90a970a470a370)) = box28249_13_gram30_run0 := by decide +kernel

private def box28249_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram30_run0.bind (run row28249Orientation.signs 1 0xb084))).map Grid.toRows)
private def box28249_13_gram30_run32 : Option (Grid 12) := box28249_13_gram30_run32Rows.map Grid.ofRows
private theorem box28249_13_gram30_run32_eq : (box28249_13_gram30_run0.bind (run row28249Orientation.signs 1 0xb084)) = box28249_13_gram30_run32 := by decide +kernel

private theorem box28249_13_gram30_run : box28249_13_gram28_right.bind (run row28249Orientation.signs 33 0xb084849398b1b091b9a0b4a0ba90b490b970b0a8b1a5b091ba71b7a8b1a5b791b971ba90b796b1a5b9a0ba90a190b970a940b7a8b0a887a380a3ba90a970a470a370) = box28249_13_gram30_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0xb084849398b1b091b9a0b4a0ba90b490b970b0a8b1a5b091ba71b7a8b1a5b791b971ba90b796b1a5b9a0ba90a190b970a940b7a8b0a887a380a3ba90a970a470a370 box28249_13_gram30_run0_eq (box28249_13_gram30_run32_eq)

def box28249_13_gram30 : Tree 12 := .close 33 0xb084849398b1b091b9a0b4a0ba90b490b970b0a8b1a5b091ba71b7a8b1a5b791b971ba90b796b1a5b9a0ba90a190b970a940b7a8b0a887a380a3ba90a970a470a370
private theorem box28249_13_gram30_checked : box28249_13_gram30.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box28249_13_gram30_run (by decide +kernel)

def box28249_13_gram28 : Tree 12 := .split 19 0xb0626097879376927632b7817140b0a87394719480a387939273ba81a3709270327097407340 0 10 (-59178753976351) box28249_13_gram29 box28249_13_gram30
private theorem box28249_13_gram28_checked : box28249_13_gram28.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box28249_13_gram28_run box28249_13_gram28_left_eq box28249_13_gram28_right_eq box28249_13_gram29_checked box28249_13_gram30_checked

private def box28249_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram27_right.bind (run row28249Orientation.signs 12 0xb1a575a3ba81a190a97097437032a3703270974071407320))).map Grid.toRows)
private def box28249_13_gram31_run0 : Option (Grid 12) := box28249_13_gram31_run0Rows.map Grid.ofRows
private theorem box28249_13_gram31_run0_eq : (box28249_13_gram27_right.bind (run row28249Orientation.signs 12 0xb1a575a3ba81a190a97097437032a3703270974071407320)) = box28249_13_gram31_run0 := by decide +kernel

private theorem box28249_13_gram31_run : box28249_13_gram27_right.bind (run row28249Orientation.signs 12 0xb1a575a3ba81a190a97097437032a3703270974071407320) = box28249_13_gram31_run0 :=
  box28249_13_gram31_run0_eq

private def box28249_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram31_run0 0 0 0 10 (-59178753976351) false).map Grid.toRows)
private def box28249_13_gram31_left : Option (Grid 12) := box28249_13_gram31_leftRows.map Grid.ofRows
private theorem box28249_13_gram31_left_eq : splitChild? row28249Orientation.signs box28249_13_gram31_run0 0 0 0 10 (-59178753976351) false = box28249_13_gram31_left := by decide +kernel

private def box28249_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_13_gram31_run0 0 0 0 10 (-59178753976351) true).map Grid.toRows)
private def box28249_13_gram31_right : Option (Grid 12) := box28249_13_gram31_rightRows.map Grid.ofRows
private theorem box28249_13_gram31_right_eq : splitChild? row28249Orientation.signs box28249_13_gram31_run0 0 0 0 10 (-59178753976351) true = box28249_13_gram31_right := by decide +kernel

private def box28249_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram31_left.bind (run row28249Orientation.signs 32 0xa3b2b38282b182a0b3a8b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a192a032a0a190a270a940a430a130))).map Grid.toRows)
private def box28249_13_gram32_run0 : Option (Grid 12) := box28249_13_gram32_run0Rows.map Grid.ofRows
private theorem box28249_13_gram32_run0_eq : (box28249_13_gram31_left.bind (run row28249Orientation.signs 32 0xa3b2b38282b182a0b3a8b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a192a032a0a190a270a940a430a130)) = box28249_13_gram32_run0 := by decide +kernel

private def box28249_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram32_run0.bind (run row28249Orientation.signs 1 0xa3b2))).map Grid.toRows)
private def box28249_13_gram32_run32 : Option (Grid 12) := box28249_13_gram32_run32Rows.map Grid.ofRows
private theorem box28249_13_gram32_run32_eq : (box28249_13_gram32_run0.bind (run row28249Orientation.signs 1 0xa3b2)) = box28249_13_gram32_run32 := by decide +kernel

private theorem box28249_13_gram32_run : box28249_13_gram31_left.bind (run row28249Orientation.signs 33 0xa3b2b38282b182a0b3a8b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a192a032a0a190a270a940a430a130) = box28249_13_gram32_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0xa3b2b38282b182a0b3a8b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a192a032a0a190a270a940a430a130 box28249_13_gram32_run0_eq (box28249_13_gram32_run32_eq)

def box28249_13_gram32 : Tree 12 := .close 33 0xa3b2b38282b182a0b3a8b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a192a032a0a190a270a940a430a130
private theorem box28249_13_gram32_checked : box28249_13_gram32.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box28249_13_gram32_run (by decide +kernel)

private def box28249_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram31_right.bind (run row28249Orientation.signs 29 0xb3a2ba82b382ba3282b1b391b981827082a7b296b9a5b1a587a380a3957321737032b9a195a1ba8192a032a0a190a970a370a270a940a430a130))).map Grid.toRows)
private def box28249_13_gram33_run0 : Option (Grid 12) := box28249_13_gram33_run0Rows.map Grid.ofRows
private theorem box28249_13_gram33_run0_eq : (box28249_13_gram31_right.bind (run row28249Orientation.signs 29 0xb3a2ba82b382ba3282b1b391b981827082a7b296b9a5b1a587a380a3957321737032b9a195a1ba8192a032a0a190a970a370a270a940a430a130)) = box28249_13_gram33_run0 := by decide +kernel

private theorem box28249_13_gram33_run : box28249_13_gram31_right.bind (run row28249Orientation.signs 29 0xb3a2ba82b382ba3282b1b391b981827082a7b296b9a5b1a587a380a3957321737032b9a195a1ba8192a032a0a190a970a370a270a940a430a130) = box28249_13_gram33_run0 :=
  box28249_13_gram33_run0_eq

def box28249_13_gram33 : Tree 12 := .close 29 0xb3a2ba82b382ba3282b1b391b981827082a7b296b9a5b1a587a380a3957321737032b9a195a1ba8192a032a0a190a970a370a270a940a430a130
private theorem box28249_13_gram33_checked : box28249_13_gram33.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box28249_13_gram33_run (by decide +kernel)

def box28249_13_gram31 : Tree 12 := .split 12 0xb1a575a3ba81a190a97097437032a3703270974071407320 0 10 (-59178753976351) box28249_13_gram32 box28249_13_gram33
private theorem box28249_13_gram31_checked : box28249_13_gram31.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box28249_13_gram31_run box28249_13_gram31_left_eq box28249_13_gram31_right_eq box28249_13_gram32_checked box28249_13_gram33_checked

def box28249_13_gram27 : Tree 12 := .split 0 0x0 0 7 (108041045986350) box28249_13_gram28 box28249_13_gram31
private theorem box28249_13_gram27_checked : box28249_13_gram27.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box28249_13_gram27_run box28249_13_gram27_left_eq box28249_13_gram27_right_eq box28249_13_gram28_checked box28249_13_gram31_checked

private def box28249_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_13_gram26_right.bind (run row28249Orientation.signs 21 0x98b1b98198408130b1a58493b9a0ba90a190a9409840a4308430b0a880a3a073ba81a190a970a470a370))).map Grid.toRows)
private def box28249_13_gram34_run0 : Option (Grid 12) := box28249_13_gram34_run0Rows.map Grid.ofRows
private theorem box28249_13_gram34_run0_eq : (box28249_13_gram26_right.bind (run row28249Orientation.signs 21 0x98b1b98198408130b1a58493b9a0ba90a190a9409840a4308430b0a880a3a073ba81a190a970a470a370)) = box28249_13_gram34_run0 := by decide +kernel

private theorem box28249_13_gram34_run : box28249_13_gram26_right.bind (run row28249Orientation.signs 21 0x98b1b98198408130b1a58493b9a0ba90a190a9409840a4308430b0a880a3a073ba81a190a970a470a370) = box28249_13_gram34_run0 :=
  box28249_13_gram34_run0_eq

def box28249_13_gram34 : Tree 12 := .close 21 0x98b1b98198408130b1a58493b9a0ba90a190a9409840a4308430b0a880a3a073ba81a190a970a470a370
private theorem box28249_13_gram34_checked : box28249_13_gram34.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box28249_13_gram34_run (by decide +kernel)

def box28249_13_gram26 : Tree 12 := .split 3 0x703232709740 0 10 (-37427570737583) box28249_13_gram27 box28249_13_gram34
private theorem box28249_13_gram26_checked : box28249_13_gram26.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box28249_13_gram26_run box28249_13_gram26_left_eq box28249_13_gram26_right_eq box28249_13_gram27_checked box28249_13_gram34_checked

def box28249_13_gram22 : Tree 12 := .split 2 0xa930a430 0 7 (82138144403877) box28249_13_gram23 box28249_13_gram26
private theorem box28249_13_gram22_checked : box28249_13_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_13_gram22_run box28249_13_gram22_left_eq box28249_13_gram22_right_eq box28249_13_gram23_checked box28249_13_gram26_checked

def box28249_13_gram0 : Tree 12 := .split 5 0x6390a083904395318230 0 10 (-80929937215118) box28249_13_gram1 box28249_13_gram22
private theorem box28249_13_gram0_checked : box28249_13_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_13_start = true :=
  Tree.checkToFrom_split_eq box28249_13_gram0_run box28249_13_gram0_left_eq box28249_13_gram0_right_eq box28249_13_gram1_checked box28249_13_gram22_checked

def box28249_13 : CoherenceTree 12 := .box box28249_13_gram0

theorem box28249_13_checked : box28249_13.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box28249_13_gram0)
    box28249_13_start_eq box28249_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
