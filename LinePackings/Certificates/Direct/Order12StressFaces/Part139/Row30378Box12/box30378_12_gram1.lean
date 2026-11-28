module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box12.Bounds

/-! # Gram checks for row 30378 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram0_left.bind (run row30378Orientation.signs 4 0x908687a998a79873))).map Grid.toRows)
private def box30378_12_gram1_run0 : Option (Grid 12) := box30378_12_gram1_run0Rows.map Grid.ofRows
private theorem box30378_12_gram1_run0_eq : (box30378_12_gram0_left.bind (run row30378Orientation.signs 4 0x908687a998a79873)) = box30378_12_gram1_run0 := by decide +kernel

private theorem box30378_12_gram1_run : box30378_12_gram0_left.bind (run row30378Orientation.signs 4 0x908687a998a79873) = box30378_12_gram1_run0 :=
  box30378_12_gram1_run0_eq

private def box30378_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram1_run0 0 0 7 8 (95649570481151) false).map Grid.toRows)
private def box30378_12_gram1_left : Option (Grid 12) := box30378_12_gram1_leftRows.map Grid.ofRows
private theorem box30378_12_gram1_left_eq : splitChild? row30378Orientation.signs box30378_12_gram1_run0 0 0 7 8 (95649570481151) false = box30378_12_gram1_left := by decide +kernel

private def box30378_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram1_run0 0 0 7 8 (95649570481151) true).map Grid.toRows)
private def box30378_12_gram1_right : Option (Grid 12) := box30378_12_gram1_rightRows.map Grid.ofRows
private theorem box30378_12_gram1_right_eq : splitChild? row30378Orientation.signs box30378_12_gram1_run0 0 0 7 8 (95649570481151) true = box30378_12_gram1_right := by decide +kernel

private def box30378_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram1_left.bind (run row30378Orientation.signs 3 0x83a9a3879873))).map Grid.toRows)
private def box30378_12_gram2_run0 : Option (Grid 12) := box30378_12_gram2_run0Rows.map Grid.ofRows
private theorem box30378_12_gram2_run0_eq : (box30378_12_gram1_left.bind (run row30378Orientation.signs 3 0x83a9a3879873)) = box30378_12_gram2_run0 := by decide +kernel

private theorem box30378_12_gram2_run : box30378_12_gram1_left.bind (run row30378Orientation.signs 3 0x83a9a3879873) = box30378_12_gram2_run0 :=
  box30378_12_gram2_run0_eq

def box30378_12_gram2 : Tree 12 := .close 3 0x83a9a3879873
private theorem box30378_12_gram2_checked : box30378_12_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box30378_12_gram2_run (by decide +kernel)

private def box30378_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram1_right.bind (run row30378Orientation.signs 4 0xa073759863a7a387))).map Grid.toRows)
private def box30378_12_gram3_run0 : Option (Grid 12) := box30378_12_gram3_run0Rows.map Grid.ofRows
private theorem box30378_12_gram3_run0_eq : (box30378_12_gram1_right.bind (run row30378Orientation.signs 4 0xa073759863a7a387)) = box30378_12_gram3_run0 := by decide +kernel

private theorem box30378_12_gram3_run : box30378_12_gram1_right.bind (run row30378Orientation.signs 4 0xa073759863a7a387) = box30378_12_gram3_run0 :=
  box30378_12_gram3_run0_eq

private def box30378_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram3_run0 0 0 7 11 (48262354558019) false).map Grid.toRows)
private def box30378_12_gram3_left : Option (Grid 12) := box30378_12_gram3_leftRows.map Grid.ofRows
private theorem box30378_12_gram3_left_eq : splitChild? row30378Orientation.signs box30378_12_gram3_run0 0 0 7 11 (48262354558019) false = box30378_12_gram3_left := by decide +kernel

private def box30378_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram3_run0 0 0 7 11 (48262354558019) true).map Grid.toRows)
private def box30378_12_gram3_right : Option (Grid 12) := box30378_12_gram3_rightRows.map Grid.ofRows
private theorem box30378_12_gram3_right_eq : splitChild? row30378Orientation.signs box30378_12_gram3_run0 0 0 7 11 (48262354558019) true = box30378_12_gram3_right := by decide +kernel

private def box30378_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram3_left.bind (run row30378Orientation.signs 4 0x98b7a6b7b3a775b6))).map Grid.toRows)
private def box30378_12_gram4_run0 : Option (Grid 12) := box30378_12_gram4_run0Rows.map Grid.ofRows
private theorem box30378_12_gram4_run0_eq : (box30378_12_gram3_left.bind (run row30378Orientation.signs 4 0x98b7a6b7b3a775b6)) = box30378_12_gram4_run0 := by decide +kernel

private theorem box30378_12_gram4_run : box30378_12_gram3_left.bind (run row30378Orientation.signs 4 0x98b7a6b7b3a775b6) = box30378_12_gram4_run0 :=
  box30378_12_gram4_run0_eq

private def box30378_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram4_run0 0 0 7 8 (111114896549470) false).map Grid.toRows)
private def box30378_12_gram4_left : Option (Grid 12) := box30378_12_gram4_leftRows.map Grid.ofRows
private theorem box30378_12_gram4_left_eq : splitChild? row30378Orientation.signs box30378_12_gram4_run0 0 0 7 8 (111114896549470) false = box30378_12_gram4_left := by decide +kernel

private def box30378_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram4_run0 0 0 7 8 (111114896549470) true).map Grid.toRows)
private def box30378_12_gram4_right : Option (Grid 12) := box30378_12_gram4_rightRows.map Grid.ofRows
private theorem box30378_12_gram4_right_eq : splitChild? row30378Orientation.signs box30378_12_gram4_run0 0 0 7 8 (111114896549470) true = box30378_12_gram4_right := by decide +kernel

private def box30378_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram4_left.bind (run row30378Orientation.signs 32 0x907390535072705250b8b0877286b07682b5b275b265809350939873706365727562605295b765b763877286908672b55093978397ba95b875b853b8709898b796b7b3a763a7a697ba87b387a38797839873))).map Grid.toRows)
private def box30378_12_gram5_run0 : Option (Grid 12) := box30378_12_gram5_run0Rows.map Grid.ofRows
private theorem box30378_12_gram5_run0_eq : (box30378_12_gram4_left.bind (run row30378Orientation.signs 32 0x907390535072705250b8b0877286b07682b5b275b265809350939873706365727562605295b765b763877286908672b55093978397ba95b875b853b8709898b796b7b3a763a7a697ba87b387a38797839873)) = box30378_12_gram5_run0 := by decide +kernel

private def box30378_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram5_run0.bind (run row30378Orientation.signs 9 0x907390535072705250b8b0877286b07682b5))).map Grid.toRows)
private def box30378_12_gram5_run32 : Option (Grid 12) := box30378_12_gram5_run32Rows.map Grid.ofRows
private theorem box30378_12_gram5_run32_eq : (box30378_12_gram5_run0.bind (run row30378Orientation.signs 9 0x907390535072705250b8b0877286b07682b5)) = box30378_12_gram5_run32 := by decide +kernel

private theorem box30378_12_gram5_run : box30378_12_gram4_left.bind (run row30378Orientation.signs 41 0x907390535072705250b8b0877286b07682b5b275b265809350939873706365727562605295b765b763877286908672b55093978397ba95b875b853b8709898b796b7b3a763a7a697ba87b387a38797839873) = box30378_12_gram5_run32 :=
  run_from_eq row30378Orientation.signs 32 9 0x907390535072705250b8b0877286b07682b5b275b265809350939873706365727562605295b765b763877286908672b55093978397ba95b875b853b8709898b796b7b3a763a7a697ba87b387a38797839873 box30378_12_gram5_run0_eq (box30378_12_gram5_run32_eq)

def box30378_12_gram5 : Tree 12 := .close 41 0x907390535072705250b8b0877286b07682b5b275b265809350939873706365727562605295b765b763877286908672b55093978397ba95b875b853b8709898b796b7b3a763a7a697ba87b387a38797839873
private theorem box30378_12_gram5_checked : box30378_12_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box30378_12_gram5_run (by decide +kernel)

private def box30378_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram4_right.bind (run row30378Orientation.signs 30 0xa063a0b1a1b063a7a6975093605296ba9086b0765093a063705398b796b795b765b763a7a697a597b093a093509397ba75b853b8b3a7ba87b387a387))).map Grid.toRows)
private def box30378_12_gram6_run0 : Option (Grid 12) := box30378_12_gram6_run0Rows.map Grid.ofRows
private theorem box30378_12_gram6_run0_eq : (box30378_12_gram4_right.bind (run row30378Orientation.signs 30 0xa063a0b1a1b063a7a6975093605296ba9086b0765093a063705398b796b795b765b763a7a697a597b093a093509397ba75b853b8b3a7ba87b387a387)) = box30378_12_gram6_run0 := by decide +kernel

private theorem box30378_12_gram6_run : box30378_12_gram4_right.bind (run row30378Orientation.signs 30 0xa063a0b1a1b063a7a6975093605296ba9086b0765093a063705398b796b795b765b763a7a697a597b093a093509397ba75b853b8b3a7ba87b387a387) = box30378_12_gram6_run0 :=
  box30378_12_gram6_run0_eq

private def box30378_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram6_run0 0 0 7 11 (37425258021238) false).map Grid.toRows)
private def box30378_12_gram6_left : Option (Grid 12) := box30378_12_gram6_leftRows.map Grid.ofRows
private theorem box30378_12_gram6_left_eq : splitChild? row30378Orientation.signs box30378_12_gram6_run0 0 0 7 11 (37425258021238) false = box30378_12_gram6_left := by decide +kernel

private def box30378_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_12_gram6_run0 0 0 7 11 (37425258021238) true).map Grid.toRows)
private def box30378_12_gram6_right : Option (Grid 12) := box30378_12_gram6_rightRows.map Grid.ofRows
private theorem box30378_12_gram6_right_eq : splitChild? row30378Orientation.signs box30378_12_gram6_run0 0 0 7 11 (37425258021238) true = box30378_12_gram6_right := by decide +kernel

private def box30378_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram6_left.bind (run row30378Orientation.signs 32 0xb097b08790878073705270ba50b8a096b07672b5756260529680b28070b8a9b796b7b276b07672b580935093a0636052b28095b765b7b0879086b27672b5b09350939783807370639853605297ba75b853b8709898b7a6b796b765b763b7b3a7ba87b387))).map Grid.toRows)
private def box30378_12_gram7_run0 : Option (Grid 12) := box30378_12_gram7_run0Rows.map Grid.ofRows
private theorem box30378_12_gram7_run0_eq : (box30378_12_gram6_left.bind (run row30378Orientation.signs 32 0xb097b08790878073705270ba50b8a096b07672b5756260529680b28070b8a9b796b7b276b07672b580935093a0636052b28095b765b7b0879086b27672b5b09350939783807370639853605297ba75b853b8709898b7a6b796b765b763b7b3a7ba87b387)) = box30378_12_gram7_run0 := by decide +kernel

private def box30378_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram7_run0.bind (run row30378Orientation.signs 18 0xb097b08790878073705270ba50b8a096b07672b5756260529680b28070b8a9b796b7b276))).map Grid.toRows)
private def box30378_12_gram7_run32 : Option (Grid 12) := box30378_12_gram7_run32Rows.map Grid.ofRows
private theorem box30378_12_gram7_run32_eq : (box30378_12_gram7_run0.bind (run row30378Orientation.signs 18 0xb097b08790878073705270ba50b8a096b07672b5756260529680b28070b8a9b796b7b276)) = box30378_12_gram7_run32 := by decide +kernel

private theorem box30378_12_gram7_run : box30378_12_gram6_left.bind (run row30378Orientation.signs 50 0xb097b08790878073705270ba50b8a096b07672b5756260529680b28070b8a9b796b7b276b07672b580935093a0636052b28095b765b7b0879086b27672b5b09350939783807370639853605297ba75b853b8709898b7a6b796b765b763b7b3a7ba87b387) = box30378_12_gram7_run32 :=
  run_from_eq row30378Orientation.signs 32 18 0xb097b08790878073705270ba50b8a096b07672b5756260529680b28070b8a9b796b7b276b07672b580935093a0636052b28095b765b7b0879086b27672b5b09350939783807370639853605297ba75b853b8709898b7a6b796b765b763b7b3a7ba87b387 box30378_12_gram7_run0_eq (box30378_12_gram7_run32_eq)

def box30378_12_gram7 : Tree 12 := .close 50 0xb097b08790878073705270ba50b8a096b07672b5756260529680b28070b8a9b796b7b276b07672b580935093a0636052b28095b765b7b0879086b27672b5b09350939783807370639853605297ba75b853b8709898b7a6b796b765b763b7b3a7ba87b387
private theorem box30378_12_gram7_checked : box30378_12_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box30378_12_gram7_run (by decide +kernel)

private def box30378_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram6_right.bind (run row30378Orientation.signs 25 0x70b670a6a096b0767095b09350939053705350626052652065ba65a960a975b853b8a9b7a6b796b795b7b3a7ba87b38775b6))).map Grid.toRows)
private def box30378_12_gram8_run0 : Option (Grid 12) := box30378_12_gram8_run0Rows.map Grid.ofRows
private theorem box30378_12_gram8_run0_eq : (box30378_12_gram6_right.bind (run row30378Orientation.signs 25 0x70b670a6a096b0767095b09350939053705350626052652065ba65a960a975b853b8a9b7a6b796b795b7b3a7ba87b38775b6)) = box30378_12_gram8_run0 := by decide +kernel

private theorem box30378_12_gram8_run : box30378_12_gram6_right.bind (run row30378Orientation.signs 25 0x70b670a6a096b0767095b09350939053705350626052652065ba65a960a975b853b8a9b7a6b796b795b7b3a7ba87b38775b6) = box30378_12_gram8_run0 :=
  box30378_12_gram8_run0_eq

def box30378_12_gram8 : Tree 12 := .close 25 0x70b670a6a096b0767095b09350939053705350626052652065ba65a960a975b853b8a9b7a6b796b795b7b3a7ba87b38775b6
private theorem box30378_12_gram8_checked : box30378_12_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box30378_12_gram8_run (by decide +kernel)

def box30378_12_gram6 : Tree 12 := .split 30 0xa063a0b1a1b063a7a6975093605296ba9086b0765093a063705398b796b795b765b763a7a697a597b093a093509397ba75b853b8b3a7ba87b387a387 7 11 (37425258021238) box30378_12_gram7 box30378_12_gram8
private theorem box30378_12_gram6_checked : box30378_12_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box30378_12_gram6_run box30378_12_gram6_left_eq box30378_12_gram6_right_eq box30378_12_gram7_checked box30378_12_gram8_checked

def box30378_12_gram4 : Tree 12 := .split 4 0x98b7a6b7b3a775b6 7 8 (111114896549470) box30378_12_gram5 box30378_12_gram6
private theorem box30378_12_gram4_checked : box30378_12_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box30378_12_gram4_run box30378_12_gram4_left_eq box30378_12_gram4_right_eq box30378_12_gram5_checked box30378_12_gram6_checked

private def box30378_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_12_gram3_right.bind (run row30378Orientation.signs 23 0x6052652065ba65a960a9a5b8a6b796b7ba97a0869086a09350939873a06397baa3b9b7a9a9b7a6b796b7b3a7ba97))).map Grid.toRows)
private def box30378_12_gram9_run0 : Option (Grid 12) := box30378_12_gram9_run0Rows.map Grid.ofRows
private theorem box30378_12_gram9_run0_eq : (box30378_12_gram3_right.bind (run row30378Orientation.signs 23 0x6052652065ba65a960a9a5b8a6b796b7ba97a0869086a09350939873a06397baa3b9b7a9a9b7a6b796b7b3a7ba97)) = box30378_12_gram9_run0 := by decide +kernel

private theorem box30378_12_gram9_run : box30378_12_gram3_right.bind (run row30378Orientation.signs 23 0x6052652065ba65a960a9a5b8a6b796b7ba97a0869086a09350939873a06397baa3b9b7a9a9b7a6b796b7b3a7ba97) = box30378_12_gram9_run0 :=
  box30378_12_gram9_run0_eq

def box30378_12_gram9 : Tree 12 := .close 23 0x6052652065ba65a960a9a5b8a6b796b7ba97a0869086a09350939873a06397baa3b9b7a9a9b7a6b796b7b3a7ba97
private theorem box30378_12_gram9_checked : box30378_12_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box30378_12_gram9_run (by decide +kernel)

def box30378_12_gram3 : Tree 12 := .split 4 0xa073759863a7a387 7 11 (48262354558019) box30378_12_gram4 box30378_12_gram9
private theorem box30378_12_gram3_checked : box30378_12_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30378_12_gram3_run box30378_12_gram3_left_eq box30378_12_gram3_right_eq box30378_12_gram4_checked box30378_12_gram9_checked

def box30378_12_gram1 : Tree 12 := .split 4 0x908687a998a79873 7 8 (95649570481151) box30378_12_gram2 box30378_12_gram3
theorem box30378_12_gram1_checked : box30378_12_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_12_gram1_run box30378_12_gram1_left_eq box30378_12_gram1_right_eq box30378_12_gram2_checked box30378_12_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
