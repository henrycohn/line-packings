module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box13.Bounds

/-! # Gram checks for row 30378 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram0_left.bind (run row30378Orientation.signs 11 0x9086608260525093908787a97598659898a770839873))).map Grid.toRows)
private def box30378_13_gram1_run0 : Option (Grid 12) := box30378_13_gram1_run0Rows.map Grid.ofRows
private theorem box30378_13_gram1_run0_eq : (box30378_13_gram0_left.bind (run row30378Orientation.signs 11 0x9086608260525093908787a97598659898a770839873)) = box30378_13_gram1_run0 := by decide +kernel

private theorem box30378_13_gram1_run : box30378_13_gram0_left.bind (run row30378Orientation.signs 11 0x9086608260525093908787a97598659898a770839873) = box30378_13_gram1_run0 :=
  box30378_13_gram1_run0_eq

private def box30378_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_13_gram1_run0 0 0 7 8 (98804604414686) false).map Grid.toRows)
private def box30378_13_gram1_left : Option (Grid 12) := box30378_13_gram1_leftRows.map Grid.ofRows
private theorem box30378_13_gram1_left_eq : splitChild? row30378Orientation.signs box30378_13_gram1_run0 0 0 7 8 (98804604414686) false = box30378_13_gram1_left := by decide +kernel

private def box30378_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_13_gram1_run0 0 0 7 8 (98804604414686) true).map Grid.toRows)
private def box30378_13_gram1_right : Option (Grid 12) := box30378_13_gram1_rightRows.map Grid.ofRows
private theorem box30378_13_gram1_right_eq : splitChild? row30378Orientation.signs box30378_13_gram1_run0 0 0 7 8 (98804604414686) true = box30378_13_gram1_right := by decide +kernel

private def box30378_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram1_left.bind (run row30378Orientation.signs 3 0x83a9a3879873))).map Grid.toRows)
private def box30378_13_gram2_run0 : Option (Grid 12) := box30378_13_gram2_run0Rows.map Grid.ofRows
private theorem box30378_13_gram2_run0_eq : (box30378_13_gram1_left.bind (run row30378Orientation.signs 3 0x83a9a3879873)) = box30378_13_gram2_run0 := by decide +kernel

private theorem box30378_13_gram2_run : box30378_13_gram1_left.bind (run row30378Orientation.signs 3 0x83a9a3879873) = box30378_13_gram2_run0 :=
  box30378_13_gram2_run0_eq

def box30378_13_gram2 : Tree 12 := .close 3 0x83a9a3879873
private theorem box30378_13_gram2_checked : box30378_13_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box30378_13_gram2_run (by decide +kernel)

private def box30378_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram1_right.bind (run row30378Orientation.signs 6 0x509353b8a073b3a9b3a7a387))).map Grid.toRows)
private def box30378_13_gram3_run0 : Option (Grid 12) := box30378_13_gram3_run0Rows.map Grid.ofRows
private theorem box30378_13_gram3_run0_eq : (box30378_13_gram1_right.bind (run row30378Orientation.signs 6 0x509353b8a073b3a9b3a7a387)) = box30378_13_gram3_run0 := by decide +kernel

private theorem box30378_13_gram3_run : box30378_13_gram1_right.bind (run row30378Orientation.signs 6 0x509353b8a073b3a9b3a7a387) = box30378_13_gram3_run0 :=
  box30378_13_gram3_run0_eq

private def box30378_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_13_gram3_run0 0 0 7 11 (46514590666386) false).map Grid.toRows)
private def box30378_13_gram3_left : Option (Grid 12) := box30378_13_gram3_leftRows.map Grid.ofRows
private theorem box30378_13_gram3_left_eq : splitChild? row30378Orientation.signs box30378_13_gram3_run0 0 0 7 11 (46514590666386) false = box30378_13_gram3_left := by decide +kernel

private def box30378_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_13_gram3_run0 0 0 7 11 (46514590666386) true).map Grid.toRows)
private def box30378_13_gram3_right : Option (Grid 12) := box30378_13_gram3_rightRows.map Grid.ofRows
private theorem box30378_13_gram3_right_eq : splitChild? row30378Orientation.signs box30378_13_gram3_run0 0 0 7 11 (46514590666386) true = box30378_13_gram3_right := by decide +kernel

private def box30378_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram3_left.bind (run row30378Orientation.signs 16 0x97ba96ba53b898b795b7b3a7ba97a69797ba96baba97978375b898b7a6b775b6))).map Grid.toRows)
private def box30378_13_gram4_run0 : Option (Grid 12) := box30378_13_gram4_run0Rows.map Grid.ofRows
private theorem box30378_13_gram4_run0_eq : (box30378_13_gram3_left.bind (run row30378Orientation.signs 16 0x97ba96ba53b898b795b7b3a7ba97a69797ba96baba97978375b898b7a6b775b6)) = box30378_13_gram4_run0 := by decide +kernel

private theorem box30378_13_gram4_run : box30378_13_gram3_left.bind (run row30378Orientation.signs 16 0x97ba96ba53b898b795b7b3a7ba97a69797ba96baba97978375b898b7a6b775b6) = box30378_13_gram4_run0 :=
  box30378_13_gram4_run0_eq

private def box30378_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_13_gram4_run0 0 0 7 8 (111749073497217) false).map Grid.toRows)
private def box30378_13_gram4_left : Option (Grid 12) := box30378_13_gram4_leftRows.map Grid.ofRows
private theorem box30378_13_gram4_left_eq : splitChild? row30378Orientation.signs box30378_13_gram4_run0 0 0 7 8 (111749073497217) false = box30378_13_gram4_left := by decide +kernel

private def box30378_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_13_gram4_run0 0 0 7 8 (111749073497217) true).map Grid.toRows)
private def box30378_13_gram4_right : Option (Grid 12) := box30378_13_gram4_rightRows.map Grid.ofRows
private theorem box30378_13_gram4_right_eq : splitChild? row30378Orientation.signs box30378_13_gram4_run0 0 0 7 8 (111749073497217) true = box30378_13_gram4_right := by decide +kernel

private def box30378_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram4_left.bind (run row30378Orientation.signs 32 0x105350727562705253b850b8b087728672b5509370636052b3a995b875b853b865987098a9b798b796b7b3a763a7a697ba87b387a387b276b07672b5509397839873))).map Grid.toRows)
private def box30378_13_gram5_run0 : Option (Grid 12) := box30378_13_gram5_run0Rows.map Grid.ofRows
private theorem box30378_13_gram5_run0_eq : (box30378_13_gram4_left.bind (run row30378Orientation.signs 32 0x105350727562705253b850b8b087728672b5509370636052b3a995b875b853b865987098a9b798b796b7b3a763a7a697ba87b387a387b276b07672b5509397839873)) = box30378_13_gram5_run0 := by decide +kernel

private def box30378_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram5_run0.bind (run row30378Orientation.signs 1 0x1053))).map Grid.toRows)
private def box30378_13_gram5_run32 : Option (Grid 12) := box30378_13_gram5_run32Rows.map Grid.ofRows
private theorem box30378_13_gram5_run32_eq : (box30378_13_gram5_run0.bind (run row30378Orientation.signs 1 0x1053)) = box30378_13_gram5_run32 := by decide +kernel

private theorem box30378_13_gram5_run : box30378_13_gram4_left.bind (run row30378Orientation.signs 33 0x105350727562705253b850b8b087728672b5509370636052b3a995b875b853b865987098a9b798b796b7b3a763a7a697ba87b387a387b276b07672b5509397839873) = box30378_13_gram5_run32 :=
  run_from_eq row30378Orientation.signs 32 1 0x105350727562705253b850b8b087728672b5509370636052b3a995b875b853b865987098a9b798b796b7b3a763a7a697ba87b387a387b276b07672b5509397839873 box30378_13_gram5_run0_eq (box30378_13_gram5_run32_eq)

def box30378_13_gram5 : Tree 12 := .close 33 0x105350727562705253b850b8b087728672b5509370636052b3a995b875b853b865987098a9b798b796b7b3a763a7a697ba87b387a387b276b07672b5509397839873
private theorem box30378_13_gram5_checked : box30378_13_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box30378_13_gram5_run (by decide +kernel)

private def box30378_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram4_right.bind (run row30378Orientation.signs 26 0x32a832609086a27672b58093605298b796b765b763a790865093a07397ba75b853b87098a9b796b7b3a7a597ba87b387a3879783))).map Grid.toRows)
private def box30378_13_gram6_run0 : Option (Grid 12) := box30378_13_gram6_run0Rows.map Grid.ofRows
private theorem box30378_13_gram6_run0_eq : (box30378_13_gram4_right.bind (run row30378Orientation.signs 26 0x32a832609086a27672b58093605298b796b765b763a790865093a07397ba75b853b87098a9b796b7b3a7a597ba87b387a3879783)) = box30378_13_gram6_run0 := by decide +kernel

private theorem box30378_13_gram6_run : box30378_13_gram4_right.bind (run row30378Orientation.signs 26 0x32a832609086a27672b58093605298b796b765b763a790865093a07397ba75b853b87098a9b796b7b3a7a597ba87b387a3879783) = box30378_13_gram6_run0 :=
  box30378_13_gram6_run0_eq

private def box30378_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_13_gram6_run0 0 0 7 11 (37098441384357) false).map Grid.toRows)
private def box30378_13_gram6_left : Option (Grid 12) := box30378_13_gram6_leftRows.map Grid.ofRows
private theorem box30378_13_gram6_left_eq : splitChild? row30378Orientation.signs box30378_13_gram6_run0 0 0 7 11 (37098441384357) false = box30378_13_gram6_left := by decide +kernel

private def box30378_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_13_gram6_run0 0 0 7 11 (37098441384357) true).map Grid.toRows)
private def box30378_13_gram6_right : Option (Grid 12) := box30378_13_gram6_rightRows.map Grid.ofRows
private theorem box30378_13_gram6_right_eq : splitChild? row30378Orientation.signs box30378_13_gram6_run0 0 0 7 11 (37098441384357) true = box30378_13_gram6_right := by decide +kernel

private def box30378_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram6_left.bind (run row30378Orientation.signs 32 0xb72070bab0a9a9b7a0b790b7a096b076b27570939783a073907370637592605270b8a9b798b796b795b765b79086b276b07672959275b0935093978360529280923097ba75b853b832a8709898b795b765b7a297ba87b3879286908680939230))).map Grid.toRows)
private def box30378_13_gram7_run0 : Option (Grid 12) := box30378_13_gram7_run0Rows.map Grid.ofRows
private theorem box30378_13_gram7_run0_eq : (box30378_13_gram6_left.bind (run row30378Orientation.signs 32 0xb72070bab0a9a9b7a0b790b7a096b076b27570939783a073907370637592605270b8a9b798b796b795b765b79086b276b07672959275b0935093978360529280923097ba75b853b832a8709898b795b765b7a297ba87b3879286908680939230)) = box30378_13_gram7_run0 := by decide +kernel

private def box30378_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram7_run0.bind (run row30378Orientation.signs 16 0xb72070bab0a9a9b7a0b790b7a096b076b27570939783a0739073706375926052))).map Grid.toRows)
private def box30378_13_gram7_run32 : Option (Grid 12) := box30378_13_gram7_run32Rows.map Grid.ofRows
private theorem box30378_13_gram7_run32_eq : (box30378_13_gram7_run0.bind (run row30378Orientation.signs 16 0xb72070bab0a9a9b7a0b790b7a096b076b27570939783a0739073706375926052)) = box30378_13_gram7_run32 := by decide +kernel

private theorem box30378_13_gram7_run : box30378_13_gram6_left.bind (run row30378Orientation.signs 48 0xb72070bab0a9a9b7a0b790b7a096b076b27570939783a073907370637592605270b8a9b798b796b795b765b79086b276b07672959275b0935093978360529280923097ba75b853b832a8709898b795b765b7a297ba87b3879286908680939230) = box30378_13_gram7_run32 :=
  run_from_eq row30378Orientation.signs 32 16 0xb72070bab0a9a9b7a0b790b7a096b076b27570939783a073907370637592605270b8a9b798b796b795b765b79086b276b07672959275b0935093978360529280923097ba75b853b832a8709898b795b765b7a297ba87b3879286908680939230 box30378_13_gram7_run0_eq (box30378_13_gram7_run32_eq)

def box30378_13_gram7 : Tree 12 := .close 48 0xb72070bab0a9a9b7a0b790b7a096b076b27570939783a073907370637592605270b8a9b798b796b795b765b79086b276b07672959275b0935093978360529280923097ba75b853b832a8709898b795b765b7a297ba87b3879286908680939230
private theorem box30378_13_gram7_checked : box30378_13_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box30378_13_gram7_run (by decide +kernel)

private def box30378_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram6_right.bind (run row30378Orientation.signs 13 0x6052652065ba65a960a9a9b7a6b796b7ba87908680935093a063))).map Grid.toRows)
private def box30378_13_gram8_run0 : Option (Grid 12) := box30378_13_gram8_run0Rows.map Grid.ofRows
private theorem box30378_13_gram8_run0_eq : (box30378_13_gram6_right.bind (run row30378Orientation.signs 13 0x6052652065ba65a960a9a9b7a6b796b7ba87908680935093a063)) = box30378_13_gram8_run0 := by decide +kernel

private theorem box30378_13_gram8_run : box30378_13_gram6_right.bind (run row30378Orientation.signs 13 0x6052652065ba65a960a9a9b7a6b796b7ba87908680935093a063) = box30378_13_gram8_run0 :=
  box30378_13_gram8_run0_eq

def box30378_13_gram8 : Tree 12 := .close 13 0x6052652065ba65a960a9a9b7a6b796b7ba87908680935093a063
private theorem box30378_13_gram8_checked : box30378_13_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box30378_13_gram8_run (by decide +kernel)

def box30378_13_gram6 : Tree 12 := .split 26 0x32a832609086a27672b58093605298b796b765b763a790865093a07397ba75b853b87098a9b796b7b3a7a597ba87b387a3879783 7 11 (37098441384357) box30378_13_gram7 box30378_13_gram8
private theorem box30378_13_gram6_checked : box30378_13_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box30378_13_gram6_run box30378_13_gram6_left_eq box30378_13_gram6_right_eq box30378_13_gram7_checked box30378_13_gram8_checked

def box30378_13_gram4 : Tree 12 := .split 16 0x97ba96ba53b898b795b7b3a7ba97a69797ba96baba97978375b898b7a6b775b6 7 8 (111749073497217) box30378_13_gram5 box30378_13_gram6
private theorem box30378_13_gram4_checked : box30378_13_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box30378_13_gram4_run box30378_13_gram4_left_eq box30378_13_gram4_right_eq box30378_13_gram5_checked box30378_13_gram6_checked

private def box30378_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_13_gram3_right.bind (run row30378Orientation.signs 20 0x60a9a6b796b7ba97a69790a6a086a093605297ba65baa3b9b7a965a9a5b8a9b7a6b796b7b3a7ba97))).map Grid.toRows)
private def box30378_13_gram9_run0 : Option (Grid 12) := box30378_13_gram9_run0Rows.map Grid.ofRows
private theorem box30378_13_gram9_run0_eq : (box30378_13_gram3_right.bind (run row30378Orientation.signs 20 0x60a9a6b796b7ba97a69790a6a086a093605297ba65baa3b9b7a965a9a5b8a9b7a6b796b7b3a7ba97)) = box30378_13_gram9_run0 := by decide +kernel

private theorem box30378_13_gram9_run : box30378_13_gram3_right.bind (run row30378Orientation.signs 20 0x60a9a6b796b7ba97a69790a6a086a093605297ba65baa3b9b7a965a9a5b8a9b7a6b796b7b3a7ba97) = box30378_13_gram9_run0 :=
  box30378_13_gram9_run0_eq

def box30378_13_gram9 : Tree 12 := .close 20 0x60a9a6b796b7ba97a69790a6a086a093605297ba65baa3b9b7a965a9a5b8a9b7a6b796b7b3a7ba97
private theorem box30378_13_gram9_checked : box30378_13_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box30378_13_gram9_run (by decide +kernel)

def box30378_13_gram3 : Tree 12 := .split 6 0x509353b8a073b3a9b3a7a387 7 11 (46514590666386) box30378_13_gram4 box30378_13_gram9
private theorem box30378_13_gram3_checked : box30378_13_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30378_13_gram3_run box30378_13_gram3_left_eq box30378_13_gram3_right_eq box30378_13_gram4_checked box30378_13_gram9_checked

def box30378_13_gram1 : Tree 12 := .split 11 0x9086608260525093908787a97598659898a770839873 7 8 (98804604414686) box30378_13_gram2 box30378_13_gram3
theorem box30378_13_gram1_checked : box30378_13_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_13_gram1_run box30378_13_gram1_left_eq box30378_13_gram1_right_eq box30378_13_gram2_checked box30378_13_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
