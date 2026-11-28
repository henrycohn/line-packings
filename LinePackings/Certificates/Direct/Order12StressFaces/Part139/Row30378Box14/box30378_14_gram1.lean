module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box14.Bounds

/-! # Gram checks for row 30378 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_gram0_left.bind (run row30378Orientation.signs 14 0x605297ba87a97598659896b798a7ba975093978398a7908770839873))).map Grid.toRows)
private def box30378_14_gram1_run0 : Option (Grid 12) := box30378_14_gram1_run0Rows.map Grid.ofRows
private theorem box30378_14_gram1_run0_eq : (box30378_14_gram0_left.bind (run row30378Orientation.signs 14 0x605297ba87a97598659896b798a7ba975093978398a7908770839873)) = box30378_14_gram1_run0 := by decide +kernel

private theorem box30378_14_gram1_run : box30378_14_gram0_left.bind (run row30378Orientation.signs 14 0x605297ba87a97598659896b798a7ba975093978398a7908770839873) = box30378_14_gram1_run0 :=
  box30378_14_gram1_run0_eq

private def box30378_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_14_gram1_run0 0 0 7 8 (104376167582881) false).map Grid.toRows)
private def box30378_14_gram1_left : Option (Grid 12) := box30378_14_gram1_leftRows.map Grid.ofRows
private theorem box30378_14_gram1_left_eq : splitChild? row30378Orientation.signs box30378_14_gram1_run0 0 0 7 8 (104376167582881) false = box30378_14_gram1_left := by decide +kernel

private def box30378_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_14_gram1_run0 0 0 7 8 (104376167582881) true).map Grid.toRows)
private def box30378_14_gram1_right : Option (Grid 12) := box30378_14_gram1_rightRows.map Grid.ofRows
private theorem box30378_14_gram1_right_eq : splitChild? row30378Orientation.signs box30378_14_gram1_run0 0 0 7 8 (104376167582881) true = box30378_14_gram1_right := by decide +kernel

private def box30378_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_gram1_left.bind (run row30378Orientation.signs 5 0x73a8a39898a797839873))).map Grid.toRows)
private def box30378_14_gram2_run0 : Option (Grid 12) := box30378_14_gram2_run0Rows.map Grid.ofRows
private theorem box30378_14_gram2_run0_eq : (box30378_14_gram1_left.bind (run row30378Orientation.signs 5 0x73a8a39898a797839873)) = box30378_14_gram2_run0 := by decide +kernel

private theorem box30378_14_gram2_run : box30378_14_gram1_left.bind (run row30378Orientation.signs 5 0x73a8a39898a797839873) = box30378_14_gram2_run0 :=
  box30378_14_gram2_run0_eq

def box30378_14_gram2 : Tree 12 := .close 5 0x73a8a39898a797839873
private theorem box30378_14_gram2_checked : box30378_14_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box30378_14_gram2_run (by decide +kernel)

private def box30378_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_gram1_right.bind (run row30378Orientation.signs 32 0xa3b953b8b3a763a7908680936082a3b9b3a7908680936082a3b9b3a7908680936082a3b9b3a790868093a69790869873a073608297ba96baa3b9b7a995b875b87098a9b7a6b796b798a7b3a7ba97a697978396bab7a9b3a9a9b798a7a697a38797839873))).map Grid.toRows)
private def box30378_14_gram3_run0 : Option (Grid 12) := box30378_14_gram3_run0Rows.map Grid.ofRows
private theorem box30378_14_gram3_run0_eq : (box30378_14_gram1_right.bind (run row30378Orientation.signs 32 0xa3b953b8b3a763a7908680936082a3b9b3a7908680936082a3b9b3a7908680936082a3b9b3a790868093a69790869873a073608297ba96baa3b9b7a995b875b87098a9b7a6b796b798a7b3a7ba97a697978396bab7a9b3a9a9b798a7a697a38797839873)) = box30378_14_gram3_run0 := by decide +kernel

private def box30378_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_gram3_run0.bind (run row30378Orientation.signs 18 0xa3b953b8b3a763a7908680936082a3b9b3a7908680936082a3b9b3a7908680936082a3b9))).map Grid.toRows)
private def box30378_14_gram3_run32 : Option (Grid 12) := box30378_14_gram3_run32Rows.map Grid.ofRows
private theorem box30378_14_gram3_run32_eq : (box30378_14_gram3_run0.bind (run row30378Orientation.signs 18 0xa3b953b8b3a763a7908680936082a3b9b3a7908680936082a3b9b3a7908680936082a3b9)) = box30378_14_gram3_run32 := by decide +kernel

private theorem box30378_14_gram3_run : box30378_14_gram1_right.bind (run row30378Orientation.signs 50 0xa3b953b8b3a763a7908680936082a3b9b3a7908680936082a3b9b3a7908680936082a3b9b3a790868093a69790869873a073608297ba96baa3b9b7a995b875b87098a9b7a6b796b798a7b3a7ba97a697978396bab7a9b3a9a9b798a7a697a38797839873) = box30378_14_gram3_run32 :=
  run_from_eq row30378Orientation.signs 32 18 0xa3b953b8b3a763a7908680936082a3b9b3a7908680936082a3b9b3a7908680936082a3b9b3a790868093a69790869873a073608297ba96baa3b9b7a995b875b87098a9b7a6b796b798a7b3a7ba97a697978396bab7a9b3a9a9b798a7a697a38797839873 box30378_14_gram3_run0_eq (box30378_14_gram3_run32_eq)

private def box30378_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_14_gram3_run32 0 0 7 11 (42279170170261) false).map Grid.toRows)
private def box30378_14_gram3_left : Option (Grid 12) := box30378_14_gram3_leftRows.map Grid.ofRows
private theorem box30378_14_gram3_left_eq : splitChild? row30378Orientation.signs box30378_14_gram3_run32 0 0 7 11 (42279170170261) false = box30378_14_gram3_left := by decide +kernel

private def box30378_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_14_gram3_run32 0 0 7 11 (42279170170261) true).map Grid.toRows)
private def box30378_14_gram3_right : Option (Grid 12) := box30378_14_gram3_rightRows.map Grid.ofRows
private theorem box30378_14_gram3_right_eq : splitChild? row30378Orientation.signs box30378_14_gram3_run32 0 0 7 11 (42279170170261) true = box30378_14_gram3_right := by decide +kernel

private def box30378_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_gram3_left.bind (run row30378Orientation.signs 32 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086b276b0767295b09380935093978398737592605296809280923097ba65a953b898b796b795b7b3a7ba97a697a597928690868093509398737562605297ba96baa3b9b3a953b87098a9b796b795b765b7b3a7ba97a697908672b550939783b280328032609230a3b9b3a975b853b8a9b798b7a6b796b795b7b3a7b076b0938093))).map Grid.toRows)
private def box30378_14_gram4_run0 : Option (Grid 12) := box30378_14_gram4_run0Rows.map Grid.ofRows
private theorem box30378_14_gram4_run0_eq : (box30378_14_gram3_left.bind (run row30378Orientation.signs 32 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086b276b0767295b09380935093978398737592605296809280923097ba65a953b898b796b795b7b3a7ba97a697a597928690868093509398737562605297ba96baa3b9b3a953b87098a9b796b795b765b7b3a7ba97a697908672b550939783b280328032609230a3b9b3a975b853b8a9b798b7a6b796b795b7b3a7b076b0938093)) = box30378_14_gram4_run0 := by decide +kernel

private def box30378_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_gram4_run0.bind (run row30378Orientation.signs 32 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086b276b0767295b09380935093978398737592605296809280923097ba65a953b898b796b795b7b3a7ba97a697a597928690868093509398737562605297ba96ba))).map Grid.toRows)
private def box30378_14_gram4_run32 : Option (Grid 12) := box30378_14_gram4_run32Rows.map Grid.ofRows
private theorem box30378_14_gram4_run32_eq : (box30378_14_gram4_run0.bind (run row30378Orientation.signs 32 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086b276b0767295b09380935093978398737592605296809280923097ba65a953b898b796b795b7b3a7ba97a697a597928690868093509398737562605297ba96ba)) = box30378_14_gram4_run32 := by decide +kernel

private def box30378_14_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_gram4_run32.bind (run row30378Orientation.signs 32 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086))).map Grid.toRows)
private def box30378_14_gram4_run64 : Option (Grid 12) := box30378_14_gram4_run64Rows.map Grid.ofRows
private theorem box30378_14_gram4_run64_eq : (box30378_14_gram4_run32.bind (run row30378Orientation.signs 32 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086)) = box30378_14_gram4_run64 := by decide +kernel

private def box30378_14_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_gram4_run64.bind (run row30378Orientation.signs 1 0x70b9))).map Grid.toRows)
private def box30378_14_gram4_run96 : Option (Grid 12) := box30378_14_gram4_run96Rows.map Grid.ofRows
private theorem box30378_14_gram4_run96_eq : (box30378_14_gram4_run64.bind (run row30378Orientation.signs 1 0x70b9)) = box30378_14_gram4_run96 := by decide +kernel

private theorem box30378_14_gram4_run : box30378_14_gram3_left.bind (run row30378Orientation.signs 97 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086b276b0767295b09380935093978398737592605296809280923097ba65a953b898b796b795b7b3a7ba97a697a597928690868093509398737562605297ba96baa3b9b3a953b87098a9b796b795b765b7b3a7ba97a697908672b550939783b280328032609230a3b9b3a975b853b8a9b798b7a6b796b795b7b3a7b076b0938093) = box30378_14_gram4_run96 :=
  run_from_eq row30378Orientation.signs 32 65 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086b276b0767295b09380935093978398737592605296809280923097ba65a953b898b796b795b7b3a7ba97a697a597928690868093509398737562605297ba96baa3b9b3a953b87098a9b796b795b765b7b3a7ba97a697908672b550939783b280328032609230a3b9b3a975b853b8a9b798b7a6b796b795b7b3a7b076b0938093 box30378_14_gram4_run0_eq (run_from_eq row30378Orientation.signs 32 33 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086b276b0767295b09380935093978398737592605296809280923097ba65a953b898b796b795b7b3a7ba97a697a597928690868093509398737562605297ba96ba box30378_14_gram4_run32_eq (run_from_eq row30378Orientation.signs 32 1 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086 box30378_14_gram4_run64_eq (box30378_14_gram4_run96_eq)))

def box30378_14_gram4 : Tree 12 := .close 97 0x70b9b097b0879087807370527295927575927082928050b8b07682b57295b275927580935093706375926052b280928065a998b796b795b763a7a697a59792869086b276b0767295b09380935093978398737592605296809280923097ba65a953b898b796b795b7b3a7ba97a697a597928690868093509398737562605297ba96baa3b9b3a953b87098a9b796b795b765b7b3a7ba97a697908672b550939783b280328032609230a3b9b3a975b853b8a9b798b7a6b796b795b7b3a7b076b0938093
private theorem box30378_14_gram4_checked : box30378_14_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box30378_14_gram4_run (by decide +kernel)

private def box30378_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_14_gram3_right.bind (run row30378Orientation.signs 12 0x652065ba65a960a9a9b7a6b796b7ba97a5975093a0636082))).map Grid.toRows)
private def box30378_14_gram5_run0 : Option (Grid 12) := box30378_14_gram5_run0Rows.map Grid.ofRows
private theorem box30378_14_gram5_run0_eq : (box30378_14_gram3_right.bind (run row30378Orientation.signs 12 0x652065ba65a960a9a9b7a6b796b7ba97a5975093a0636082)) = box30378_14_gram5_run0 := by decide +kernel

private theorem box30378_14_gram5_run : box30378_14_gram3_right.bind (run row30378Orientation.signs 12 0x652065ba65a960a9a9b7a6b796b7ba97a5975093a0636082) = box30378_14_gram5_run0 :=
  box30378_14_gram5_run0_eq

def box30378_14_gram5 : Tree 12 := .close 12 0x652065ba65a960a9a9b7a6b796b7ba97a5975093a0636082
private theorem box30378_14_gram5_checked : box30378_14_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box30378_14_gram5_run (by decide +kernel)

def box30378_14_gram3 : Tree 12 := .split 50 0xa3b953b8b3a763a7908680936082a3b9b3a7908680936082a3b9b3a7908680936082a3b9b3a790868093a69790869873a073608297ba96baa3b9b7a995b875b87098a9b7a6b796b798a7b3a7ba97a697978396bab7a9b3a9a9b798a7a697a38797839873 7 11 (42279170170261) box30378_14_gram4 box30378_14_gram5
private theorem box30378_14_gram3_checked : box30378_14_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30378_14_gram3_run box30378_14_gram3_left_eq box30378_14_gram3_right_eq box30378_14_gram4_checked box30378_14_gram5_checked

def box30378_14_gram1 : Tree 12 := .split 14 0x605297ba87a97598659896b798a7ba975093978398a7908770839873 7 8 (104376167582881) box30378_14_gram2 box30378_14_gram3
theorem box30378_14_gram1_checked : box30378_14_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_14_gram1_run box30378_14_gram1_left_eq box30378_14_gram1_right_eq box30378_14_gram2_checked box30378_14_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
