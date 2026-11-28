module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram757_left.bind (run row17503Orientation.signs 8 0x54a1a371519891a451a4619495a371839381a37184a964a981a953a8718387a1a371a94181a9a38591a4a194a94191a8))).map Grid.toRows)
private def box17503_7_gram758_run0 : Option (Grid 11) := box17503_7_gram758_run0Rows.map Grid.ofRows
private theorem box17503_7_gram758_run0_eq : (box17503_7_gram757_left.bind (run row17503Orientation.signs 8 0x54a1a371519891a451a4619495a371839381a37184a964a981a953a8718387a1a371a94181a9a38591a4a194a94191a8)) = box17503_7_gram758_run0 := by decide +kernel

private def box17503_7_gram758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram758_run0.bind (run row17503Orientation.signs 8 0x54a1a371519891a451a4619495a371839381a37184a964a981a953a8718387a1))).map Grid.toRows)
private def box17503_7_gram758_run8 : Option (Grid 11) := box17503_7_gram758_run8Rows.map Grid.ofRows
private theorem box17503_7_gram758_run8_eq : (box17503_7_gram758_run0.bind (run row17503Orientation.signs 8 0x54a1a371519891a451a4619495a371839381a37184a964a981a953a8718387a1)) = box17503_7_gram758_run8 := by decide +kernel

private def box17503_7_gram758_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram758_run8.bind (run row17503Orientation.signs 8 0x54a1a371519891a451a4619495a37183))).map Grid.toRows)
private def box17503_7_gram758_run16 : Option (Grid 11) := box17503_7_gram758_run16Rows.map Grid.ofRows
private theorem box17503_7_gram758_run16_eq : (box17503_7_gram758_run8.bind (run row17503Orientation.signs 8 0x54a1a371519891a451a4619495a37183)) = box17503_7_gram758_run16 := by decide +kernel

private theorem box17503_7_gram758_run : box17503_7_gram757_left.bind (run row17503Orientation.signs 24 0x54a1a371519891a451a4619495a371839381a37184a964a981a953a8718387a1a371a94181a9a38591a4a194a94191a8) = box17503_7_gram758_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x54a1a371519891a451a4619495a371839381a37184a964a981a953a8718387a1a371a94181a9a38591a4a194a94191a8 box17503_7_gram758_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x54a1a371519891a451a4619495a371839381a37184a964a981a953a8718387a1 box17503_7_gram758_run8_eq (box17503_7_gram758_run16_eq))

private def box17503_7_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram758_run16 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram758_left : Option (Grid 11) := box17503_7_gram758_leftRows.map Grid.ofRows
private theorem box17503_7_gram758_left_eq : splitChild? row17503Orientation.signs box17503_7_gram758_run16 0 0 8 10 (-172313925735363) false = box17503_7_gram758_left := by decide +kernel

private def box17503_7_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram758_run16 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram758_right : Option (Grid 11) := box17503_7_gram758_rightRows.map Grid.ofRows
private theorem box17503_7_gram758_right_eq : splitChild? row17503Orientation.signs box17503_7_gram758_run16 0 0 8 10 (-172313925735363) true = box17503_7_gram758_right := by decide +kernel

private def box17503_7_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram758_left.bind (run row17503Orientation.signs 1 0xa981))).map Grid.toRows)
private def box17503_7_gram759_run0 : Option (Grid 11) := box17503_7_gram759_run0Rows.map Grid.ofRows
private theorem box17503_7_gram759_run0_eq : (box17503_7_gram758_left.bind (run row17503Orientation.signs 1 0xa981)) = box17503_7_gram759_run0 := by decide +kernel

private theorem box17503_7_gram759_run : box17503_7_gram758_left.bind (run row17503Orientation.signs 1 0xa981) = box17503_7_gram759_run0 :=
  box17503_7_gram759_run0_eq

def box17503_7_gram759 : Tree 11 := .close 1 0xa981
private theorem box17503_7_gram759_checked : box17503_7_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram758_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram759_run (by decide +kernel)

private def box17503_7_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram758_right.bind (run row17503Orientation.signs 5 0x53a882a5a385a2859031))).map Grid.toRows)
private def box17503_7_gram760_run0 : Option (Grid 11) := box17503_7_gram760_run0Rows.map Grid.ofRows
private theorem box17503_7_gram760_run0_eq : (box17503_7_gram758_right.bind (run row17503Orientation.signs 5 0x53a882a5a385a2859031)) = box17503_7_gram760_run0 := by decide +kernel

private theorem box17503_7_gram760_run : box17503_7_gram758_right.bind (run row17503Orientation.signs 5 0x53a882a5a385a2859031) = box17503_7_gram760_run0 :=
  box17503_7_gram760_run0_eq

private def box17503_7_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram760_run0 0 0 1 8 (123743006400065) false).map Grid.toRows)
private def box17503_7_gram760_left : Option (Grid 11) := box17503_7_gram760_leftRows.map Grid.ofRows
private theorem box17503_7_gram760_left_eq : splitChild? row17503Orientation.signs box17503_7_gram760_run0 0 0 1 8 (123743006400065) false = box17503_7_gram760_left := by decide +kernel

private def box17503_7_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram760_run0 0 0 1 8 (123743006400065) true).map Grid.toRows)
private def box17503_7_gram760_right : Option (Grid 11) := box17503_7_gram760_rightRows.map Grid.ofRows
private theorem box17503_7_gram760_right_eq : splitChild? row17503Orientation.signs box17503_7_gram760_run0 0 0 1 8 (123743006400065) true = box17503_7_gram760_right := by decide +kernel

private def box17503_7_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram760_left.bind (run row17503Orientation.signs 8 0x82909280824084204296906260524281425192316480218050a85198a098608454a35043849143919381a0819081408186718031))).map Grid.toRows)
private def box17503_7_gram761_run0 : Option (Grid 11) := box17503_7_gram761_run0Rows.map Grid.ofRows
private theorem box17503_7_gram761_run0_eq : (box17503_7_gram760_left.bind (run row17503Orientation.signs 8 0x82909280824084204296906260524281425192316480218050a85198a098608454a35043849143919381a0819081408186718031)) = box17503_7_gram761_run0 := by decide +kernel

private def box17503_7_gram761_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram761_run0.bind (run row17503Orientation.signs 8 0x82909280824084204296906260524281425192316480218050a85198a098608454a35043))).map Grid.toRows)
private def box17503_7_gram761_run8 : Option (Grid 11) := box17503_7_gram761_run8Rows.map Grid.ofRows
private theorem box17503_7_gram761_run8_eq : (box17503_7_gram761_run0.bind (run row17503Orientation.signs 8 0x82909280824084204296906260524281425192316480218050a85198a098608454a35043)) = box17503_7_gram761_run8 := by decide +kernel

private def box17503_7_gram761_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram761_run8.bind (run row17503Orientation.signs 8 0x8290928082408420429690626052428142519231))).map Grid.toRows)
private def box17503_7_gram761_run16 : Option (Grid 11) := box17503_7_gram761_run16Rows.map Grid.ofRows
private theorem box17503_7_gram761_run16_eq : (box17503_7_gram761_run8.bind (run row17503Orientation.signs 8 0x8290928082408420429690626052428142519231)) = box17503_7_gram761_run16 := by decide +kernel

private def box17503_7_gram761_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram761_run16.bind (run row17503Orientation.signs 2 0x82909280))).map Grid.toRows)
private def box17503_7_gram761_run24 : Option (Grid 11) := box17503_7_gram761_run24Rows.map Grid.ofRows
private theorem box17503_7_gram761_run24_eq : (box17503_7_gram761_run16.bind (run row17503Orientation.signs 2 0x82909280)) = box17503_7_gram761_run24 := by decide +kernel

private theorem box17503_7_gram761_run : box17503_7_gram760_left.bind (run row17503Orientation.signs 26 0x82909280824084204296906260524281425192316480218050a85198a098608454a35043849143919381a0819081408186718031) = box17503_7_gram761_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x82909280824084204296906260524281425192316480218050a85198a098608454a35043849143919381a0819081408186718031 box17503_7_gram761_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x82909280824084204296906260524281425192316480218050a85198a098608454a35043 box17503_7_gram761_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8290928082408420429690626052428142519231 box17503_7_gram761_run16_eq (box17503_7_gram761_run24_eq)))

def box17503_7_gram761 : Tree 11 := .close 26 0x82909280824084204296906260524281425192316480218050a85198a098608454a35043849143919381a0819081408186718031
private theorem box17503_7_gram761_checked : box17503_7_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram760_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram761_run (by decide +kernel)

private def box17503_7_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram760_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_7_gram762_run0 : Option (Grid 11) := box17503_7_gram762_run0Rows.map Grid.ofRows
private theorem box17503_7_gram762_run0_eq : (box17503_7_gram760_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_7_gram762_run0 := by decide +kernel

private theorem box17503_7_gram762_run : box17503_7_gram760_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_7_gram762_run0 :=
  box17503_7_gram762_run0_eq

def box17503_7_gram762 : Tree 11 := .close 1 0x91a8
private theorem box17503_7_gram762_checked : box17503_7_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram760_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram762_run (by decide +kernel)

def box17503_7_gram760 : Tree 11 := .split 5 0x53a882a5a385a2859031 1 8 (123743006400065) box17503_7_gram761 box17503_7_gram762
private theorem box17503_7_gram760_checked : box17503_7_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram758_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram760_run box17503_7_gram760_left_eq box17503_7_gram760_right_eq box17503_7_gram761_checked box17503_7_gram762_checked

def box17503_7_gram758 : Tree 11 := .split 24 0x54a1a371519891a451a4619495a371839381a37184a964a981a953a8718387a1a371a94181a9a38591a4a194a94191a8 8 10 (-172313925735363) box17503_7_gram759 box17503_7_gram760
theorem box17503_7_gram758_checked : box17503_7_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram757_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram758_run box17503_7_gram758_left_eq box17503_7_gram758_right_eq box17503_7_gram759_checked box17503_7_gram760_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
