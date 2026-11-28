module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram805_left.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8a385a28591a4718387a1a371a94181a991a4a194a94191a882a5a28591a4a981))).map Grid.toRows)
private def box17503_8_gram806_run0 : Option (Grid 11) := box17503_8_gram806_run0Rows.map Grid.ofRows
private theorem box17503_8_gram806_run0_eq : (box17503_8_gram805_left.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8a385a28591a4718387a1a371a94181a991a4a194a94191a882a5a28591a4a981)) = box17503_8_gram806_run0 := by decide +kernel

private def box17503_8_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram806_run0.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8a385a28591a4718387a1a371a94181a9))).map Grid.toRows)
private def box17503_8_gram806_run8 : Option (Grid 11) := box17503_8_gram806_run8Rows.map Grid.ofRows
private theorem box17503_8_gram806_run8_eq : (box17503_8_gram806_run0.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8a385a28591a4718387a1a371a94181a9)) = box17503_8_gram806_run8 := by decide +kernel

private def box17503_8_gram806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram806_run8.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8))).map Grid.toRows)
private def box17503_8_gram806_run16 : Option (Grid 11) := box17503_8_gram806_run16Rows.map Grid.ofRows
private theorem box17503_8_gram806_run16_eq : (box17503_8_gram806_run8.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8)) = box17503_8_gram806_run16 := by decide +kernel

private def box17503_8_gram806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram806_run16.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a3))).map Grid.toRows)
private def box17503_8_gram806_run24 : Option (Grid 11) := box17503_8_gram806_run24Rows.map Grid.ofRows
private theorem box17503_8_gram806_run24_eq : (box17503_8_gram806_run16.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a3)) = box17503_8_gram806_run24 := by decide +kernel

private def box17503_8_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram806_run24.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a37190318031))).map Grid.toRows)
private def box17503_8_gram806_run32 : Option (Grid 11) := box17503_8_gram806_run32Rows.map Grid.ofRows
private theorem box17503_8_gram806_run32_eq : (box17503_8_gram806_run24.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a37190318031)) = box17503_8_gram806_run32 := by decide +kernel

private def box17503_8_gram806_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram806_run32.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a1))).map Grid.toRows)
private def box17503_8_gram806_run40 : Option (Grid 11) := box17503_8_gram806_run40Rows.map Grid.ofRows
private theorem box17503_8_gram806_run40_eq : (box17503_8_gram806_run32.bind (run row17503Orientation.signs 8 0x6194648086716194648040a186719271a098a38587a1)) = box17503_8_gram806_run40 := by decide +kernel

private def box17503_8_gram806_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram806_run40.bind (run row17503Orientation.signs 3 0x619464808671))).map Grid.toRows)
private def box17503_8_gram806_run48 : Option (Grid 11) := box17503_8_gram806_run48Rows.map Grid.ofRows
private theorem box17503_8_gram806_run48_eq : (box17503_8_gram806_run40.bind (run row17503Orientation.signs 3 0x619464808671)) = box17503_8_gram806_run48 := by decide +kernel

private theorem box17503_8_gram806_run : box17503_8_gram805_left.bind (run row17503Orientation.signs 51 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8a385a28591a4718387a1a371a94181a991a4a194a94191a882a5a28591a4a981) = box17503_8_gram806_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8a385a28591a4718387a1a371a94181a991a4a194a94191a882a5a28591a4a981 box17503_8_gram806_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8a385a28591a4718387a1a371a94181a9 box17503_8_gram806_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8 box17503_8_gram806_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a3 box17503_8_gram806_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a37190318031 box17503_8_gram806_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x6194648086716194648040a186719271a098a38587a1 box17503_8_gram806_run40_eq (box17503_8_gram806_run48_eq))))))

private def box17503_8_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram806_run48 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram806_left : Option (Grid 11) := box17503_8_gram806_leftRows.map Grid.ofRows
private theorem box17503_8_gram806_left_eq : splitChild? row17503Orientation.signs box17503_8_gram806_run48 0 0 8 10 (-172840822932960) false = box17503_8_gram806_left := by decide +kernel

private def box17503_8_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram806_run48 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram806_right : Option (Grid 11) := box17503_8_gram806_rightRows.map Grid.ofRows
private theorem box17503_8_gram806_right_eq : splitChild? row17503Orientation.signs box17503_8_gram806_run48 0 0 8 10 (-172840822932960) true = box17503_8_gram806_right := by decide +kernel

private def box17503_8_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram806_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_8_gram807_run0 : Option (Grid 11) := box17503_8_gram807_run0Rows.map Grid.ofRows
private theorem box17503_8_gram807_run0_eq : (box17503_8_gram806_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_8_gram807_run0 := by decide +kernel

private theorem box17503_8_gram807_run : box17503_8_gram806_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_8_gram807_run0 :=
  box17503_8_gram807_run0_eq

def box17503_8_gram807 : Tree 11 := .close 1 0xa081
private theorem box17503_8_gram807_checked : box17503_8_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram806_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram807_run (by decide +kernel)

private def box17503_8_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram806_right.bind (run row17503Orientation.signs 8 0x80a5a085506260816571869061305098619460849062605240a165716371648050a85198a0986194608495a3504340a143919031648075a893a853a8a0988671))).map Grid.toRows)
private def box17503_8_gram808_run0 : Option (Grid 11) := box17503_8_gram808_run0Rows.map Grid.ofRows
private theorem box17503_8_gram808_run0_eq : (box17503_8_gram806_right.bind (run row17503Orientation.signs 8 0x80a5a085506260816571869061305098619460849062605240a165716371648050a85198a0986194608495a3504340a143919031648075a893a853a8a0988671)) = box17503_8_gram808_run0 := by decide +kernel

private def box17503_8_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram808_run0.bind (run row17503Orientation.signs 8 0x80a5a085506260816571869061305098619460849062605240a165716371648050a85198a0986194608495a3504340a1))).map Grid.toRows)
private def box17503_8_gram808_run8 : Option (Grid 11) := box17503_8_gram808_run8Rows.map Grid.ofRows
private theorem box17503_8_gram808_run8_eq : (box17503_8_gram808_run0.bind (run row17503Orientation.signs 8 0x80a5a085506260816571869061305098619460849062605240a165716371648050a85198a0986194608495a3504340a1)) = box17503_8_gram808_run8 := by decide +kernel

private def box17503_8_gram808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram808_run8.bind (run row17503Orientation.signs 8 0x80a5a085506260816571869061305098619460849062605240a1657163716480))).map Grid.toRows)
private def box17503_8_gram808_run16 : Option (Grid 11) := box17503_8_gram808_run16Rows.map Grid.ofRows
private theorem box17503_8_gram808_run16_eq : (box17503_8_gram808_run8.bind (run row17503Orientation.signs 8 0x80a5a085506260816571869061305098619460849062605240a1657163716480)) = box17503_8_gram808_run16 := by decide +kernel

private def box17503_8_gram808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram808_run16.bind (run row17503Orientation.signs 8 0x80a5a085506260816571869061305098))).map Grid.toRows)
private def box17503_8_gram808_run24 : Option (Grid 11) := box17503_8_gram808_run24Rows.map Grid.ofRows
private theorem box17503_8_gram808_run24_eq : (box17503_8_gram808_run16.bind (run row17503Orientation.signs 8 0x80a5a085506260816571869061305098)) = box17503_8_gram808_run24 := by decide +kernel

private theorem box17503_8_gram808_run : box17503_8_gram806_right.bind (run row17503Orientation.signs 32 0x80a5a085506260816571869061305098619460849062605240a165716371648050a85198a0986194608495a3504340a143919031648075a893a853a8a0988671) = box17503_8_gram808_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x80a5a085506260816571869061305098619460849062605240a165716371648050a85198a0986194608495a3504340a143919031648075a893a853a8a0988671 box17503_8_gram808_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x80a5a085506260816571869061305098619460849062605240a165716371648050a85198a0986194608495a3504340a1 box17503_8_gram808_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x80a5a085506260816571869061305098619460849062605240a1657163716480 box17503_8_gram808_run16_eq (box17503_8_gram808_run24_eq)))

def box17503_8_gram808 : Tree 11 := .close 32 0x80a5a085506260816571869061305098619460849062605240a165716371648050a85198a0986194608495a3504340a143919031648075a893a853a8a0988671
private theorem box17503_8_gram808_checked : box17503_8_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram806_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram808_run (by decide +kernel)

def box17503_8_gram806 : Tree 11 := .split 51 0x6194648086716194648040a186719271a098a38587a154a1849197819381a081a3719031803184a981a961a953a8519891a4619495a392a371839381a371a94164a981a953a8a385a28591a4718387a1a371a94181a991a4a194a94191a882a5a28591a4a981 8 10 (-172840822932960) box17503_8_gram807 box17503_8_gram808
theorem box17503_8_gram806_checked : box17503_8_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram805_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram806_run box17503_8_gram806_left_eq box17503_8_gram806_right_eq box17503_8_gram807_checked box17503_8_gram808_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
