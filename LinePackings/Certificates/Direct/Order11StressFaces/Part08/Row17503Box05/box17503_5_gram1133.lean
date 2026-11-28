module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1095_right.bind (run row17503Orientation.signs 7 0x91a4a94191a4a94191a8a371a031))).map Grid.toRows)
private def box17503_5_gram1133_run0 : Option (Grid 11) := box17503_5_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1133_run0_eq : (box17503_5_gram1095_right.bind (run row17503Orientation.signs 7 0x91a4a94191a4a94191a8a371a031)) = box17503_5_gram1133_run0 := by decide +kernel

private theorem box17503_5_gram1133_run : box17503_5_gram1095_right.bind (run row17503Orientation.signs 7 0x91a4a94191a4a94191a8a371a031) = box17503_5_gram1133_run0 :=
  box17503_5_gram1133_run0_eq

private def box17503_5_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1133_run0 0 0 8 10 (-69117883029707) false).map Grid.toRows)
private def box17503_5_gram1133_left : Option (Grid 11) := box17503_5_gram1133_leftRows.map Grid.ofRows
private theorem box17503_5_gram1133_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1133_run0 0 0 8 10 (-69117883029707) false = box17503_5_gram1133_left := by decide +kernel

private def box17503_5_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1133_run0 0 0 8 10 (-69117883029707) true).map Grid.toRows)
private def box17503_5_gram1133_right : Option (Grid 11) := box17503_5_gram1133_rightRows.map Grid.ofRows
private theorem box17503_5_gram1133_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1133_run0 0 0 8 10 (-69117883029707) true = box17503_5_gram1133_right := by decide +kernel

private def box17503_5_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1133_left.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4a94191a8a98591a495a893a8519895a39381a941a31053a891a891a4a981a081))).map Grid.toRows)
private def box17503_5_gram1134_run0 : Option (Grid 11) := box17503_5_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1134_run0_eq : (box17503_5_gram1133_left.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4a94191a8a98591a495a893a8519895a39381a941a31053a891a891a4a981a081)) = box17503_5_gram1134_run0 := by decide +kernel

private def box17503_5_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1134_run0.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4a94191a8a98591a495a893a8519895a3))).map Grid.toRows)
private def box17503_5_gram1134_run8 : Option (Grid 11) := box17503_5_gram1134_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1134_run8_eq : (box17503_5_gram1134_run0.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4a94191a8a98591a495a893a8519895a3)) = box17503_5_gram1134_run8 := by decide +kernel

private def box17503_5_gram1134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1134_run8.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4))).map Grid.toRows)
private def box17503_5_gram1134_run16 : Option (Grid 11) := box17503_5_gram1134_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1134_run16_eq : (box17503_5_gram1134_run8.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4)) = box17503_5_gram1134_run16 := by decide +kernel

private def box17503_5_gram1134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1134_run16.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a198))).map Grid.toRows)
private def box17503_5_gram1134_run24 : Option (Grid 11) := box17503_5_gram1134_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1134_run24_eq : (box17503_5_gram1134_run16.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a198)) = box17503_5_gram1134_run24 := by decide +kernel

private def box17503_5_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1134_run24.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a9))).map Grid.toRows)
private def box17503_5_gram1134_run32 : Option (Grid 11) := box17503_5_gram1134_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1134_run32_eq : (box17503_5_gram1134_run24.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a9)) = box17503_5_gram1134_run32 := by decide +kernel

private def box17503_5_gram1134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1134_run32.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7))).map Grid.toRows)
private def box17503_5_gram1134_run40 : Option (Grid 11) := box17503_5_gram1134_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1134_run40_eq : (box17503_5_gram1134_run32.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7)) = box17503_5_gram1134_run40 := by decide +kernel

private def box17503_5_gram1134_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1134_run40.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a46052))).map Grid.toRows)
private def box17503_5_gram1134_run48 : Option (Grid 11) := box17503_5_gram1134_run48Rows.map Grid.ofRows
private theorem box17503_5_gram1134_run48_eq : (box17503_5_gram1134_run40.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a46052)) = box17503_5_gram1134_run48 := by decide +kernel

private def box17503_5_gram1134_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1134_run48.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a391))).map Grid.toRows)
private def box17503_5_gram1134_run56 : Option (Grid 11) := box17503_5_gram1134_run56Rows.map Grid.ofRows
private theorem box17503_5_gram1134_run56_eq : (box17503_5_gram1134_run48.bind (run row17503Orientation.signs 8 0x95a853a8a19891a451a4619454a3718387a184a140a18491a391)) = box17503_5_gram1134_run56 := by decide +kernel

private def box17503_5_gram1134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1134_run56.bind (run row17503Orientation.signs 5 0x95a853a8a19891a451a4))).map Grid.toRows)
private def box17503_5_gram1134_run64 : Option (Grid 11) := box17503_5_gram1134_run64Rows.map Grid.ofRows
private theorem box17503_5_gram1134_run64_eq : (box17503_5_gram1134_run56.bind (run row17503Orientation.signs 5 0x95a853a8a19891a451a4)) = box17503_5_gram1134_run64 := by decide +kernel

private theorem box17503_5_gram1134_run : box17503_5_gram1133_left.bind (run row17503Orientation.signs 69 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4a94191a8a98591a495a893a8519895a39381a941a31053a891a891a4a981a081) = box17503_5_gram1134_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4a94191a8a98591a495a893a8519895a39381a941a31053a891a891a4a981a081 box17503_5_gram1134_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4a94191a8a98591a495a893a8519895a3 box17503_5_gram1134_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4 box17503_5_gram1134_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a198 box17503_5_gram1134_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a9 box17503_5_gram1134_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7 box17503_5_gram1134_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a46052 box17503_5_gram1134_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x95a853a8a19891a451a4619454a3718387a184a140a18491a391 box17503_5_gram1134_run56_eq (box17503_5_gram1134_run64_eq))))))))

private def box17503_5_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1134_run64 0 0 1 8 (169437292979949) false).map Grid.toRows)
private def box17503_5_gram1134_left : Option (Grid 11) := box17503_5_gram1134_leftRows.map Grid.ofRows
private theorem box17503_5_gram1134_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1134_run64 0 0 1 8 (169437292979949) false = box17503_5_gram1134_left := by decide +kernel

private def box17503_5_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1134_run64 0 0 1 8 (169437292979949) true).map Grid.toRows)
private def box17503_5_gram1134_right : Option (Grid 11) := box17503_5_gram1134_rightRows.map Grid.ofRows
private theorem box17503_5_gram1134_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1134_run64 0 0 1 8 (169437292979949) true = box17503_5_gram1134_right := by decide +kernel

private def box17503_5_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1134_left.bind (run row17503Orientation.signs 8 0x31909310906260529381927192319031215097a850a86598519891a451a4608454a3718387a184a140a18491a39193814381a0818671a941a031803164806120))).map Grid.toRows)
private def box17503_5_gram1135_run0 : Option (Grid 11) := box17503_5_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1135_run0_eq : (box17503_5_gram1134_left.bind (run row17503Orientation.signs 8 0x31909310906260529381927192319031215097a850a86598519891a451a4608454a3718387a184a140a18491a39193814381a0818671a941a031803164806120)) = box17503_5_gram1135_run0 := by decide +kernel

private def box17503_5_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1135_run0.bind (run row17503Orientation.signs 8 0x31909310906260529381927192319031215097a850a86598519891a451a4608454a3718387a184a140a18491a3919381))).map Grid.toRows)
private def box17503_5_gram1135_run8 : Option (Grid 11) := box17503_5_gram1135_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1135_run8_eq : (box17503_5_gram1135_run0.bind (run row17503Orientation.signs 8 0x31909310906260529381927192319031215097a850a86598519891a451a4608454a3718387a184a140a18491a3919381)) = box17503_5_gram1135_run8 := by decide +kernel

private def box17503_5_gram1135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1135_run8.bind (run row17503Orientation.signs 8 0x31909310906260529381927192319031215097a850a86598519891a451a46084))).map Grid.toRows)
private def box17503_5_gram1135_run16 : Option (Grid 11) := box17503_5_gram1135_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1135_run16_eq : (box17503_5_gram1135_run8.bind (run row17503Orientation.signs 8 0x31909310906260529381927192319031215097a850a86598519891a451a46084)) = box17503_5_gram1135_run16 := by decide +kernel

private def box17503_5_gram1135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1135_run16.bind (run row17503Orientation.signs 8 0x31909310906260529381927192319031))).map Grid.toRows)
private def box17503_5_gram1135_run24 : Option (Grid 11) := box17503_5_gram1135_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1135_run24_eq : (box17503_5_gram1135_run16.bind (run row17503Orientation.signs 8 0x31909310906260529381927192319031)) = box17503_5_gram1135_run24 := by decide +kernel

private theorem box17503_5_gram1135_run : box17503_5_gram1134_left.bind (run row17503Orientation.signs 32 0x31909310906260529381927192319031215097a850a86598519891a451a4608454a3718387a184a140a18491a39193814381a0818671a941a031803164806120) = box17503_5_gram1135_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x31909310906260529381927192319031215097a850a86598519891a451a4608454a3718387a184a140a18491a39193814381a0818671a941a031803164806120 box17503_5_gram1135_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x31909310906260529381927192319031215097a850a86598519891a451a4608454a3718387a184a140a18491a3919381 box17503_5_gram1135_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x31909310906260529381927192319031215097a850a86598519891a451a46084 box17503_5_gram1135_run16_eq (box17503_5_gram1135_run24_eq)))

def box17503_5_gram1135 : Tree 11 := .close 32 0x31909310906260529381927192319031215097a850a86598519891a451a4608454a3718387a184a140a18491a39193814381a0818671a941a031803164806120
private theorem box17503_5_gram1135_checked : box17503_5_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1134_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1135_run (by decide +kernel)

private def box17503_5_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1134_right.bind (run row17503Orientation.signs 1 0xa581))).map Grid.toRows)
private def box17503_5_gram1136_run0 : Option (Grid 11) := box17503_5_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1136_run0_eq : (box17503_5_gram1134_right.bind (run row17503Orientation.signs 1 0xa581)) = box17503_5_gram1136_run0 := by decide +kernel

private theorem box17503_5_gram1136_run : box17503_5_gram1134_right.bind (run row17503Orientation.signs 1 0xa581) = box17503_5_gram1136_run0 :=
  box17503_5_gram1136_run0_eq

def box17503_5_gram1136 : Tree 11 := .close 1 0xa581
private theorem box17503_5_gram1136_checked : box17503_5_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1134_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1136_run (by decide +kernel)

def box17503_5_gram1134 : Tree 11 := .split 69 0x95a853a8a19891a451a4619454a3718387a184a140a18491a3914391a941a0318031648081a991a4605284a1659840a195a893a850a8a19886a7a69791a487a1a081a941a031803164a981a997a8a19891a4a941503153a8a19891a451a487a154a1a391a94191a451a4a94191a8a98591a495a893a8519895a39381a941a31053a891a891a4a981a081 1 8 (169437292979949) box17503_5_gram1135 box17503_5_gram1136
private theorem box17503_5_gram1134_checked : box17503_5_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1133_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1134_run box17503_5_gram1134_left_eq box17503_5_gram1134_right_eq box17503_5_gram1135_checked box17503_5_gram1136_checked

private def box17503_5_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1133_right.bind (run row17503Orientation.signs 6 0x91a451a4a94191a4a94191a8))).map Grid.toRows)
private def box17503_5_gram1137_run0 : Option (Grid 11) := box17503_5_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1137_run0_eq : (box17503_5_gram1133_right.bind (run row17503Orientation.signs 6 0x91a451a4a94191a4a94191a8)) = box17503_5_gram1137_run0 := by decide +kernel

private theorem box17503_5_gram1137_run : box17503_5_gram1133_right.bind (run row17503Orientation.signs 6 0x91a451a4a94191a4a94191a8) = box17503_5_gram1137_run0 :=
  box17503_5_gram1137_run0_eq

private def box17503_5_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1137_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram1137_left : Option (Grid 11) := box17503_5_gram1137_leftRows.map Grid.ofRows
private theorem box17503_5_gram1137_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1137_run0 0 0 1 8 (172069478299726) false = box17503_5_gram1137_left := by decide +kernel

private def box17503_5_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1137_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram1137_right : Option (Grid 11) := box17503_5_gram1137_rightRows.map Grid.ofRows
private theorem box17503_5_gram1137_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1137_run0 0 0 1 8 (172069478299726) true = box17503_5_gram1137_right := by decide +kernel

private def box17503_5_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1137_left.bind (run row17503Orientation.signs 5 0x51a454a1519893818031))).map Grid.toRows)
private def box17503_5_gram1138_run0 : Option (Grid 11) := box17503_5_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1138_run0_eq : (box17503_5_gram1137_left.bind (run row17503Orientation.signs 5 0x51a454a1519893818031)) = box17503_5_gram1138_run0 := by decide +kernel

private theorem box17503_5_gram1138_run : box17503_5_gram1137_left.bind (run row17503Orientation.signs 5 0x51a454a1519893818031) = box17503_5_gram1138_run0 :=
  box17503_5_gram1138_run0_eq

private def box17503_5_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1138_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1138_left : Option (Grid 11) := box17503_5_gram1138_leftRows.map Grid.ofRows
private theorem box17503_5_gram1138_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1138_run0 0 0 1 10 (184029020196662) false = box17503_5_gram1138_left := by decide +kernel

private def box17503_5_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1138_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1138_right : Option (Grid 11) := box17503_5_gram1138_rightRows.map Grid.ofRows
private theorem box17503_5_gram1138_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1138_run0 0 0 1 10 (184029020196662) true = box17503_5_gram1138_right := by decide +kernel

private def box17503_5_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1138_left.bind (run row17503Orientation.signs 8 0x84a551a454a151a851a484a154a140a1a941a031))).map Grid.toRows)
private def box17503_5_gram1139_run0 : Option (Grid 11) := box17503_5_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1139_run0_eq : (box17503_5_gram1138_left.bind (run row17503Orientation.signs 8 0x84a551a454a151a851a484a154a140a1a941a031)) = box17503_5_gram1139_run0 := by decide +kernel

private def box17503_5_gram1139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1139_run0.bind (run row17503Orientation.signs 2 0x84a551a4))).map Grid.toRows)
private def box17503_5_gram1139_run8 : Option (Grid 11) := box17503_5_gram1139_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1139_run8_eq : (box17503_5_gram1139_run0.bind (run row17503Orientation.signs 2 0x84a551a4)) = box17503_5_gram1139_run8 := by decide +kernel

private theorem box17503_5_gram1139_run : box17503_5_gram1138_left.bind (run row17503Orientation.signs 10 0x84a551a454a151a851a484a154a140a1a941a031) = box17503_5_gram1139_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x84a551a454a151a851a484a154a140a1a941a031 box17503_5_gram1139_run0_eq (box17503_5_gram1139_run8_eq)

private def box17503_5_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1139_run8 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram1139_left : Option (Grid 11) := box17503_5_gram1139_leftRows.map Grid.ofRows
private theorem box17503_5_gram1139_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1139_run8 0 0 8 10 (-56349978900045) false = box17503_5_gram1139_left := by decide +kernel

private def box17503_5_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1139_run8 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram1139_right : Option (Grid 11) := box17503_5_gram1139_rightRows.map Grid.ofRows
private theorem box17503_5_gram1139_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1139_run8 0 0 8 10 (-56349978900045) true = box17503_5_gram1139_right := by decide +kernel

private def box17503_5_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1139_left.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a98591a451a4954354a193814381a94153a891a851a850a891a484a150a1a381a081))).map Grid.toRows)
private def box17503_5_gram1140_run0 : Option (Grid 11) := box17503_5_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1140_run0_eq : (box17503_5_gram1139_left.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a98591a451a4954354a193814381a94153a891a851a850a891a484a150a1a381a081)) = box17503_5_gram1140_run0 := by decide +kernel

private def box17503_5_gram1140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1140_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a98591a451a4954354a193814381a94153a8))).map Grid.toRows)
private def box17503_5_gram1140_run8 : Option (Grid 11) := box17503_5_gram1140_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1140_run8_eq : (box17503_5_gram1140_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a98591a451a4954354a193814381a94153a8)) = box17503_5_gram1140_run8 := by decide +kernel

private def box17503_5_gram1140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1140_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a985))).map Grid.toRows)
private def box17503_5_gram1140_run16 : Option (Grid 11) := box17503_5_gram1140_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1140_run16_eq : (box17503_5_gram1140_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a985)) = box17503_5_gram1140_run16 := by decide +kernel

private def box17503_5_gram1140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1140_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a941923190312150321095a8))).map Grid.toRows)
private def box17503_5_gram1140_run24 : Option (Grid 11) := box17503_5_gram1140_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1140_run24_eq : (box17503_5_gram1140_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a941923190312150321095a8)) = box17503_5_gram1140_run24 := by decide +kernel

private def box17503_5_gram1140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1140_run24.bind (run row17503Orientation.signs 3 0x9130931093a8))).map Grid.toRows)
private def box17503_5_gram1140_run32 : Option (Grid 11) := box17503_5_gram1140_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1140_run32_eq : (box17503_5_gram1140_run24.bind (run row17503Orientation.signs 3 0x9130931093a8)) = box17503_5_gram1140_run32 := by decide +kernel

private theorem box17503_5_gram1140_run : box17503_5_gram1139_left.bind (run row17503Orientation.signs 35 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a98591a451a4954354a193814381a94153a891a851a850a891a484a150a1a381a081) = box17503_5_gram1140_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a98591a451a4954354a193814381a94153a891a851a850a891a484a150a1a381a081 box17503_5_gram1140_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a98591a451a4954354a193814381a94153a8 box17503_5_gram1140_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a985 box17503_5_gram1140_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9130931093a891a49052a941923190312150321095a8 box17503_5_gram1140_run24_eq (box17503_5_gram1140_run32_eq))))

def box17503_5_gram1140 : Tree 11 := .close 35 0x9130931093a891a49052a941923190312150321095a893a891a451a454a1a941215091a8a98591a451a4954354a193814381a94153a891a851a850a891a484a150a1a381a081
private theorem box17503_5_gram1140_checked : box17503_5_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1139_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1140_run (by decide +kernel)

private def box17503_5_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1139_right.bind (run row17503Orientation.signs 8 0xa985a25195a893a884a5a9439543504354a1438193a853a851a884a5a381))).map Grid.toRows)
private def box17503_5_gram1141_run0 : Option (Grid 11) := box17503_5_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1141_run0_eq : (box17503_5_gram1139_right.bind (run row17503Orientation.signs 8 0xa985a25195a893a884a5a9439543504354a1438193a853a851a884a5a381)) = box17503_5_gram1141_run0 := by decide +kernel

private def box17503_5_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1141_run0.bind (run row17503Orientation.signs 7 0xa985a25195a893a884a5a9439543))).map Grid.toRows)
private def box17503_5_gram1141_run8 : Option (Grid 11) := box17503_5_gram1141_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1141_run8_eq : (box17503_5_gram1141_run0.bind (run row17503Orientation.signs 7 0xa985a25195a893a884a5a9439543)) = box17503_5_gram1141_run8 := by decide +kernel

private theorem box17503_5_gram1141_run : box17503_5_gram1139_right.bind (run row17503Orientation.signs 15 0xa985a25195a893a884a5a9439543504354a1438193a853a851a884a5a381) = box17503_5_gram1141_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa985a25195a893a884a5a9439543504354a1438193a853a851a884a5a381 box17503_5_gram1141_run0_eq (box17503_5_gram1141_run8_eq)

private def box17503_5_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1141_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1141_left : Option (Grid 11) := box17503_5_gram1141_leftRows.map Grid.ofRows
private theorem box17503_5_gram1141_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1141_run8 0 0 1 8 (159705755286427) false = box17503_5_gram1141_left := by decide +kernel

private def box17503_5_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1141_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1141_right : Option (Grid 11) := box17503_5_gram1141_rightRows.map Grid.ofRows
private theorem box17503_5_gram1141_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1141_run8 0 0 1 8 (159705755286427) true = box17503_5_gram1141_right := by decide +kernel

private def box17503_5_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1141_left.bind (run row17503Orientation.signs 8 0x932132902130321093a832a821988295a285928591a4a943905243819231903182a0215095a893a850a891a4a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram1142_run0 : Option (Grid 11) := box17503_5_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1142_run0_eq : (box17503_5_gram1141_left.bind (run row17503Orientation.signs 8 0x932132902130321093a832a821988295a285928591a4a943905243819231903182a0215095a893a850a891a4a94384a1a3814381a0818031)) = box17503_5_gram1142_run0 := by decide +kernel

private def box17503_5_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1142_run0.bind (run row17503Orientation.signs 8 0x932132902130321093a832a821988295a285928591a4a943905243819231903182a0215095a893a8))).map Grid.toRows)
private def box17503_5_gram1142_run8 : Option (Grid 11) := box17503_5_gram1142_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1142_run8_eq : (box17503_5_gram1142_run0.bind (run row17503Orientation.signs 8 0x932132902130321093a832a821988295a285928591a4a943905243819231903182a0215095a893a8)) = box17503_5_gram1142_run8 := by decide +kernel

private def box17503_5_gram1142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1142_run8.bind (run row17503Orientation.signs 8 0x932132902130321093a832a821988295a285928591a4a943))).map Grid.toRows)
private def box17503_5_gram1142_run16 : Option (Grid 11) := box17503_5_gram1142_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1142_run16_eq : (box17503_5_gram1142_run8.bind (run row17503Orientation.signs 8 0x932132902130321093a832a821988295a285928591a4a943)) = box17503_5_gram1142_run16 := by decide +kernel

private def box17503_5_gram1142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1142_run16.bind (run row17503Orientation.signs 4 0x9321329021303210))).map Grid.toRows)
private def box17503_5_gram1142_run24 : Option (Grid 11) := box17503_5_gram1142_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1142_run24_eq : (box17503_5_gram1142_run16.bind (run row17503Orientation.signs 4 0x9321329021303210)) = box17503_5_gram1142_run24 := by decide +kernel

private theorem box17503_5_gram1142_run : box17503_5_gram1141_left.bind (run row17503Orientation.signs 28 0x932132902130321093a832a821988295a285928591a4a943905243819231903182a0215095a893a850a891a4a94384a1a3814381a0818031) = box17503_5_gram1142_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x932132902130321093a832a821988295a285928591a4a943905243819231903182a0215095a893a850a891a4a94384a1a3814381a0818031 box17503_5_gram1142_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x932132902130321093a832a821988295a285928591a4a943905243819231903182a0215095a893a8 box17503_5_gram1142_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x932132902130321093a832a821988295a285928591a4a943 box17503_5_gram1142_run16_eq (box17503_5_gram1142_run24_eq)))

def box17503_5_gram1142 : Tree 11 := .close 28 0x932132902130321093a832a821988295a285928591a4a943905243819231903182a0215095a893a850a891a4a94384a1a3814381a0818031
private theorem box17503_5_gram1142_checked : box17503_5_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1141_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1142_run (by decide +kernel)

private def box17503_5_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1141_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram1143_run0 : Option (Grid 11) := box17503_5_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1143_run0_eq : (box17503_5_gram1141_right.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031)) = box17503_5_gram1143_run0 := by decide +kernel

private def box17503_5_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1143_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a8))).map Grid.toRows)
private def box17503_5_gram1143_run8 : Option (Grid 11) := box17503_5_gram1143_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1143_run8_eq : (box17503_5_gram1143_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a551a4a293a94354a14381a251215093a851a8)) = box17503_5_gram1143_run8 := by decide +kernel

private def box17503_5_gram1143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1143_run8.bind (run row17503Orientation.signs 5 0x321032a882a521a551a4))).map Grid.toRows)
private def box17503_5_gram1143_run16 : Option (Grid 11) := box17503_5_gram1143_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1143_run16_eq : (box17503_5_gram1143_run8.bind (run row17503Orientation.signs 5 0x321032a882a521a551a4)) = box17503_5_gram1143_run16 := by decide +kernel

private theorem box17503_5_gram1143_run : box17503_5_gram1141_right.bind (run row17503Orientation.signs 21 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031) = box17503_5_gram1143_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031 box17503_5_gram1143_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a882a521a551a4a293a94354a14381a251215093a851a8 box17503_5_gram1143_run8_eq (box17503_5_gram1143_run16_eq))

def box17503_5_gram1143 : Tree 11 := .close 21 0x321032a882a521a551a4a293a94354a14381a251215093a851a850a884a3a94384a1a3814381a0818031
private theorem box17503_5_gram1143_checked : box17503_5_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1141_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1143_run (by decide +kernel)

def box17503_5_gram1141 : Tree 11 := .split 15 0xa985a25195a893a884a5a9439543504354a1438193a853a851a884a5a381 1 8 (159705755286427) box17503_5_gram1142 box17503_5_gram1143
private theorem box17503_5_gram1141_checked : box17503_5_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1139_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1141_run box17503_5_gram1141_left_eq box17503_5_gram1141_right_eq box17503_5_gram1142_checked box17503_5_gram1143_checked

def box17503_5_gram1139 : Tree 11 := .split 10 0x84a551a454a151a851a484a154a140a1a941a031 8 10 (-56349978900045) box17503_5_gram1140 box17503_5_gram1141
private theorem box17503_5_gram1139_checked : box17503_5_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1138_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1139_run box17503_5_gram1139_left_eq box17503_5_gram1139_right_eq box17503_5_gram1140_checked box17503_5_gram1141_checked

private def box17503_5_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1138_right.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a853a891a851a850a891a451a450a487a387a184a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_5_gram1144_run0 : Option (Grid 11) := box17503_5_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1144_run0_eq : (box17503_5_gram1138_right.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a853a891a851a850a891a451a450a487a387a184a154a140a1a381a081a941a031)) = box17503_5_gram1144_run0 := by decide +kernel

private def box17503_5_gram1144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1144_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a853a891a851a850a891a451a450a487a3))).map Grid.toRows)
private def box17503_5_gram1144_run8 : Option (Grid 11) := box17503_5_gram1144_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1144_run8_eq : (box17503_5_gram1144_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a853a891a851a850a891a451a450a487a3)) = box17503_5_gram1144_run8 := by decide +kernel

private def box17503_5_gram1144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1144_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a8))).map Grid.toRows)
private def box17503_5_gram1144_run16 : Option (Grid 11) := box17503_5_gram1144_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1144_run16_eq : (box17503_5_gram1144_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a8)) = box17503_5_gram1144_run16 := by decide +kernel

private def box17503_5_gram1144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1144_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a3))).map Grid.toRows)
private def box17503_5_gram1144_run24 : Option (Grid 11) := box17503_5_gram1144_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1144_run24_eq : (box17503_5_gram1144_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a3)) = box17503_5_gram1144_run24 := by decide +kernel

private def box17503_5_gram1144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1144_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381))).map Grid.toRows)
private def box17503_5_gram1144_run32 : Option (Grid 11) := box17503_5_gram1144_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1144_run32_eq : (box17503_5_gram1144_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381)) = box17503_5_gram1144_run32 := by decide +kernel

private def box17503_5_gram1144_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1144_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a8))).map Grid.toRows)
private def box17503_5_gram1144_run40 : Option (Grid 11) := box17503_5_gram1144_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1144_run40_eq : (box17503_5_gram1144_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a8)) = box17503_5_gram1144_run40 := by decide +kernel

private def box17503_5_gram1144_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1144_run40.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271))).map Grid.toRows)
private def box17503_5_gram1144_run48 : Option (Grid 11) := box17503_5_gram1144_run48Rows.map Grid.ofRows
private theorem box17503_5_gram1144_run48_eq : (box17503_5_gram1144_run40.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271)) = box17503_5_gram1144_run48 := by decide +kernel

private def box17503_5_gram1144_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1144_run48.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381))).map Grid.toRows)
private def box17503_5_gram1144_run56 : Option (Grid 11) := box17503_5_gram1144_run56Rows.map Grid.ofRows
private theorem box17503_5_gram1144_run56_eq : (box17503_5_gram1144_run48.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381)) = box17503_5_gram1144_run56 := by decide +kernel

private def box17503_5_gram1144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1144_run56.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130))).map Grid.toRows)
private def box17503_5_gram1144_run64 : Option (Grid 11) := box17503_5_gram1144_run64Rows.map Grid.ofRows
private theorem box17503_5_gram1144_run64_eq : (box17503_5_gram1144_run56.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130)) = box17503_5_gram1144_run64 := by decide +kernel

private def box17503_5_gram1144_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1144_run64.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293))).map Grid.toRows)
private def box17503_5_gram1144_run72 : Option (Grid 11) := box17503_5_gram1144_run72Rows.map Grid.ofRows
private theorem box17503_5_gram1144_run72_eq : (box17503_5_gram1144_run64.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a454a3a293)) = box17503_5_gram1144_run72 := by decide +kernel

private theorem box17503_5_gram1144_run : box17503_5_gram1138_right.bind (run row17503Orientation.signs 80 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a853a891a851a850a891a451a450a487a387a184a154a140a1a381a081a941a031) = box17503_5_gram1144_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a853a891a851a850a891a451a450a487a387a184a154a140a1a381a081a941a031 box17503_5_gram1144_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a853a891a851a850a891a451a450a487a3 box17503_5_gram1144_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a8 box17503_5_gram1144_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a3 box17503_5_gram1144_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381 box17503_5_gram1144_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a8 box17503_5_gram1144_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271 box17503_5_gram1144_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381 box17503_5_gram1144_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130 box17503_5_gram1144_run64_eq (box17503_5_gram1144_run72_eq)))))))))

def box17503_5_gram1144 : Tree 11 := .close 80 0x321032a882a521a5a28551a454a3a293a943a391438182a08490918091302130321093a832a584a3a293a94390524381849095a893a8a94390524381a3719271a25190312150321097a895a893a853a891a451a484a392a37183a94354a14381a371a251215093a8519851a487a395a384a3718354a14381a9418410a31093a853a891a851a850a891a451a450a487a387a184a154a140a1a381a081a941a031
private theorem box17503_5_gram1144_checked : box17503_5_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1138_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1144_run (by decide +kernel)

def box17503_5_gram1138 : Tree 11 := .split 5 0x51a454a1519893818031 1 10 (184029020196662) box17503_5_gram1139 box17503_5_gram1144
private theorem box17503_5_gram1138_checked : box17503_5_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1137_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1138_run box17503_5_gram1138_left_eq box17503_5_gram1138_right_eq box17503_5_gram1139_checked box17503_5_gram1144_checked

private def box17503_5_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1137_right.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a495a354a354a193814381a941a31053a891a8519891a484a1a981a381a0818431))).map Grid.toRows)
private def box17503_5_gram1145_run0 : Option (Grid 11) := box17503_5_gram1145_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1145_run0_eq : (box17503_5_gram1137_right.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a495a354a354a193814381a941a31053a891a8519891a484a1a981a381a0818431)) = box17503_5_gram1145_run0 := by decide +kernel

private def box17503_5_gram1145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1145_run0.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a495a354a354a193814381a941a31053a8))).map Grid.toRows)
private def box17503_5_gram1145_run8 : Option (Grid 11) := box17503_5_gram1145_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1145_run8_eq : (box17503_5_gram1145_run0.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a495a354a354a193814381a941a31053a8)) = box17503_5_gram1145_run8 := by decide +kernel

private def box17503_5_gram1145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1145_run8.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a4))).map Grid.toRows)
private def box17503_5_gram1145_run16 : Option (Grid 11) := box17503_5_gram1145_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1145_run16_eq : (box17503_5_gram1145_run8.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a4)) = box17503_5_gram1145_run16 := by decide +kernel

private def box17503_5_gram1145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1145_run16.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031))).map Grid.toRows)
private def box17503_5_gram1145_run24 : Option (Grid 11) := box17503_5_gram1145_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1145_run24_eq : (box17503_5_gram1145_run16.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031)) = box17503_5_gram1145_run24 := by decide +kernel

private def box17503_5_gram1145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1145_run24.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a19851983295))).map Grid.toRows)
private def box17503_5_gram1145_run32 : Option (Grid 11) := box17503_5_gram1145_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1145_run32_eq : (box17503_5_gram1145_run24.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a19851983295)) = box17503_5_gram1145_run32 := by decide +kernel

private def box17503_5_gram1145_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1145_run32.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a2518251))).map Grid.toRows)
private def box17503_5_gram1145_run40 : Option (Grid 11) := box17503_5_gram1145_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1145_run40_eq : (box17503_5_gram1145_run32.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a2518251)) = box17503_5_gram1145_run40 := by decide +kernel

private def box17503_5_gram1145_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1145_run40.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8))).map Grid.toRows)
private def box17503_5_gram1145_run48 : Option (Grid 11) := box17503_5_gram1145_run48Rows.map Grid.ofRows
private theorem box17503_5_gram1145_run48_eq : (box17503_5_gram1145_run40.bind (run row17503Orientation.signs 8 0x32919231329021309320321093a832a8)) = box17503_5_gram1145_run48 := by decide +kernel

private theorem box17503_5_gram1145_run : box17503_5_gram1137_right.bind (run row17503Orientation.signs 56 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a495a354a354a193814381a941a31053a891a8519891a484a1a981a381a0818431) = box17503_5_gram1145_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a495a354a354a193814381a941a31053a891a8519891a484a1a981a381a0818431 box17503_5_gram1145_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a495a354a354a193814381a941a31053a8 box17503_5_gram1145_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a4 box17503_5_gram1145_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031 box17503_5_gram1145_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a19851983295 box17503_5_gram1145_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x32919231329021309320321093a832a8829592a3a293a94390524351a2518251 box17503_5_gram1145_run40_eq (box17503_5_gram1145_run48_eq))))))

def box17503_5_gram1145 : Tree 11 := .close 56 0x32919231329021309320321093a832a8829592a3a293a94390524351a251825190312130a31095a893a8a1985198329591a451a454a392a3a9434351a251a031503195a893a853a8a198519891a451a495a354a354a193814381a941a31053a891a8519891a484a1a981a381a0818431
private theorem box17503_5_gram1145_checked : box17503_5_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1137_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1145_run (by decide +kernel)

def box17503_5_gram1137 : Tree 11 := .split 6 0x91a451a4a94191a4a94191a8 1 8 (172069478299726) box17503_5_gram1138 box17503_5_gram1145
private theorem box17503_5_gram1137_checked : box17503_5_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1133_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1137_run box17503_5_gram1137_left_eq box17503_5_gram1137_right_eq box17503_5_gram1138_checked box17503_5_gram1145_checked

def box17503_5_gram1133 : Tree 11 := .split 7 0x91a4a94191a4a94191a8a371a031 8 10 (-69117883029707) box17503_5_gram1134 box17503_5_gram1137
theorem box17503_5_gram1133_checked : box17503_5_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1095_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1133_run box17503_5_gram1133_left_eq box17503_5_gram1133_right_eq box17503_5_gram1134_checked box17503_5_gram1137_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
