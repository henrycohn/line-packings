module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram604_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_0_gram605_run0 : Option (Grid 11) := box17503_0_gram605_run0Rows.map Grid.ofRows
private theorem box17503_0_gram605_run0_eq : (box17503_0_gram604_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_0_gram605_run0 := by decide +kernel

private theorem box17503_0_gram605_run : box17503_0_gram604_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_0_gram605_run0 :=
  box17503_0_gram605_run0_eq

private def box17503_0_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram605_run0 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram605_left : Option (Grid 11) := box17503_0_gram605_leftRows.map Grid.ofRows
private theorem box17503_0_gram605_left_eq : splitChild? row17503Orientation.signs box17503_0_gram605_run0 0 0 8 10 (-64583784694398) false = box17503_0_gram605_left := by decide +kernel

private def box17503_0_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram605_run0 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram605_right : Option (Grid 11) := box17503_0_gram605_rightRows.map Grid.ofRows
private theorem box17503_0_gram605_right_eq : splitChild? row17503Orientation.signs box17503_0_gram605_run0 0 0 8 10 (-64583784694398) true = box17503_0_gram605_right := by decide +kernel

private theorem box17503_0_gram606_run : box17503_0_gram605_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram605_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram605_left

private def box17503_0_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram605_left 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram606_left : Option (Grid 11) := box17503_0_gram606_leftRows.map Grid.ofRows
private theorem box17503_0_gram606_left_eq : splitChild? row17503Orientation.signs box17503_0_gram605_left 0 0 1 8 (169508286910362) false = box17503_0_gram606_left := by decide +kernel

private def box17503_0_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram605_left 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram606_right : Option (Grid 11) := box17503_0_gram606_rightRows.map Grid.ofRows
private theorem box17503_0_gram606_right_eq : splitChild? row17503Orientation.signs box17503_0_gram605_left 0 0 1 8 (169508286910362) true = box17503_0_gram606_right := by decide +kernel

private def box17503_0_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram606_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_0_gram607_run0 : Option (Grid 11) := box17503_0_gram607_run0Rows.map Grid.ofRows
private theorem box17503_0_gram607_run0_eq : (box17503_0_gram606_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_0_gram607_run0 := by decide +kernel

private theorem box17503_0_gram607_run : box17503_0_gram606_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_0_gram607_run0 :=
  box17503_0_gram607_run0_eq

private def box17503_0_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram607_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram607_left : Option (Grid 11) := box17503_0_gram607_leftRows.map Grid.ofRows
private theorem box17503_0_gram607_left_eq : splitChild? row17503Orientation.signs box17503_0_gram607_run0 0 0 1 10 (103602928984982) false = box17503_0_gram607_left := by decide +kernel

private def box17503_0_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram607_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram607_right : Option (Grid 11) := box17503_0_gram607_rightRows.map Grid.ofRows
private theorem box17503_0_gram607_right_eq : splitChild? row17503Orientation.signs box17503_0_gram607_run0 0 0 1 10 (103602928984982) true = box17503_0_gram607_right := by decide +kernel

private def box17503_0_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram607_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a07480a087918387a14081a25151a887a384a140a1a381a081))).map Grid.toRows)
private def box17503_0_gram608_run0 : Option (Grid 11) := box17503_0_gram608_run0Rows.map Grid.ofRows
private theorem box17503_0_gram608_run0_eq : (box17503_0_gram607_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a07480a087918387a14081a25151a887a384a140a1a381a081)) = box17503_0_gram608_run0 := by decide +kernel

private def box17503_0_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram608_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a07480a087918387a1))).map Grid.toRows)
private def box17503_0_gram608_run8 : Option (Grid 11) := box17503_0_gram608_run8Rows.map Grid.ofRows
private theorem box17503_0_gram608_run8_eq : (box17503_0_gram608_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a07480a087918387a1)) = box17503_0_gram608_run8 := by decide +kernel

private def box17503_0_gram608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram608_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a2857285a974))).map Grid.toRows)
private def box17503_0_gram608_run16 : Option (Grid 11) := box17503_0_gram608_run16Rows.map Grid.ofRows
private theorem box17503_0_gram608_run16_eq : (box17503_0_gram608_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a2857285a974)) = box17503_0_gram608_run16 := by decide +kernel

private theorem box17503_0_gram608_run : box17503_0_gram607_left.bind (run row17503Orientation.signs 22 0xa21021a99276a2857285a97475a174a1978182a07480a087918387a14081a25151a887a384a140a1a381a081) = box17503_0_gram608_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a2857285a97475a174a1978182a07480a087918387a14081a25151a887a384a140a1a381a081 box17503_0_gram608_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a2857285a97475a174a1978182a07480a087918387a1 box17503_0_gram608_run8_eq (box17503_0_gram608_run16_eq))

def box17503_0_gram608 : Tree 11 := .close 22 0xa21021a99276a2857285a97475a174a1978182a07480a087918387a14081a25151a887a384a140a1a381a081
private theorem box17503_0_gram608_checked : box17503_0_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram607_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram608_run (by decide +kernel)

private def box17503_0_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram607_right.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4918387a19381745187a5918375a154a193814381a25151a891a451a484a1a081))).map Grid.toRows)
private def box17503_0_gram609_run0 : Option (Grid 11) := box17503_0_gram609_run0Rows.map Grid.ofRows
private theorem box17503_0_gram609_run0_eq : (box17503_0_gram607_right.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4918387a19381745187a5918375a154a193814381a25151a891a451a484a1a081)) = box17503_0_gram609_run0 := by decide +kernel

private def box17503_0_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram609_run0.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4918387a19381745187a5918375a154a1))).map Grid.toRows)
private def box17503_0_gram609_run8 : Option (Grid 11) := box17503_0_gram609_run8Rows.map Grid.ofRows
private theorem box17503_0_gram609_run8_eq : (box17503_0_gram609_run0.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4918387a19381745187a5918375a154a1)) = box17503_0_gram609_run8 := by decide +kernel

private def box17503_0_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram609_run8.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4))).map Grid.toRows)
private def box17503_0_gram609_run16 : Option (Grid 11) := box17503_0_gram609_run16Rows.map Grid.ofRows
private theorem box17503_0_gram609_run16_eq : (box17503_0_gram609_run8.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4)) = box17503_0_gram609_run16 := by decide +kernel

private def box17503_0_gram609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram609_run16.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781))).map Grid.toRows)
private def box17503_0_gram609_run24 : Option (Grid 11) := box17503_0_gram609_run24Rows.map Grid.ofRows
private theorem box17503_0_gram609_run24_eq : (box17503_0_gram609_run16.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781)) = box17503_0_gram609_run24 := by decide +kernel

private def box17503_0_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram609_run24.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a7))).map Grid.toRows)
private def box17503_0_gram609_run32 : Option (Grid 11) := box17503_0_gram609_run32Rows.map Grid.ofRows
private theorem box17503_0_gram609_run32_eq : (box17503_0_gram609_run24.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a7)) = box17503_0_gram609_run32 := by decide +kernel

private def box17503_0_gram609_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram609_run32.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a285))).map Grid.toRows)
private def box17503_0_gram609_run40 : Option (Grid 11) := box17503_0_gram609_run40Rows.map Grid.ofRows
private theorem box17503_0_gram609_run40_eq : (box17503_0_gram609_run32.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a193812130321021a942969276a285)) = box17503_0_gram609_run40 := by decide +kernel

private def box17503_0_gram609_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram609_run40.bind (run row17503Orientation.signs 5 0xa192a942a932913292a1))).map Grid.toRows)
private def box17503_0_gram609_run48 : Option (Grid 11) := box17503_0_gram609_run48Rows.map Grid.ofRows
private theorem box17503_0_gram609_run48_eq : (box17503_0_gram609_run40.bind (run row17503Orientation.signs 5 0xa192a942a932913292a1)) = box17503_0_gram609_run48 := by decide +kernel

private theorem box17503_0_gram609_run : box17503_0_gram607_right.bind (run row17503Orientation.signs 53 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4918387a19381745187a5918375a154a193814381a25151a891a451a484a1a081) = box17503_0_gram609_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4918387a19381745187a5918375a154a193814381a25151a891a451a484a1a081 box17503_0_gram609_run0_eq (run_from_eq row17503Orientation.signs 8 37 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4918387a19381745187a5918375a154a1 box17503_0_gram609_run8_eq (run_from_eq row17503Orientation.signs 8 29 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4 box17503_0_gram609_run16_eq (run_from_eq row17503Orientation.signs 8 21 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781 box17503_0_gram609_run24_eq (run_from_eq row17503Orientation.signs 8 13 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a7 box17503_0_gram609_run32_eq (run_from_eq row17503Orientation.signs 8 5 0xa192a942a932913292a142a193812130321021a942969276a285 box17503_0_gram609_run40_eq (box17503_0_gram609_run48_eq))))))

def box17503_0_gram609 : Tree 11 := .close 53 0xa192a942a932913292a142a193812130321021a942969276a28592857285954391a254a182a053a864a75187a0879276a285a97475a174a19781a37172514251873182a05187a08771a4918387a19381745187a5918375a154a193814381a25151a891a451a484a1a081
private theorem box17503_0_gram609_checked : box17503_0_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram607_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram609_run (by decide +kernel)

def box17503_0_gram607 : Tree 11 := .split 3 0xa083a3818031 1 10 (103602928984982) box17503_0_gram608 box17503_0_gram609
private theorem box17503_0_gram607_checked : box17503_0_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram606_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram607_run box17503_0_gram607_left_eq box17503_0_gram607_right_eq box17503_0_gram608_checked box17503_0_gram609_checked

private def box17503_0_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram606_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_0_gram610_run0 : Option (Grid 11) := box17503_0_gram610_run0Rows.map Grid.ofRows
private theorem box17503_0_gram610_run0_eq : (box17503_0_gram606_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_0_gram610_run0 := by decide +kernel

private theorem box17503_0_gram610_run : box17503_0_gram606_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_0_gram610_run0 :=
  box17503_0_gram610_run0_eq

private def box17503_0_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram610_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram610_left : Option (Grid 11) := box17503_0_gram610_leftRows.map Grid.ofRows
private theorem box17503_0_gram610_left_eq : splitChild? row17503Orientation.signs box17503_0_gram610_run0 0 0 1 10 (103602928984982) false = box17503_0_gram610_left := by decide +kernel

private def box17503_0_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram610_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram610_right : Option (Grid 11) := box17503_0_gram610_rightRows.map Grid.ofRows
private theorem box17503_0_gram610_right_eq : splitChild? row17503Orientation.signs box17503_0_gram610_run0 0 0 1 10 (103602928984982) true = box17503_0_gram610_right := by decide +kernel

private def box17503_0_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram610_left.bind (run row17503Orientation.signs 3 0x54a1438151a8))).map Grid.toRows)
private def box17503_0_gram611_run0 : Option (Grid 11) := box17503_0_gram611_run0Rows.map Grid.ofRows
private theorem box17503_0_gram611_run0_eq : (box17503_0_gram610_left.bind (run row17503Orientation.signs 3 0x54a1438151a8)) = box17503_0_gram611_run0 := by decide +kernel

private theorem box17503_0_gram611_run : box17503_0_gram610_left.bind (run row17503Orientation.signs 3 0x54a1438151a8) = box17503_0_gram611_run0 :=
  box17503_0_gram611_run0_eq

private def box17503_0_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram611_run0 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram611_left : Option (Grid 11) := box17503_0_gram611_leftRows.map Grid.ofRows
private theorem box17503_0_gram611_left_eq : splitChild? row17503Orientation.signs box17503_0_gram611_run0 0 0 8 10 (-77590166124593) false = box17503_0_gram611_left := by decide +kernel

private def box17503_0_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram611_run0 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram611_right : Option (Grid 11) := box17503_0_gram611_rightRows.map Grid.ofRows
private theorem box17503_0_gram611_right_eq : splitChild? row17503Orientation.signs box17503_0_gram611_run0 0 0 8 10 (-77590166124593) true = box17503_0_gram611_right := by decide +kernel

private def box17503_0_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram611_left.bind (run row17503Orientation.signs 8 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a46194708374a17251425190418731403164a787a571a475a174a1745175a891a851a884a1))).map Grid.toRows)
private def box17503_0_gram612_run0 : Option (Grid 11) := box17503_0_gram612_run0Rows.map Grid.ofRows
private theorem box17503_0_gram612_run0_eq : (box17503_0_gram611_left.bind (run row17503Orientation.signs 8 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a46194708374a17251425190418731403164a787a571a475a174a1745175a891a851a884a1)) = box17503_0_gram612_run0 := by decide +kernel

private def box17503_0_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram612_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a46194708374a17251425190418731403164a787a5))).map Grid.toRows)
private def box17503_0_gram612_run8 : Option (Grid 11) := box17503_0_gram612_run8Rows.map Grid.ofRows
private theorem box17503_0_gram612_run8_eq : (box17503_0_gram612_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a46194708374a17251425190418731403164a787a5)) = box17503_0_gram612_run8 := by decide +kernel

private def box17503_0_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram612_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a461947083))).map Grid.toRows)
private def box17503_0_gram612_run16 : Option (Grid 11) := box17503_0_gram612_run16Rows.map Grid.ofRows
private theorem box17503_0_gram612_run16_eq : (box17503_0_gram612_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a461947083)) = box17503_0_gram612_run16 := by decide +kernel

private def box17503_0_gram612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram612_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a9749062605254a140a16571a2517251))).map Grid.toRows)
private def box17503_0_gram612_run24 : Option (Grid 11) := box17503_0_gram612_run24Rows.map Grid.ofRows
private theorem box17503_0_gram612_run24_eq : (box17503_0_gram612_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a9749062605254a140a16571a2517251)) = box17503_0_gram612_run24 := by decide +kernel

private def box17503_0_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram612_run24.bind (run row17503Orientation.signs 5 0x5420421021a940989276))).map Grid.toRows)
private def box17503_0_gram612_run32 : Option (Grid 11) := box17503_0_gram612_run32Rows.map Grid.ofRows
private theorem box17503_0_gram612_run32_eq : (box17503_0_gram612_run24.bind (run row17503Orientation.signs 5 0x5420421021a940989276)) = box17503_0_gram612_run32 := by decide +kernel

private theorem box17503_0_gram612_run : box17503_0_gram611_left.bind (run row17503Orientation.signs 37 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a46194708374a17251425190418731403164a787a571a475a174a1745175a891a851a884a1) = box17503_0_gram612_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a46194708374a17251425190418731403164a787a571a475a174a1745175a891a851a884a1 box17503_0_gram612_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a46194708374a17251425190418731403164a787a5 box17503_0_gram612_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a461947083 box17503_0_gram612_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x5420421021a940989276a9749062605254a140a16571a2517251 box17503_0_gram612_run24_eq (box17503_0_gram612_run32_eq))))

def box17503_0_gram612 : Tree 11 := .close 37 0x5420421021a940989276a9749062605254a140a16571a251725175a850a85187a087927697a46194708374a17251425190418731403164a787a571a475a174a1745175a891a851a884a1
private theorem box17503_0_gram612_checked : box17503_0_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram611_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram612_run (by decide +kernel)

private def box17503_0_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram611_right.bind (run row17503Orientation.signs 8 0x9183934242a1a2512130321021a94296927697a4a97474a17251425197a471a475a174a17451a25175a851a887a3a381))).map Grid.toRows)
private def box17503_0_gram613_run0 : Option (Grid 11) := box17503_0_gram613_run0Rows.map Grid.ofRows
private theorem box17503_0_gram613_run0_eq : (box17503_0_gram611_right.bind (run row17503Orientation.signs 8 0x9183934242a1a2512130321021a94296927697a4a97474a17251425197a471a475a174a17451a25175a851a887a3a381)) = box17503_0_gram613_run0 := by decide +kernel

private def box17503_0_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram613_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a2512130321021a94296927697a4a97474a17251425197a471a4))).map Grid.toRows)
private def box17503_0_gram613_run8 : Option (Grid 11) := box17503_0_gram613_run8Rows.map Grid.ofRows
private theorem box17503_0_gram613_run8_eq : (box17503_0_gram613_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a2512130321021a94296927697a4a97474a17251425197a471a4)) = box17503_0_gram613_run8 := by decide +kernel

private def box17503_0_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram613_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a2512130321021a94296))).map Grid.toRows)
private def box17503_0_gram613_run16 : Option (Grid 11) := box17503_0_gram613_run16Rows.map Grid.ofRows
private theorem box17503_0_gram613_run16_eq : (box17503_0_gram613_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a2512130321021a94296)) = box17503_0_gram613_run16 := by decide +kernel

private theorem box17503_0_gram613_run : box17503_0_gram611_right.bind (run row17503Orientation.signs 24 0x9183934242a1a2512130321021a94296927697a4a97474a17251425197a471a475a174a17451a25175a851a887a3a381) = box17503_0_gram613_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9183934242a1a2512130321021a94296927697a4a97474a17251425197a471a475a174a17451a25175a851a887a3a381 box17503_0_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9183934242a1a2512130321021a94296927697a4a97474a17251425197a471a4 box17503_0_gram613_run8_eq (box17503_0_gram613_run16_eq))

def box17503_0_gram613 : Tree 11 := .close 24 0x9183934242a1a2512130321021a94296927697a4a97474a17251425197a471a475a174a17451a25175a851a887a3a381
private theorem box17503_0_gram613_checked : box17503_0_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram611_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram613_run (by decide +kernel)

def box17503_0_gram611 : Tree 11 := .split 3 0x54a1438151a8 8 10 (-77590166124593) box17503_0_gram612 box17503_0_gram613
private theorem box17503_0_gram611_checked : box17503_0_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram610_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram611_run box17503_0_gram611_left_eq box17503_0_gram611_right_eq box17503_0_gram612_checked box17503_0_gram613_checked

private def box17503_0_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram610_right.bind (run row17503Orientation.signs 8 0x4031918354a19381438151a891a451a49183a081a371))).map Grid.toRows)
private def box17503_0_gram614_run0 : Option (Grid 11) := box17503_0_gram614_run0Rows.map Grid.ofRows
private theorem box17503_0_gram614_run0_eq : (box17503_0_gram610_right.bind (run row17503Orientation.signs 8 0x4031918354a19381438151a891a451a49183a081a371)) = box17503_0_gram614_run0 := by decide +kernel

private def box17503_0_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram614_run0.bind (run row17503Orientation.signs 3 0x4031918354a1))).map Grid.toRows)
private def box17503_0_gram614_run8 : Option (Grid 11) := box17503_0_gram614_run8Rows.map Grid.ofRows
private theorem box17503_0_gram614_run8_eq : (box17503_0_gram614_run0.bind (run row17503Orientation.signs 3 0x4031918354a1)) = box17503_0_gram614_run8 := by decide +kernel

private theorem box17503_0_gram614_run : box17503_0_gram610_right.bind (run row17503Orientation.signs 11 0x4031918354a19381438151a891a451a49183a081a371) = box17503_0_gram614_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x4031918354a19381438151a891a451a49183a081a371 box17503_0_gram614_run0_eq (box17503_0_gram614_run8_eq)

private def box17503_0_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram614_run8 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram614_left : Option (Grid 11) := box17503_0_gram614_leftRows.map Grid.ofRows
private theorem box17503_0_gram614_left_eq : splitChild? row17503Orientation.signs box17503_0_gram614_run8 0 0 8 10 (-77590166124593) false = box17503_0_gram614_left := by decide +kernel

private def box17503_0_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram614_run8 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram614_right : Option (Grid 11) := box17503_0_gram614_rightRows.map Grid.ofRows
private theorem box17503_0_gram614_right_eq : splitChild? row17503Orientation.signs box17503_0_gram614_run8 0 0 8 10 (-77590166124593) true = box17503_0_gram614_right := by decide +kernel

private def box17503_0_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram614_left.bind (run row17503Orientation.signs 8 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543504375a174a154a1938143817451a251425175a853a891a851a884a1a381a081))).map Grid.toRows)
private def box17503_0_gram615_run0 : Option (Grid 11) := box17503_0_gram615_run0Rows.map Grid.ofRows
private theorem box17503_0_gram615_run0_eq : (box17503_0_gram614_left.bind (run row17503Orientation.signs 8 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543504375a174a154a1938143817451a251425175a853a891a851a884a1a381a081)) = box17503_0_gram615_run0 := by decide +kernel

private def box17503_0_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram615_run0.bind (run row17503Orientation.signs 8 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543504375a174a154a1938143817451a251))).map Grid.toRows)
private def box17503_0_gram615_run8 : Option (Grid 11) := box17503_0_gram615_run8Rows.map Grid.ofRows
private theorem box17503_0_gram615_run8_eq : (box17503_0_gram615_run0.bind (run row17503Orientation.signs 8 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543504375a174a154a1938143817451a251)) = box17503_0_gram615_run8 := by decide +kernel

private def box17503_0_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram615_run8.bind (run row17503Orientation.signs 8 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543))).map Grid.toRows)
private def box17503_0_gram615_run16 : Option (Grid 11) := box17503_0_gram615_run16Rows.map Grid.ofRows
private theorem box17503_0_gram615_run16_eq : (box17503_0_gram615_run8.bind (run row17503Orientation.signs 8 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543)) = box17503_0_gram615_run16 := by decide +kernel

private def box17503_0_gram615_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram615_run16.bind (run row17503Orientation.signs 8 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a49543))).map Grid.toRows)
private def box17503_0_gram615_run24 : Option (Grid 11) := box17503_0_gram615_run24Rows.map Grid.ofRows
private theorem box17503_0_gram615_run24_eq : (box17503_0_gram615_run16.bind (run row17503Orientation.signs 8 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a49543)) = box17503_0_gram615_run24 := by decide +kernel

private def box17503_0_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram615_run24.bind (run row17503Orientation.signs 8 0x5420421021a9509840989276a98591a49543905297a192a19381))).map Grid.toRows)
private def box17503_0_gram615_run32 : Option (Grid 11) := box17503_0_gram615_run32Rows.map Grid.ofRows
private theorem box17503_0_gram615_run32_eq : (box17503_0_gram615_run24.bind (run row17503Orientation.signs 8 0x5420421021a9509840989276a98591a49543905297a192a19381)) = box17503_0_gram615_run32 := by decide +kernel

private def box17503_0_gram615_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram615_run32.bind (run row17503Orientation.signs 5 0x5420421021a950984098))).map Grid.toRows)
private def box17503_0_gram615_run40 : Option (Grid 11) := box17503_0_gram615_run40Rows.map Grid.ofRows
private theorem box17503_0_gram615_run40_eq : (box17503_0_gram615_run32.bind (run row17503Orientation.signs 5 0x5420421021a950984098)) = box17503_0_gram615_run40 := by decide +kernel

private theorem box17503_0_gram615_run : box17503_0_gram614_left.bind (run row17503Orientation.signs 45 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543504375a174a154a1938143817451a251425175a853a891a851a884a1a381a081) = box17503_0_gram615_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543504375a174a154a1938143817451a251425175a853a891a851a884a1a381a081 box17503_0_gram615_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543504375a174a154a1938143817451a251 box17503_0_gram615_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543 box17503_0_gram615_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a49543 box17503_0_gram615_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x5420421021a9509840989276a98591a49543905297a192a19381 box17503_0_gram615_run32_eq (box17503_0_gram615_run40_eq)))))

def box17503_0_gram615 : Tree 11 := .close 45 0x5420421021a9509840989276a98591a49543905297a192a19381a941903191a89276a98597a491a4954374a19381725191a850a8a98571a49543504375a174a154a1938143817451a251425175a853a891a851a884a1a381a081
private theorem box17503_0_gram615_checked : box17503_0_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram614_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram615_run (by decide +kernel)

private def box17503_0_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram614_right.bind (run row17503Orientation.signs 8 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a797a487a175a174a187a571a4504375a174a14381745175a853a851a884a19031))).map Grid.toRows)
private def box17503_0_gram616_run0 : Option (Grid 11) := box17503_0_gram616_run0Rows.map Grid.ofRows
private theorem box17503_0_gram616_run0_eq : (box17503_0_gram614_right.bind (run row17503Orientation.signs 8 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a797a487a175a174a187a571a4504375a174a14381745175a853a851a884a19031)) = box17503_0_gram616_run0 := by decide +kernel

private def box17503_0_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram616_run0.bind (run row17503Orientation.signs 8 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a797a487a175a174a187a571a4504375a1))).map Grid.toRows)
private def box17503_0_gram616_run8 : Option (Grid 11) := box17503_0_gram616_run8Rows.map Grid.ofRows
private theorem box17503_0_gram616_run8_eq : (box17503_0_gram616_run0.bind (run row17503Orientation.signs 8 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a797a487a175a174a187a571a4504375a1)) = box17503_0_gram616_run8 := by decide +kernel

private def box17503_0_gram616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram616_run8.bind (run row17503Orientation.signs 8 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a7))).map Grid.toRows)
private def box17503_0_gram616_run16 : Option (Grid 11) := box17503_0_gram616_run16Rows.map Grid.ofRows
private theorem box17503_0_gram616_run16_eq : (box17503_0_gram616_run8.bind (run row17503Orientation.signs 8 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a7)) = box17503_0_gram616_run16 := by decide +kernel

private def box17503_0_gram616_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram616_run16.bind (run row17503Orientation.signs 8 0xa0414098a087906260526571703175a850a8))).map Grid.toRows)
private def box17503_0_gram616_run24 : Option (Grid 11) := box17503_0_gram616_run24Rows.map Grid.ofRows
private theorem box17503_0_gram616_run24_eq : (box17503_0_gram616_run16.bind (run row17503Orientation.signs 8 0xa0414098a087906260526571703175a850a8)) = box17503_0_gram616_run24 := by decide +kernel

private def box17503_0_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram616_run24.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_0_gram616_run32 : Option (Grid 11) := box17503_0_gram616_run32Rows.map Grid.ofRows
private theorem box17503_0_gram616_run32_eq : (box17503_0_gram616_run24.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram616_run32 := by decide +kernel

private theorem box17503_0_gram616_run : box17503_0_gram614_right.bind (run row17503Orientation.signs 33 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a797a487a175a174a187a571a4504375a174a14381745175a853a851a884a19031) = box17503_0_gram616_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a797a487a175a174a187a571a4504375a174a14381745175a853a851a884a19031 box17503_0_gram616_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a797a487a175a174a187a571a4504375a1 box17503_0_gram616_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a7 box17503_0_gram616_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa0414098a087906260526571703175a850a8 box17503_0_gram616_run24_eq (box17503_0_gram616_run32_eq))))

def box17503_0_gram616 : Tree 11 := .close 33 0xa0414098a087906260526571703175a850a85187a0879276619470837251873164a797a487a175a174a187a571a4504375a174a14381745175a853a851a884a19031
private theorem box17503_0_gram616_checked : box17503_0_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram614_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram616_run (by decide +kernel)

def box17503_0_gram614 : Tree 11 := .split 11 0x4031918354a19381438151a891a451a49183a081a371 8 10 (-77590166124593) box17503_0_gram615 box17503_0_gram616
private theorem box17503_0_gram614_checked : box17503_0_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram610_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram614_run box17503_0_gram614_left_eq box17503_0_gram614_right_eq box17503_0_gram615_checked box17503_0_gram616_checked

def box17503_0_gram610 : Tree 11 := .split 2 0x84318031 1 10 (103602928984982) box17503_0_gram611 box17503_0_gram614
private theorem box17503_0_gram610_checked : box17503_0_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram606_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram610_run box17503_0_gram610_left_eq box17503_0_gram610_right_eq box17503_0_gram611_checked box17503_0_gram614_checked

def box17503_0_gram606 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram607 box17503_0_gram610
private theorem box17503_0_gram606_checked : box17503_0_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram605_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram606_run box17503_0_gram606_left_eq box17503_0_gram606_right_eq box17503_0_gram607_checked box17503_0_gram610_checked

private theorem box17503_0_gram617_run : box17503_0_gram605_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram605_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram605_right

private def box17503_0_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram605_right 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram617_left : Option (Grid 11) := box17503_0_gram617_leftRows.map Grid.ofRows
private theorem box17503_0_gram617_left_eq : splitChild? row17503Orientation.signs box17503_0_gram605_right 0 0 1 8 (169508286910362) false = box17503_0_gram617_left := by decide +kernel

private def box17503_0_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram605_right 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram617_right : Option (Grid 11) := box17503_0_gram617_rightRows.map Grid.ofRows
private theorem box17503_0_gram617_right_eq : splitChild? row17503Orientation.signs box17503_0_gram605_right 0 0 1 8 (169508286910362) true = box17503_0_gram617_right := by decide +kernel

private def box17503_0_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram617_left.bind (run row17503Orientation.signs 8 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0a08787a575a154a1a25151a85183a08175a853a8918487a3a08384a1a3818031))).map Grid.toRows)
private def box17503_0_gram618_run0 : Option (Grid 11) := box17503_0_gram618_run0Rows.map Grid.ofRows
private theorem box17503_0_gram618_run0_eq : (box17503_0_gram617_left.bind (run row17503Orientation.signs 8 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0a08787a575a154a1a25151a85183a08175a853a8918487a3a08384a1a3818031)) = box17503_0_gram618_run0 := by decide +kernel

private def box17503_0_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram618_run0.bind (run row17503Orientation.signs 8 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0a08787a575a154a1a25151a85183a081))).map Grid.toRows)
private def box17503_0_gram618_run8 : Option (Grid 11) := box17503_0_gram618_run8Rows.map Grid.ofRows
private theorem box17503_0_gram618_run8_eq : (box17503_0_gram618_run0.bind (run row17503Orientation.signs 8 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0a08787a575a154a1a25151a85183a081)) = box17503_0_gram618_run8 := by decide +kernel

private def box17503_0_gram618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram618_run8.bind (run row17503Orientation.signs 8 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0))).map Grid.toRows)
private def box17503_0_gram618_run16 : Option (Grid 11) := box17503_0_gram618_run16Rows.map Grid.ofRows
private theorem box17503_0_gram618_run16_eq : (box17503_0_gram618_run8.bind (run row17503Orientation.signs 8 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0)) = box17503_0_gram618_run16 := by decide +kernel

private def box17503_0_gram618_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram618_run16.bind (run row17503Orientation.signs 8 0x729692857285957475a174a154a1978182a075a8))).map Grid.toRows)
private def box17503_0_gram618_run24 : Option (Grid 11) := box17503_0_gram618_run24Rows.map Grid.ofRows
private theorem box17503_0_gram618_run24_eq : (box17503_0_gram618_run16.bind (run row17503Orientation.signs 8 0x729692857285957475a174a154a1978182a075a8)) = box17503_0_gram618_run24 := by decide +kernel

private def box17503_0_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram618_run24.bind (run row17503Orientation.signs 2 0x72969285))).map Grid.toRows)
private def box17503_0_gram618_run32 : Option (Grid 11) := box17503_0_gram618_run32Rows.map Grid.ofRows
private theorem box17503_0_gram618_run32_eq : (box17503_0_gram618_run24.bind (run row17503Orientation.signs 2 0x72969285)) = box17503_0_gram618_run32 := by decide +kernel

private theorem box17503_0_gram618_run : box17503_0_gram617_left.bind (run row17503Orientation.signs 34 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0a08787a575a154a1a25151a85183a08175a853a8918487a3a08384a1a3818031) = box17503_0_gram618_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0a08787a575a154a1a25151a85183a08175a853a8918487a3a08384a1a3818031 box17503_0_gram618_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0a08787a575a154a1a25151a85183a081 box17503_0_gram618_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0 box17503_0_gram618_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x729692857285957475a174a154a1978182a075a8 box17503_0_gram618_run24_eq (box17503_0_gram618_run32_eq))))

def box17503_0_gram618 : Tree 11 := .close 34 0x729692857285957475a174a154a1978182a075a85187a087a28571a4918387a1745182a0a08787a575a154a1a25151a85183a08175a853a8918487a3a08384a1a3818031
private theorem box17503_0_gram618_checked : box17503_0_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram617_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram618_run (by decide +kernel)

private def box17503_0_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram617_right.bind (run row17503Orientation.signs 2 0x51a88031))).map Grid.toRows)
private def box17503_0_gram619_run0 : Option (Grid 11) := box17503_0_gram619_run0Rows.map Grid.ofRows
private theorem box17503_0_gram619_run0_eq : (box17503_0_gram617_right.bind (run row17503Orientation.signs 2 0x51a88031)) = box17503_0_gram619_run0 := by decide +kernel

private theorem box17503_0_gram619_run : box17503_0_gram617_right.bind (run row17503Orientation.signs 2 0x51a88031) = box17503_0_gram619_run0 :=
  box17503_0_gram619_run0_eq

private def box17503_0_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram619_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram619_left : Option (Grid 11) := box17503_0_gram619_leftRows.map Grid.ofRows
private theorem box17503_0_gram619_left_eq : splitChild? row17503Orientation.signs box17503_0_gram619_run0 0 0 1 10 (103602928984982) false = box17503_0_gram619_left := by decide +kernel

private def box17503_0_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram619_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram619_right : Option (Grid 11) := box17503_0_gram619_rightRows.map Grid.ofRows
private theorem box17503_0_gram619_right_eq : splitChild? row17503Orientation.signs box17503_0_gram619_run0 0 0 1 10 (103602928984982) true = box17503_0_gram619_right := by decide +kernel

private def box17503_0_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram619_left.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a471a4708387a175a174a19381a0817451a25175a851a887a39183a08354a1a381))).map Grid.toRows)
private def box17503_0_gram620_run0 : Option (Grid 11) := box17503_0_gram620_run0Rows.map Grid.ofRows
private theorem box17503_0_gram620_run0_eq : (box17503_0_gram619_left.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a471a4708387a175a174a19381a0817451a25175a851a887a39183a08354a1a381)) = box17503_0_gram620_run0 := by decide +kernel

private def box17503_0_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram620_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a471a4708387a175a174a19381a0817451))).map Grid.toRows)
private def box17503_0_gram620_run8 : Option (Grid 11) := box17503_0_gram620_run8Rows.map Grid.ofRows
private theorem box17503_0_gram620_run8_eq : (box17503_0_gram620_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a471a4708387a175a174a19381a0817451)) = box17503_0_gram620_run8 := by decide +kernel

private def box17503_0_gram620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram620_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a4))).map Grid.toRows)
private def box17503_0_gram620_run16 : Option (Grid 11) := box17503_0_gram620_run16Rows.map Grid.ofRows
private theorem box17503_0_gram620_run16_eq : (box17503_0_gram620_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a4)) = box17503_0_gram620_run16 := by decide +kernel

private def box17503_0_gram620_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram620_run16.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a1))).map Grid.toRows)
private def box17503_0_gram620_run24 : Option (Grid 11) := box17503_0_gram620_run24Rows.map Grid.ofRows
private theorem box17503_0_gram620_run24_eq : (box17503_0_gram620_run16.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a1)) = box17503_0_gram620_run24 := by decide +kernel

private def box17503_0_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram620_run24.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a251425121a0321021a943a74296))).map Grid.toRows)
private def box17503_0_gram620_run32 : Option (Grid 11) := box17503_0_gram620_run32Rows.map Grid.ofRows
private theorem box17503_0_gram620_run32_eq : (box17503_0_gram620_run24.bind (run row17503Orientation.signs 8 0x9183934292a142a19381a251425121a0321021a943a74296)) = box17503_0_gram620_run32 := by decide +kernel

private def box17503_0_gram620_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram620_run32.bind (run row17503Orientation.signs 4 0x9183934292a142a1))).map Grid.toRows)
private def box17503_0_gram620_run40 : Option (Grid 11) := box17503_0_gram620_run40Rows.map Grid.ofRows
private theorem box17503_0_gram620_run40_eq : (box17503_0_gram620_run32.bind (run row17503Orientation.signs 4 0x9183934292a142a1)) = box17503_0_gram620_run40 := by decide +kernel

private theorem box17503_0_gram620_run : box17503_0_gram619_left.bind (run row17503Orientation.signs 44 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a471a4708387a175a174a19381a0817451a25175a851a887a39183a08354a1a381) = box17503_0_gram620_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a471a4708387a175a174a19381a0817451a25175a851a887a39183a08354a1a381 box17503_0_gram620_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a471a4708387a175a174a19381a0817451 box17503_0_gram620_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a4 box17503_0_gram620_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a1 box17503_0_gram620_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x9183934292a142a19381a251425121a0321021a943a74296 box17503_0_gram620_run32_eq (box17503_0_gram620_run40_eq)))))

def box17503_0_gram620 : Tree 11 := .close 44 0x9183934292a142a19381a251425121a0321021a943a742969276a285728597a4a9749183a07375a174a1a371703182a075a85187a08797a471a4708387a175a174a19381a0817451a25175a851a887a39183a08354a1a381
private theorem box17503_0_gram620_checked : box17503_0_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram619_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram620_run (by decide +kernel)

private def box17503_0_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram619_right.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a174a1938172518731703171a49183708387a1745187a575a154a151a891a451a4))).map Grid.toRows)
private def box17503_0_gram621_run0 : Option (Grid 11) := box17503_0_gram621_run0Rows.map Grid.ofRows
private theorem box17503_0_gram621_run0_eq : (box17503_0_gram619_right.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a174a1938172518731703171a49183708387a1745187a575a154a151a891a451a4)) = box17503_0_gram621_run0 := by decide +kernel

private def box17503_0_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram621_run0.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a174a1938172518731703171a491837083))).map Grid.toRows)
private def box17503_0_gram621_run8 : Option (Grid 11) := box17503_0_gram621_run8Rows.map Grid.ofRows
private theorem box17503_0_gram621_run8_eq : (box17503_0_gram621_run0.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a174a1938172518731703171a491837083)) = box17503_0_gram621_run8 := by decide +kernel

private def box17503_0_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram621_run8.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a1))).map Grid.toRows)
private def box17503_0_gram621_run16 : Option (Grid 11) := box17503_0_gram621_run16Rows.map Grid.ofRows
private theorem box17503_0_gram621_run16_eq : (box17503_0_gram621_run8.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a1)) = box17503_0_gram621_run16 := by decide +kernel

private def box17503_0_gram621_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram621_run16.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1))).map Grid.toRows)
private def box17503_0_gram621_run24 : Option (Grid 11) := box17503_0_gram621_run24Rows.map Grid.ofRows
private theorem box17503_0_gram621_run24_eq : (box17503_0_gram621_run16.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1)) = box17503_0_gram621_run24 := by decide +kernel

private def box17503_0_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram621_run24.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a285))).map Grid.toRows)
private def box17503_0_gram621_run32 : Option (Grid 11) := box17503_0_gram621_run32Rows.map Grid.ofRows
private theorem box17503_0_gram621_run32_eq : (box17503_0_gram621_run24.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a285)) = box17503_0_gram621_run32 := by decide +kernel

private def box17503_0_gram621_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram621_run32.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285))).map Grid.toRows)
private def box17503_0_gram621_run40 : Option (Grid 11) := box17503_0_gram621_run40Rows.map Grid.ofRows
private theorem box17503_0_gram621_run40_eq : (box17503_0_gram621_run32.bind (run row17503Orientation.signs 8 0x409290529542504295a192a142a190a1a94121a942969276a285)) = box17503_0_gram621_run40 := by decide +kernel

private def box17503_0_gram621_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram621_run40.bind (run row17503Orientation.signs 5 0x409290529542504295a1))).map Grid.toRows)
private def box17503_0_gram621_run48 : Option (Grid 11) := box17503_0_gram621_run48Rows.map Grid.ofRows
private theorem box17503_0_gram621_run48_eq : (box17503_0_gram621_run40.bind (run row17503Orientation.signs 5 0x409290529542504295a1)) = box17503_0_gram621_run48 := by decide +kernel

private theorem box17503_0_gram621_run : box17503_0_gram619_right.bind (run row17503Orientation.signs 53 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a174a1938172518731703171a49183708387a1745187a575a154a151a891a451a4) = box17503_0_gram621_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a174a1938172518731703171a49183708387a1745187a575a154a151a891a451a4 box17503_0_gram621_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a174a1938172518731703171a491837083 box17503_0_gram621_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a1 box17503_0_gram621_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1 box17503_0_gram621_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a285 box17503_0_gram621_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x409290529542504295a192a142a190a1a94121a942969276a285 box17503_0_gram621_run40_eq (box17503_0_gram621_run48_eq))))))

def box17503_0_gram621 : Tree 11 := .close 53 0x409290529542504295a192a142a190a1a94121a942969276a285728591a292a182a042a021a09276a2857285904182a0a285a974918354a140a1827075a850a864a75187a08797a475a174a1938172518731703171a49183708387a1745187a575a154a151a891a451a4
private theorem box17503_0_gram621_checked : box17503_0_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram619_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram621_run (by decide +kernel)

def box17503_0_gram619 : Tree 11 := .split 2 0x51a88031 1 10 (103602928984982) box17503_0_gram620 box17503_0_gram621
private theorem box17503_0_gram619_checked : box17503_0_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram617_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram619_run box17503_0_gram619_left_eq box17503_0_gram619_right_eq box17503_0_gram620_checked box17503_0_gram621_checked

def box17503_0_gram617 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram618 box17503_0_gram619
private theorem box17503_0_gram617_checked : box17503_0_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram605_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram617_run box17503_0_gram617_left_eq box17503_0_gram617_right_eq box17503_0_gram618_checked box17503_0_gram619_checked

def box17503_0_gram605 : Tree 11 := .split 1 0xa371 8 10 (-64583784694398) box17503_0_gram606 box17503_0_gram617
theorem box17503_0_gram605_checked : box17503_0_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram604_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram605_run box17503_0_gram605_left_eq box17503_0_gram605_right_eq box17503_0_gram606_checked box17503_0_gram617_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
