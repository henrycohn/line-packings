module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram1068_run : box17503_6_gram1067_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1067_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1067_left

private def box17503_6_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1067_left 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram1068_left : Option (Grid 11) := box17503_6_gram1068_leftRows.map Grid.ofRows
private theorem box17503_6_gram1068_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1067_left 0 0 1 8 (123295766157314) false = box17503_6_gram1068_left := by decide +kernel

private def box17503_6_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1067_left 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram1068_right : Option (Grid 11) := box17503_6_gram1068_rightRows.map Grid.ofRows
private theorem box17503_6_gram1068_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1067_left 0 0 1 8 (123295766157314) true = box17503_6_gram1068_right := by decide +kernel

private def box17503_6_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1068_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram1069_run0 : Option (Grid 11) := box17503_6_gram1069_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1069_run0_eq : (box17503_6_gram1068_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram1069_run0 := by decide +kernel

private theorem box17503_6_gram1069_run : box17503_6_gram1068_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram1069_run0 :=
  box17503_6_gram1069_run0_eq

private def box17503_6_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1069_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1069_left : Option (Grid 11) := box17503_6_gram1069_leftRows.map Grid.ofRows
private theorem box17503_6_gram1069_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1069_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1069_left := by decide +kernel

private def box17503_6_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1069_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1069_right : Option (Grid 11) := box17503_6_gram1069_rightRows.map Grid.ofRows
private theorem box17503_6_gram1069_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1069_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1069_right := by decide +kernel

private def box17503_6_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1069_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081))).map Grid.toRows)
private def box17503_6_gram1070_run0 : Option (Grid 11) := box17503_6_gram1070_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1070_run0_eq : (box17503_6_gram1069_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081)) = box17503_6_gram1070_run0 := by decide +kernel

private theorem box17503_6_gram1070_run : box17503_6_gram1069_left.bind (run row17503Orientation.signs 5 0x904191a451a440a1a081) = box17503_6_gram1070_run0 :=
  box17503_6_gram1070_run0_eq

private def box17503_6_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1070_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram1070_left : Option (Grid 11) := box17503_6_gram1070_leftRows.map Grid.ofRows
private theorem box17503_6_gram1070_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1070_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram1070_left := by decide +kernel

private def box17503_6_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1070_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram1070_right : Option (Grid 11) := box17503_6_gram1070_rightRows.map Grid.ofRows
private theorem box17503_6_gram1070_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1070_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram1070_right := by decide +kernel

private def box17503_6_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1070_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a920a285928582a021a0a28582a095439062605254a1938143819081a25153a851a850a891849084a38184a0))).map Grid.toRows)
private def box17503_6_gram1071_run0 : Option (Grid 11) := box17503_6_gram1071_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1071_run0_eq : (box17503_6_gram1070_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a920a285928582a021a0a28582a095439062605254a1938143819081a25153a851a850a891849084a38184a0)) = box17503_6_gram1071_run0 := by decide +kernel

private def box17503_6_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1071_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a920a285928582a021a0a28582a095439062605254a1938143819081))).map Grid.toRows)
private def box17503_6_gram1071_run8 : Option (Grid 11) := box17503_6_gram1071_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1071_run8_eq : (box17503_6_gram1071_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a920a285928582a021a0a28582a095439062605254a1938143819081)) = box17503_6_gram1071_run8 := by decide +kernel

private def box17503_6_gram1071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1071_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a920a285928582a021a0a285))).map Grid.toRows)
private def box17503_6_gram1071_run16 : Option (Grid 11) := box17503_6_gram1071_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1071_run16_eq : (box17503_6_gram1071_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a980a920a285928582a021a0a285)) = box17503_6_gram1071_run16 := by decide +kernel

private def box17503_6_gram1071_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1071_run16.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_6_gram1071_run24 : Option (Grid 11) := box17503_6_gram1071_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1071_run24_eq : (box17503_6_gram1071_run16.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_6_gram1071_run24 := by decide +kernel

private theorem box17503_6_gram1071_run : box17503_6_gram1070_left.bind (run row17503Orientation.signs 27 0x809490a2905292a1a980a920a285928582a021a0a28582a095439062605254a1938143819081a25153a851a850a891849084a38184a0) = box17503_6_gram1071_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a1a980a920a285928582a021a0a28582a095439062605254a1938143819081a25153a851a850a891849084a38184a0 box17503_6_gram1071_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a980a920a285928582a021a0a28582a095439062605254a1938143819081 box17503_6_gram1071_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a980a920a285928582a021a0a285 box17503_6_gram1071_run16_eq (box17503_6_gram1071_run24_eq)))

def box17503_6_gram1071 : Tree 11 := .close 27 0x809490a2905292a1a980a920a285928582a021a0a28582a095439062605254a1938143819081a25153a851a850a891849084a38184a0
private theorem box17503_6_gram1071_checked : box17503_6_gram1071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1070_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1071_run (by decide +kernel)

private def box17503_6_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1070_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a0a28582a09184a25184a0958051a850a89084a08184a0))).map Grid.toRows)
private def box17503_6_gram1072_run0 : Option (Grid 11) := box17503_6_gram1072_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1072_run0_eq : (box17503_6_gram1070_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a0a28582a09184a25184a0958051a850a89084a08184a0)) = box17503_6_gram1072_run0 := by decide +kernel

private def box17503_6_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1072_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a0a28582a09184))).map Grid.toRows)
private def box17503_6_gram1072_run8 : Option (Grid 11) := box17503_6_gram1072_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1072_run8_eq : (box17503_6_gram1072_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a0a28582a09184)) = box17503_6_gram1072_run8 := by decide +kernel

private def box17503_6_gram1072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1072_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_6_gram1072_run16 : Option (Grid 11) := box17503_6_gram1072_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1072_run16_eq : (box17503_6_gram1072_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_6_gram1072_run16 := by decide +kernel

private theorem box17503_6_gram1072_run : box17503_6_gram1070_right.bind (run row17503Orientation.signs 17 0x8094905292a1a981408121a0a28582a09184a25184a0958051a850a89084a08184a0) = box17503_6_gram1072_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094905292a1a981408121a0a28582a09184a25184a0958051a850a89084a08184a0 box17503_6_gram1072_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905292a1a981408121a0a28582a09184 box17503_6_gram1072_run8_eq (box17503_6_gram1072_run16_eq))

def box17503_6_gram1072 : Tree 11 := .close 17 0x8094905292a1a981408121a0a28582a09184a25184a0958051a850a89084a08184a0
private theorem box17503_6_gram1072_checked : box17503_6_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1070_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1072_run (by decide +kernel)

def box17503_6_gram1070 : Tree 11 := .split 5 0x904191a451a440a1a081 8 10 (-82749342637074) box17503_6_gram1071 box17503_6_gram1072
private theorem box17503_6_gram1070_checked : box17503_6_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1069_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1070_run box17503_6_gram1070_left_eq box17503_6_gram1070_right_eq box17503_6_gram1071_checked box17503_6_gram1072_checked

private def box17503_6_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1069_right.bind (run row17503Orientation.signs 3 0x51a4a081a041))).map Grid.toRows)
private def box17503_6_gram1073_run0 : Option (Grid 11) := box17503_6_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1073_run0_eq : (box17503_6_gram1069_right.bind (run row17503Orientation.signs 3 0x51a4a081a041)) = box17503_6_gram1073_run0 := by decide +kernel

private theorem box17503_6_gram1073_run : box17503_6_gram1069_right.bind (run row17503Orientation.signs 3 0x51a4a081a041) = box17503_6_gram1073_run0 :=
  box17503_6_gram1073_run0_eq

private def box17503_6_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1073_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram1073_left : Option (Grid 11) := box17503_6_gram1073_leftRows.map Grid.ofRows
private theorem box17503_6_gram1073_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1073_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram1073_left := by decide +kernel

private def box17503_6_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1073_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram1073_right : Option (Grid 11) := box17503_6_gram1073_rightRows.map Grid.ofRows
private theorem box17503_6_gram1073_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1073_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram1073_right := by decide +kernel

private def box17503_6_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1073_left.bind (run row17503Orientation.signs 8 0xa285904182a021a0a28591a482a0605254a1a9814081a25153a851a850a884a1a381))).map Grid.toRows)
private def box17503_6_gram1074_run0 : Option (Grid 11) := box17503_6_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1074_run0_eq : (box17503_6_gram1073_left.bind (run row17503Orientation.signs 8 0xa285904182a021a0a28591a482a0605254a1a9814081a25153a851a850a884a1a381)) = box17503_6_gram1074_run0 := by decide +kernel

private def box17503_6_gram1074_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1074_run0.bind (run row17503Orientation.signs 8 0xa285904182a021a0a28591a482a0605254a1))).map Grid.toRows)
private def box17503_6_gram1074_run8 : Option (Grid 11) := box17503_6_gram1074_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1074_run8_eq : (box17503_6_gram1074_run0.bind (run row17503Orientation.signs 8 0xa285904182a021a0a28591a482a0605254a1)) = box17503_6_gram1074_run8 := by decide +kernel

private def box17503_6_gram1074_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1074_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_6_gram1074_run16 : Option (Grid 11) := box17503_6_gram1074_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1074_run16_eq : (box17503_6_gram1074_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_6_gram1074_run16 := by decide +kernel

private theorem box17503_6_gram1074_run : box17503_6_gram1073_left.bind (run row17503Orientation.signs 17 0xa285904182a021a0a28591a482a0605254a1a9814081a25153a851a850a884a1a381) = box17503_6_gram1074_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa285904182a021a0a28591a482a0605254a1a9814081a25153a851a850a884a1a381 box17503_6_gram1074_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa285904182a021a0a28591a482a0605254a1 box17503_6_gram1074_run8_eq (box17503_6_gram1074_run16_eq))

private def box17503_6_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1074_run16 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram1074_left : Option (Grid 11) := box17503_6_gram1074_leftRows.map Grid.ofRows
private theorem box17503_6_gram1074_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1074_run16 0 0 1 8 (110973928951480) false = box17503_6_gram1074_left := by decide +kernel

private def box17503_6_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1074_run16 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram1074_right : Option (Grid 11) := box17503_6_gram1074_rightRows.map Grid.ofRows
private theorem box17503_6_gram1074_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1074_run16 0 0 1 8 (110973928951480) true = box17503_6_gram1074_right := by decide +kernel

private def box17503_6_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1074_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a98121a0a9209285918490849543906284a193814381a08140818031))).map Grid.toRows)
private def box17503_6_gram1075_run0 : Option (Grid 11) := box17503_6_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1075_run0_eq : (box17503_6_gram1074_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a98121a0a9209285918490849543906284a193814381a08140818031)) = box17503_6_gram1075_run0 := by decide +kernel

private def box17503_6_gram1075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1075_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a98121a0a920928591849084))).map Grid.toRows)
private def box17503_6_gram1075_run8 : Option (Grid 11) := box17503_6_gram1075_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1075_run8_eq : (box17503_6_gram1075_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a98121a0a920928591849084)) = box17503_6_gram1075_run8 := by decide +kernel

private def box17503_6_gram1075_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1075_run8.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_6_gram1075_run16 : Option (Grid 11) := box17503_6_gram1075_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1075_run16_eq : (box17503_6_gram1075_run8.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_6_gram1075_run16 := by decide +kernel

private theorem box17503_6_gram1075_run : box17503_6_gram1074_left.bind (run row17503Orientation.signs 18 0x90a2a092905292a1a98121a0a9209285918490849543906284a193814381a08140818031) = box17503_6_gram1075_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90a2a092905292a1a98121a0a9209285918490849543906284a193814381a08140818031 box17503_6_gram1075_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a092905292a1a98121a0a920928591849084 box17503_6_gram1075_run8_eq (box17503_6_gram1075_run16_eq))

def box17503_6_gram1075 : Tree 11 := .close 18 0x90a2a092905292a1a98121a0a9209285918490849543906284a193814381a08140818031
private theorem box17503_6_gram1075_checked : box17503_6_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1074_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1075_run (by decide +kernel)

private def box17503_6_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1074_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8928591849084a9439543906284a192a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_6_gram1076_run0 : Option (Grid 11) := box17503_6_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1076_run0_eq : (box17503_6_gram1074_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8928591849084a9439543906284a192a1a981a38193814381a08140818031)) = box17503_6_gram1076_run0 := by decide +kernel

private def box17503_6_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1076_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8928591849084a9439543906284a1))).map Grid.toRows)
private def box17503_6_gram1076_run8 : Option (Grid 11) := box17503_6_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1076_run8_eq : (box17503_6_gram1076_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1908121a0a92091a8928591849084a9439543906284a1)) = box17503_6_gram1076_run8 := by decide +kernel

private def box17503_6_gram1076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1076_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a1908121a0a920))).map Grid.toRows)
private def box17503_6_gram1076_run16 : Option (Grid 11) := box17503_6_gram1076_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1076_run16_eq : (box17503_6_gram1076_run8.bind (run row17503Orientation.signs 7 0x90a2a092905292a1908121a0a920)) = box17503_6_gram1076_run16 := by decide +kernel

private theorem box17503_6_gram1076_run : box17503_6_gram1074_right.bind (run row17503Orientation.signs 23 0x90a2a092905292a1908121a0a92091a8928591849084a9439543906284a192a1a981a38193814381a08140818031) = box17503_6_gram1076_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2a092905292a1908121a0a92091a8928591849084a9439543906284a192a1a981a38193814381a08140818031 box17503_6_gram1076_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a092905292a1908121a0a92091a8928591849084a9439543906284a1 box17503_6_gram1076_run8_eq (box17503_6_gram1076_run16_eq))

def box17503_6_gram1076 : Tree 11 := .close 23 0x90a2a092905292a1908121a0a92091a8928591849084a9439543906284a192a1a981a38193814381a08140818031
private theorem box17503_6_gram1076_checked : box17503_6_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1074_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1076_run (by decide +kernel)

def box17503_6_gram1074 : Tree 11 := .split 17 0xa285904182a021a0a28591a482a0605254a1a9814081a25153a851a850a884a1a381 1 8 (110973928951480) box17503_6_gram1075 box17503_6_gram1076
private theorem box17503_6_gram1074_checked : box17503_6_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1073_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1074_run box17503_6_gram1074_left_eq box17503_6_gram1074_right_eq box17503_6_gram1075_checked box17503_6_gram1076_checked

private def box17503_6_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1073_right.bind (run row17503Orientation.signs 8 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a28591849084605254a14381904184a082a0a25053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_6_gram1077_run0 : Option (Grid 11) := box17503_6_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1077_run0_eq : (box17503_6_gram1073_right.bind (run row17503Orientation.signs 8 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a28591849084605254a14381904184a082a0a25053a851a850a8918484a140a1a381a081)) = box17503_6_gram1077_run0 := by decide +kernel

private def box17503_6_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1077_run0.bind (run row17503Orientation.signs 8 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a28591849084605254a14381904184a082a0a250))).map Grid.toRows)
private def box17503_6_gram1077_run8 : Option (Grid 11) := box17503_6_gram1077_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1077_run8_eq : (box17503_6_gram1077_run0.bind (run row17503Orientation.signs 8 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a28591849084605254a14381904184a082a0a250)) = box17503_6_gram1077_run8 := by decide +kernel

private def box17503_6_gram1077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1077_run8.bind (run row17503Orientation.signs 8 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a2859184))).map Grid.toRows)
private def box17503_6_gram1077_run16 : Option (Grid 11) := box17503_6_gram1077_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1077_run16_eq : (box17503_6_gram1077_run8.bind (run row17503Orientation.signs 8 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a2859184)) = box17503_6_gram1077_run16 := by decide +kernel

private def box17503_6_gram1077_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1077_run16.bind (run row17503Orientation.signs 8 0xa940a91091a490a4905292a121a0a980a920a285928595439062))).map Grid.toRows)
private def box17503_6_gram1077_run24 : Option (Grid 11) := box17503_6_gram1077_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1077_run24_eq : (box17503_6_gram1077_run16.bind (run row17503Orientation.signs 8 0xa940a91091a490a4905292a121a0a980a920a285928595439062)) = box17503_6_gram1077_run24 := by decide +kernel

private def box17503_6_gram1077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1077_run24.bind (run row17503Orientation.signs 5 0xa940a91091a490a49052))).map Grid.toRows)
private def box17503_6_gram1077_run32 : Option (Grid 11) := box17503_6_gram1077_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1077_run32_eq : (box17503_6_gram1077_run24.bind (run row17503Orientation.signs 5 0xa940a91091a490a49052)) = box17503_6_gram1077_run32 := by decide +kernel

private theorem box17503_6_gram1077_run : box17503_6_gram1073_right.bind (run row17503Orientation.signs 37 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a28591849084605254a14381904184a082a0a25053a851a850a8918484a140a1a381a081) = box17503_6_gram1077_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a28591849084605254a14381904184a082a0a25053a851a850a8918484a140a1a381a081 box17503_6_gram1077_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a28591849084605254a14381904184a082a0a250 box17503_6_gram1077_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a2859184 box17503_6_gram1077_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa940a91091a490a4905292a121a0a980a920a285928595439062 box17503_6_gram1077_run24_eq (box17503_6_gram1077_run32_eq))))

def box17503_6_gram1077 : Tree 11 := .close 37 0xa940a91091a490a4905292a121a0a980a920a28592859543906292a19381908182a021a0a980a28591849084605254a14381904184a082a0a25053a851a850a8918484a140a1a381a081
private theorem box17503_6_gram1077_checked : box17503_6_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1073_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1077_run (by decide +kernel)

def box17503_6_gram1073 : Tree 11 := .split 3 0x51a4a081a041 8 10 (-82749342637074) box17503_6_gram1074 box17503_6_gram1077
private theorem box17503_6_gram1073_checked : box17503_6_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1069_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1073_run box17503_6_gram1073_left_eq box17503_6_gram1073_right_eq box17503_6_gram1074_checked box17503_6_gram1077_checked

def box17503_6_gram1069 : Tree 11 := .split 1 0x8031 1 10 (159067640473903) box17503_6_gram1070 box17503_6_gram1073
private theorem box17503_6_gram1069_checked : box17503_6_gram1069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1068_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1069_run box17503_6_gram1069_left_eq box17503_6_gram1069_right_eq box17503_6_gram1070_checked box17503_6_gram1073_checked

private def box17503_6_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1068_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram1078_run0 : Option (Grid 11) := box17503_6_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1078_run0_eq : (box17503_6_gram1068_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram1078_run0 := by decide +kernel

private theorem box17503_6_gram1078_run : box17503_6_gram1068_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram1078_run0 :=
  box17503_6_gram1078_run0_eq

private def box17503_6_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1078_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1078_left : Option (Grid 11) := box17503_6_gram1078_leftRows.map Grid.ofRows
private theorem box17503_6_gram1078_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1078_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1078_left := by decide +kernel

private def box17503_6_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1078_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1078_right : Option (Grid 11) := box17503_6_gram1078_rightRows.map Grid.ofRows
private theorem box17503_6_gram1078_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1078_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1078_right := by decide +kernel

private def box17503_6_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1078_left.bind (run row17503Orientation.signs 6 0x903191a4a981938191a451a4))).map Grid.toRows)
private def box17503_6_gram1079_run0 : Option (Grid 11) := box17503_6_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1079_run0_eq : (box17503_6_gram1078_left.bind (run row17503Orientation.signs 6 0x903191a4a981938191a451a4)) = box17503_6_gram1079_run0 := by decide +kernel

private theorem box17503_6_gram1079_run : box17503_6_gram1078_left.bind (run row17503Orientation.signs 6 0x903191a4a981938191a451a4) = box17503_6_gram1079_run0 :=
  box17503_6_gram1079_run0_eq

private def box17503_6_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1079_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram1079_left : Option (Grid 11) := box17503_6_gram1079_leftRows.map Grid.ofRows
private theorem box17503_6_gram1079_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1079_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram1079_left := by decide +kernel

private def box17503_6_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1079_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram1079_right : Option (Grid 11) := box17503_6_gram1079_rightRows.map Grid.ofRows
private theorem box17503_6_gram1079_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1079_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram1079_right := by decide +kernel

private def box17503_6_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1079_left.bind (run row17503Orientation.signs 8 0x91a454a1a25153a891a851a884a1a981a381))).map Grid.toRows)
private def box17503_6_gram1080_run0 : Option (Grid 11) := box17503_6_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1080_run0_eq : (box17503_6_gram1079_left.bind (run row17503Orientation.signs 8 0x91a454a1a25153a891a851a884a1a981a381)) = box17503_6_gram1080_run0 := by decide +kernel

private def box17503_6_gram1080_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1080_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_6_gram1080_run8 : Option (Grid 11) := box17503_6_gram1080_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1080_run8_eq : (box17503_6_gram1080_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_6_gram1080_run8 := by decide +kernel

private theorem box17503_6_gram1080_run : box17503_6_gram1079_left.bind (run row17503Orientation.signs 9 0x91a454a1a25153a891a851a884a1a981a381) = box17503_6_gram1080_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a454a1a25153a891a851a884a1a981a381 box17503_6_gram1080_run0_eq (box17503_6_gram1080_run8_eq)

private def box17503_6_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1080_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1080_left : Option (Grid 11) := box17503_6_gram1080_leftRows.map Grid.ofRows
private theorem box17503_6_gram1080_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1080_run8 0 0 1 8 (135617603363148) false = box17503_6_gram1080_left := by decide +kernel

private def box17503_6_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1080_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1080_right : Option (Grid 11) := box17503_6_gram1080_rightRows.map Grid.ofRows
private theorem box17503_6_gram1080_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1080_run8 0 0 1 8 (135617603363148) true = box17503_6_gram1080_right := by decide +kernel

private def box17503_6_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1080_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a985a285a943954393814381408182a050a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1081_run0 : Option (Grid 11) := box17503_6_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1081_run0_eq : (box17503_6_gram1080_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a985a285a943954393814381408182a050a8918484a1a381a0818031)) = box17503_6_gram1081_run0 := by decide +kernel

private def box17503_6_gram1081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1081_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a985a285a943954393814381))).map Grid.toRows)
private def box17503_6_gram1081_run8 : Option (Grid 11) := box17503_6_gram1081_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1081_run8_eq : (box17503_6_gram1081_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a091a8a985a285a943954393814381)) = box17503_6_gram1081_run8 := by decide +kernel

private def box17503_6_gram1081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1081_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_6_gram1081_run16 : Option (Grid 11) := box17503_6_gram1081_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1081_run16_eq : (box17503_6_gram1081_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_6_gram1081_run16 := by decide +kernel

private theorem box17503_6_gram1081_run : box17503_6_gram1080_left.bind (run row17503Orientation.signs 20 0x809490a2905292a121a091a8a985a285a943954393814381408182a050a8918484a1a381a0818031) = box17503_6_gram1081_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a121a091a8a985a285a943954393814381408182a050a8918484a1a381a0818031 box17503_6_gram1081_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a091a8a985a285a943954393814381 box17503_6_gram1081_run8_eq (box17503_6_gram1081_run16_eq))

def box17503_6_gram1081 : Tree 11 := .close 20 0x809490a2905292a121a091a8a985a285a943954393814381408182a050a8918484a1a381a0818031
private theorem box17503_6_gram1081_checked : box17503_6_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1080_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1081_run (by decide +kernel)

private def box17503_6_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1080_right.bind (run row17503Orientation.signs 8 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a25182a0215095a891a851a890a850a8a985a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1082_run0 : Option (Grid 11) := box17503_6_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1082_run0_eq : (box17503_6_gram1080_right.bind (run row17503Orientation.signs 8 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a25182a0215095a891a851a890a850a8a985a943954384a1a38193814381a0818031)) = box17503_6_gram1082_run0 := by decide +kernel

private def box17503_6_gram1082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1082_run0.bind (run row17503Orientation.signs 8 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a25182a0215095a891a851a890a850a8a985))).map Grid.toRows)
private def box17503_6_gram1082_run8 : Option (Grid 11) := box17503_6_gram1082_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1082_run8_eq : (box17503_6_gram1082_run0.bind (run row17503Orientation.signs 8 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a25182a0215095a891a851a890a850a8a985)) = box17503_6_gram1082_run8 := by decide +kernel

private def box17503_6_gram1082_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1082_run8.bind (run row17503Orientation.signs 8 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a251))).map Grid.toRows)
private def box17503_6_gram1082_run16 : Option (Grid 11) := box17503_6_gram1082_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1082_run16_eq : (box17503_6_gram1082_run8.bind (run row17503Orientation.signs 8 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a251)) = box17503_6_gram1082_run16 := by decide +kernel

private def box17503_6_gram1082_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1082_run16.bind (run row17503Orientation.signs 8 0x9052953292a19381908191802130321032a921a995a893a8a985a285))).map Grid.toRows)
private def box17503_6_gram1082_run24 : Option (Grid 11) := box17503_6_gram1082_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1082_run24_eq : (box17503_6_gram1082_run16.bind (run row17503Orientation.signs 8 0x9052953292a19381908191802130321032a921a995a893a8a985a285)) = box17503_6_gram1082_run24 := by decide +kernel

private def box17503_6_gram1082_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1082_run24.bind (run row17503Orientation.signs 6 0x9052953292a1938190819180))).map Grid.toRows)
private def box17503_6_gram1082_run32 : Option (Grid 11) := box17503_6_gram1082_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1082_run32_eq : (box17503_6_gram1082_run24.bind (run row17503Orientation.signs 6 0x9052953292a1938190819180)) = box17503_6_gram1082_run32 := by decide +kernel

private theorem box17503_6_gram1082_run : box17503_6_gram1080_right.bind (run row17503Orientation.signs 38 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a25182a0215095a891a851a890a850a8a985a943954384a1a38193814381a0818031) = box17503_6_gram1082_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a25182a0215095a891a851a890a850a8a985a943954384a1a38193814381a0818031 box17503_6_gram1082_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a25182a0215095a891a851a890a850a8a985 box17503_6_gram1082_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a251 box17503_6_gram1082_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9052953292a19381908191802130321032a921a995a893a8a985a285 box17503_6_gram1082_run24_eq (box17503_6_gram1082_run32_eq))))

def box17503_6_gram1082 : Tree 11 := .close 38 0x9052953292a19381908191802130321032a921a995a893a8a985a28591a4a943905292a1938143819081a25182a0215095a891a851a890a850a8a985a943954384a1a38193814381a0818031
private theorem box17503_6_gram1082_checked : box17503_6_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1080_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1082_run (by decide +kernel)

def box17503_6_gram1080 : Tree 11 := .split 9 0x91a454a1a25153a891a851a884a1a981a381 1 8 (135617603363148) box17503_6_gram1081 box17503_6_gram1082
private theorem box17503_6_gram1080_checked : box17503_6_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1079_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1080_run box17503_6_gram1080_left_eq box17503_6_gram1080_right_eq box17503_6_gram1081_checked box17503_6_gram1082_checked

private def box17503_6_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1079_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_6_gram1083_run0 : Option (Grid 11) := box17503_6_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1083_run0_eq : (box17503_6_gram1079_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a381a081)) = box17503_6_gram1083_run0 := by decide +kernel

private def box17503_6_gram1083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1083_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_6_gram1083_run8 : Option (Grid 11) := box17503_6_gram1083_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1083_run8_eq : (box17503_6_gram1083_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_6_gram1083_run8 := by decide +kernel

private theorem box17503_6_gram1083_run : box17503_6_gram1079_right.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a381a081) = box17503_6_gram1083_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a381a081 box17503_6_gram1083_run0_eq (box17503_6_gram1083_run8_eq)

private def box17503_6_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1083_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1083_left : Option (Grid 11) := box17503_6_gram1083_leftRows.map Grid.ofRows
private theorem box17503_6_gram1083_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1083_run8 0 0 1 8 (135617603363148) false = box17503_6_gram1083_left := by decide +kernel

private def box17503_6_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1083_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1083_right : Option (Grid 11) := box17503_6_gram1083_rightRows.map Grid.ofRows
private theorem box17503_6_gram1083_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1083_run8 0 0 1 8 (135617603363148) true = box17503_6_gram1083_right := by decide +kernel

private def box17503_6_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1083_left.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a1a9819081408182a021a050a891849084954384a14381a08140818031))).map Grid.toRows)
private def box17503_6_gram1084_run0 : Option (Grid 11) := box17503_6_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1084_run0_eq : (box17503_6_gram1083_left.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a1a9819081408182a021a050a891849084954384a14381a08140818031)) = box17503_6_gram1084_run0 := by decide +kernel

private def box17503_6_gram1084_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1084_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a1a9819081408182a021a050a8))).map Grid.toRows)
private def box17503_6_gram1084_run8 : Option (Grid 11) := box17503_6_gram1084_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1084_run8_eq : (box17503_6_gram1084_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a1a9819081408182a021a050a8)) = box17503_6_gram1084_run8 := by decide +kernel

private def box17503_6_gram1084_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1084_run8.bind (run row17503Orientation.signs 4 0xa940a9204098a285))).map Grid.toRows)
private def box17503_6_gram1084_run16 : Option (Grid 11) := box17503_6_gram1084_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1084_run16_eq : (box17503_6_gram1084_run8.bind (run row17503Orientation.signs 4 0xa940a9204098a285)) = box17503_6_gram1084_run16 := by decide +kernel

private theorem box17503_6_gram1084_run : box17503_6_gram1083_left.bind (run row17503Orientation.signs 20 0xa940a9204098a285905292a1a9819081408182a021a050a891849084954384a14381a08140818031) = box17503_6_gram1084_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa940a9204098a285905292a1a9819081408182a021a050a891849084954384a14381a08140818031 box17503_6_gram1084_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa940a9204098a285905292a1a9819081408182a021a050a8 box17503_6_gram1084_run8_eq (box17503_6_gram1084_run16_eq))

def box17503_6_gram1084 : Tree 11 := .close 20 0xa940a9204098a285905292a1a9819081408182a021a050a891849084954384a14381a08140818031
private theorem box17503_6_gram1084_checked : box17503_6_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1083_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1084_run (by decide +kernel)

private def box17503_6_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1083_right.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a021a093a853a850a891849084a943954384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1085_run0 : Option (Grid 11) := box17503_6_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1085_run0_eq : (box17503_6_gram1083_right.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a021a093a853a850a891849084a943954384a140a1a981a38193814381a0818031)) = box17503_6_gram1085_run0 := by decide +kernel

private def box17503_6_gram1085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1085_run0.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a021a093a853a850a891849084a9439543))).map Grid.toRows)
private def box17503_6_gram1085_run8 : Option (Grid 11) := box17503_6_gram1085_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1085_run8_eq : (box17503_6_gram1085_run0.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a021a093a853a850a891849084a9439543)) = box17503_6_gram1085_run8 := by decide +kernel

private def box17503_6_gram1085_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1085_run8.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a0))).map Grid.toRows)
private def box17503_6_gram1085_run16 : Option (Grid 11) := box17503_6_gram1085_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1085_run16_eq : (box17503_6_gram1085_run8.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a0)) = box17503_6_gram1085_run16 := by decide +kernel

private def box17503_6_gram1085_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1085_run16.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a8a985))).map Grid.toRows)
private def box17503_6_gram1085_run24 : Option (Grid 11) := box17503_6_gram1085_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1085_run24_eq : (box17503_6_gram1085_run16.bind (run row17503Orientation.signs 8 0xa92191802130321032a921a993a8a985)) = box17503_6_gram1085_run24 := by decide +kernel

private theorem box17503_6_gram1085_run : box17503_6_gram1083_right.bind (run row17503Orientation.signs 32 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a021a093a853a850a891849084a943954384a140a1a981a38193814381a0818031) = box17503_6_gram1085_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a021a093a853a850a891849084a943954384a140a1a981a38193814381a0818031 box17503_6_gram1085_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a021a093a853a850a891849084a9439543 box17503_6_gram1085_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a0 box17503_6_gram1085_run16_eq (box17503_6_gram1085_run24_eq)))

def box17503_6_gram1085 : Tree 11 := .close 32 0xa92191802130321032a921a993a8a985a285a943954391a2905292a1438182a021a093a853a850a891849084a943954384a140a1a981a38193814381a0818031
private theorem box17503_6_gram1085_checked : box17503_6_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1083_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1085_run (by decide +kernel)

def box17503_6_gram1083 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a381a081 1 8 (135617603363148) box17503_6_gram1084 box17503_6_gram1085
private theorem box17503_6_gram1083_checked : box17503_6_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1079_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1083_run box17503_6_gram1083_left_eq box17503_6_gram1083_right_eq box17503_6_gram1084_checked box17503_6_gram1085_checked

def box17503_6_gram1079 : Tree 11 := .split 6 0x903191a4a981938191a451a4 8 10 (-82749342637074) box17503_6_gram1080 box17503_6_gram1083
private theorem box17503_6_gram1079_checked : box17503_6_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1078_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1079_run box17503_6_gram1079_left_eq box17503_6_gram1079_right_eq box17503_6_gram1080_checked box17503_6_gram1083_checked

private def box17503_6_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1078_right.bind (run row17503Orientation.signs 3 0x91a451a49381))).map Grid.toRows)
private def box17503_6_gram1086_run0 : Option (Grid 11) := box17503_6_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1086_run0_eq : (box17503_6_gram1078_right.bind (run row17503Orientation.signs 3 0x91a451a49381)) = box17503_6_gram1086_run0 := by decide +kernel

private theorem box17503_6_gram1086_run : box17503_6_gram1078_right.bind (run row17503Orientation.signs 3 0x91a451a49381) = box17503_6_gram1086_run0 :=
  box17503_6_gram1086_run0_eq

private def box17503_6_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1086_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram1086_left : Option (Grid 11) := box17503_6_gram1086_leftRows.map Grid.ofRows
private theorem box17503_6_gram1086_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1086_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram1086_left := by decide +kernel

private def box17503_6_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1086_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram1086_right : Option (Grid 11) := box17503_6_gram1086_rightRows.map Grid.ofRows
private theorem box17503_6_gram1086_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1086_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram1086_right := by decide +kernel

private def box17503_6_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1086_left.bind (run row17503Orientation.signs 8 0x54a153a891a451a4504354a14381a371a941903153a891a851a8718387a184a140a1a381))).map Grid.toRows)
private def box17503_6_gram1087_run0 : Option (Grid 11) := box17503_6_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1087_run0_eq : (box17503_6_gram1086_left.bind (run row17503Orientation.signs 8 0x54a153a891a451a4504354a14381a371a941903153a891a851a8718387a184a140a1a381)) = box17503_6_gram1087_run0 := by decide +kernel

private def box17503_6_gram1087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1087_run0.bind (run row17503Orientation.signs 8 0x54a153a891a451a4504354a14381a371a9419031))).map Grid.toRows)
private def box17503_6_gram1087_run8 : Option (Grid 11) := box17503_6_gram1087_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1087_run8_eq : (box17503_6_gram1087_run0.bind (run row17503Orientation.signs 8 0x54a153a891a451a4504354a14381a371a9419031)) = box17503_6_gram1087_run8 := by decide +kernel

private def box17503_6_gram1087_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1087_run8.bind (run row17503Orientation.signs 2 0x54a153a8))).map Grid.toRows)
private def box17503_6_gram1087_run16 : Option (Grid 11) := box17503_6_gram1087_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1087_run16_eq : (box17503_6_gram1087_run8.bind (run row17503Orientation.signs 2 0x54a153a8)) = box17503_6_gram1087_run16 := by decide +kernel

private theorem box17503_6_gram1087_run : box17503_6_gram1086_left.bind (run row17503Orientation.signs 18 0x54a153a891a451a4504354a14381a371a941903153a891a851a8718387a184a140a1a381) = box17503_6_gram1087_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x54a153a891a451a4504354a14381a371a941903153a891a851a8718387a184a140a1a381 box17503_6_gram1087_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x54a153a891a451a4504354a14381a371a9419031 box17503_6_gram1087_run8_eq (box17503_6_gram1087_run16_eq))

private def box17503_6_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1087_run16 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1087_left : Option (Grid 11) := box17503_6_gram1087_leftRows.map Grid.ofRows
private theorem box17503_6_gram1087_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1087_run16 0 0 1 8 (135617603363148) false = box17503_6_gram1087_left := by decide +kernel

private def box17503_6_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1087_run16 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1087_right : Option (Grid 11) := box17503_6_gram1087_rightRows.map Grid.ofRows
private theorem box17503_6_gram1087_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1087_run16 0 0 1 8 (135617603363148) true = box17503_6_gram1087_right := by decide +kernel

private def box17503_6_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1087_left.bind (run row17503Orientation.signs 8 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0a250215095a853a851a890a850a891a4a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1088_run0 : Option (Grid 11) := box17503_6_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1088_run0_eq : (box17503_6_gram1087_left.bind (run row17503Orientation.signs 8 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0a250215095a853a851a890a850a891a4a943954384a1a38193814381a0818031)) = box17503_6_gram1088_run0 := by decide +kernel

private def box17503_6_gram1088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1088_run0.bind (run row17503Orientation.signs 8 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0a250215095a853a851a890a850a891a4))).map Grid.toRows)
private def box17503_6_gram1088_run8 : Option (Grid 11) := box17503_6_gram1088_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1088_run8_eq : (box17503_6_gram1088_run0.bind (run row17503Orientation.signs 8 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0a250215095a853a851a890a850a891a4)) = box17503_6_gram1088_run8 := by decide +kernel

private def box17503_6_gram1088_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1088_run8.bind (run row17503Orientation.signs 8 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0))).map Grid.toRows)
private def box17503_6_gram1088_run16 : Option (Grid 11) := box17503_6_gram1088_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1088_run16_eq : (box17503_6_gram1088_run8.bind (run row17503Orientation.signs 8 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0)) = box17503_6_gram1088_run16 := by decide +kernel

private def box17503_6_gram1088_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1088_run16.bind (run row17503Orientation.signs 8 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052))).map Grid.toRows)
private def box17503_6_gram1088_run24 : Option (Grid 11) := box17503_6_gram1088_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1088_run24_eq : (box17503_6_gram1088_run16.bind (run row17503Orientation.signs 8 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052)) = box17503_6_gram1088_run24 := by decide +kernel

private def box17503_6_gram1088_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1088_run24.bind (run row17503Orientation.signs 8 0x80648493869260929352905292a191802130321032a9))).map Grid.toRows)
private def box17503_6_gram1088_run32 : Option (Grid 11) := box17503_6_gram1088_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1088_run32_eq : (box17503_6_gram1088_run24.bind (run row17503Orientation.signs 8 0x80648493869260929352905292a191802130321032a9)) = box17503_6_gram1088_run32 := by decide +kernel

private def box17503_6_gram1088_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1088_run32.bind (run row17503Orientation.signs 3 0x806484938692))).map Grid.toRows)
private def box17503_6_gram1088_run40 : Option (Grid 11) := box17503_6_gram1088_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1088_run40_eq : (box17503_6_gram1088_run32.bind (run row17503Orientation.signs 3 0x806484938692)) = box17503_6_gram1088_run40 := by decide +kernel

private theorem box17503_6_gram1088_run : box17503_6_gram1087_left.bind (run row17503Orientation.signs 43 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0a250215095a853a851a890a850a891a4a943954384a1a38193814381a0818031) = box17503_6_gram1088_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0a250215095a853a851a890a850a891a4a943954384a1a38193814381a0818031 box17503_6_gram1088_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0a250215095a853a851a890a850a891a4 box17503_6_gram1088_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0 box17503_6_gram1088_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052 box17503_6_gram1088_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x80648493869260929352905292a191802130321032a9 box17503_6_gram1088_run32_eq (box17503_6_gram1088_run40_eq)))))

def box17503_6_gram1088 : Tree 11 := .close 43 0x80648493869260929352905292a191802130321032a921a995a893a8a985a28591a4a9439052605292a19381438190814081a25182a0a250215095a853a851a890a850a891a4a943954384a1a38193814381a0818031
private theorem box17503_6_gram1088_checked : box17503_6_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1087_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1088_run (by decide +kernel)

private def box17503_6_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1087_right.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a891a851a850a8a98591a495a37183a94387a184a18491a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1089_run0 : Option (Grid 11) := box17503_6_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1089_run0_eq : (box17503_6_gram1087_right.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a891a851a850a8a98591a495a37183a94387a184a18491a38193814381a0818031)) = box17503_6_gram1089_run0 := by decide +kernel

private def box17503_6_gram1089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1089_run0.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a891a851a850a8a98591a495a37183a943))).map Grid.toRows)
private def box17503_6_gram1089_run8 : Option (Grid 11) := box17503_6_gram1089_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1089_run8_eq : (box17503_6_gram1089_run0.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a891a851a850a8a98591a495a37183a943)) = box17503_6_gram1089_run8 := by decide +kernel

private def box17503_6_gram1089_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1089_run8.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a8))).map Grid.toRows)
private def box17503_6_gram1089_run16 : Option (Grid 11) := box17503_6_gram1089_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1089_run16_eq : (box17503_6_gram1089_run8.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a8)) = box17503_6_gram1089_run16 := by decide +kernel

private def box17503_6_gram1089_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1089_run16.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a8))).map Grid.toRows)
private def box17503_6_gram1089_run24 : Option (Grid 11) := box17503_6_gram1089_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1089_run24_eq : (box17503_6_gram1089_run16.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a8)) = box17503_6_gram1089_run24 := by decide +kernel

private def box17503_6_gram1089_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1089_run24.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121802130321051988295))).map Grid.toRows)
private def box17503_6_gram1089_run32 : Option (Grid 11) := box17503_6_gram1089_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1089_run32_eq : (box17503_6_gram1089_run24.bind (run row17503Orientation.signs 8 0x905292a19081a251a941903121802130321051988295)) = box17503_6_gram1089_run32 := by decide +kernel

private def box17503_6_gram1089_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1089_run32.bind (run row17503Orientation.signs 3 0x905292a19081))).map Grid.toRows)
private def box17503_6_gram1089_run40 : Option (Grid 11) := box17503_6_gram1089_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1089_run40_eq : (box17503_6_gram1089_run32.bind (run row17503Orientation.signs 3 0x905292a19081)) = box17503_6_gram1089_run40 := by decide +kernel

private theorem box17503_6_gram1089_run : box17503_6_gram1087_right.bind (run row17503Orientation.signs 43 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a891a851a850a8a98591a495a37183a94387a184a18491a38193814381a0818031) = box17503_6_gram1089_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a891a851a850a8a98591a495a37183a94387a184a18491a38193814381a0818031 box17503_6_gram1089_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a891a851a850a8a98591a495a37183a943 box17503_6_gram1089_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a8 box17503_6_gram1089_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a8 box17503_6_gram1089_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a19081a251a941903121802130321051988295 box17503_6_gram1089_run32_eq (box17503_6_gram1089_run40_eq)))))

def box17503_6_gram1089 : Tree 11 := .close 43 0x905292a19081a251a941903121802130321051988295329591a492a3a2512150321095a853a85198a985a94393814381a371215095a891a851a850a8a98591a495a37183a94387a184a18491a38193814381a0818031
private theorem box17503_6_gram1089_checked : box17503_6_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1087_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1089_run (by decide +kernel)

def box17503_6_gram1087 : Tree 11 := .split 18 0x54a153a891a451a4504354a14381a371a941903153a891a851a8718387a184a140a1a381 1 8 (135617603363148) box17503_6_gram1088 box17503_6_gram1089
private theorem box17503_6_gram1087_checked : box17503_6_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1086_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1087_run box17503_6_gram1087_left_eq box17503_6_gram1087_right_eq box17503_6_gram1088_checked box17503_6_gram1089_checked

private def box17503_6_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1086_right.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381))).map Grid.toRows)
private def box17503_6_gram1090_run0 : Option (Grid 11) := box17503_6_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1090_run0_eq : (box17503_6_gram1086_right.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381)) = box17503_6_gram1090_run0 := by decide +kernel

private theorem box17503_6_gram1090_run : box17503_6_gram1086_right.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381) = box17503_6_gram1090_run0 :=
  box17503_6_gram1090_run0_eq

private def box17503_6_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1090_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1090_left : Option (Grid 11) := box17503_6_gram1090_leftRows.map Grid.ofRows
private theorem box17503_6_gram1090_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1090_run0 0 0 1 8 (135617603363148) false = box17503_6_gram1090_left := by decide +kernel

private def box17503_6_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1090_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1090_right : Option (Grid 11) := box17503_6_gram1090_rightRows.map Grid.ofRows
private theorem box17503_6_gram1090_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1090_run0 0 0 1 8 (135617603363148) true = box17503_6_gram1090_right := by decide +kernel

private def box17503_6_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1090_left.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a985a28591a4a94395434381408182a0a25093a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1091_run0 : Option (Grid 11) := box17503_6_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1091_run0_eq : (box17503_6_gram1090_left.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a985a28591a4a94395434381408182a0a25093a850a8a94384a1a981a38193814381a0818031)) = box17503_6_gram1091_run0 := by decide +kernel

private def box17503_6_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1091_run0.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a985a28591a4a94395434381408182a0a25093a850a8))).map Grid.toRows)
private def box17503_6_gram1091_run8 : Option (Grid 11) := box17503_6_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1091_run8_eq : (box17503_6_gram1091_run0.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a985a28591a4a94395434381408182a0a25093a850a8)) = box17503_6_gram1091_run8 := by decide +kernel

private def box17503_6_gram1091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1091_run8.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a985a28591a4))).map Grid.toRows)
private def box17503_6_gram1091_run16 : Option (Grid 11) := box17503_6_gram1091_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1091_run16_eq : (box17503_6_gram1091_run8.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a985a28591a4)) = box17503_6_gram1091_run16 := by decide +kernel

private def box17503_6_gram1091_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1091_run16.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_6_gram1091_run24 : Option (Grid 11) := box17503_6_gram1091_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1091_run24_eq : (box17503_6_gram1091_run16.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_6_gram1091_run24 := by decide +kernel

private theorem box17503_6_gram1091_run : box17503_6_gram1090_left.bind (run row17503Orientation.signs 26 0x8094905292a1213032a995a893a8a985a28591a4a94395434381408182a0a25093a850a8a94384a1a981a38193814381a0818031) = box17503_6_gram1091_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8094905292a1213032a995a893a8a985a28591a4a94395434381408182a0a25093a850a8a94384a1a981a38193814381a0818031 box17503_6_gram1091_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905292a1213032a995a893a8a985a28591a4a94395434381408182a0a25093a850a8 box17503_6_gram1091_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a1213032a995a893a8a985a28591a4 box17503_6_gram1091_run16_eq (box17503_6_gram1091_run24_eq)))

def box17503_6_gram1091 : Tree 11 := .close 26 0x8094905292a1213032a995a893a8a985a28591a4a94395434381408182a0a25093a850a8a94384a1a981a38193814381a0818031
private theorem box17503_6_gram1091_checked : box17503_6_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1090_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1091_run (by decide +kernel)

private def box17503_6_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1090_right.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a9439381438182a0a250215095a891a850a891a4a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1092_run0 : Option (Grid 11) := box17503_6_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1092_run0_eq : (box17503_6_gram1090_right.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a9439381438182a0a250215095a891a850a891a4a943954384a1a981a38193814381a0818031)) = box17503_6_gram1092_run0 := by decide +kernel

private def box17503_6_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1092_run0.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a9439381438182a0a250215095a891a850a891a4a943))).map Grid.toRows)
private def box17503_6_gram1092_run8 : Option (Grid 11) := box17503_6_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1092_run8_eq : (box17503_6_gram1092_run0.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a9439381438182a0a250215095a891a850a891a4a943)) = box17503_6_gram1092_run8 := by decide +kernel

private def box17503_6_gram1092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1092_run8.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a94393814381))).map Grid.toRows)
private def box17503_6_gram1092_run16 : Option (Grid 11) := box17503_6_gram1092_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1092_run16_eq : (box17503_6_gram1092_run8.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a94393814381)) = box17503_6_gram1092_run16 := by decide +kernel

private def box17503_6_gram1092_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1092_run16.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a02130321032a9))).map Grid.toRows)
private def box17503_6_gram1092_run24 : Option (Grid 11) := box17503_6_gram1092_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1092_run24_eq : (box17503_6_gram1092_run16.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a02130321032a9)) = box17503_6_gram1092_run24 := by decide +kernel

private def box17503_6_gram1092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1092_run24.bind (run row17503Orientation.signs 3 0x321032a82198))).map Grid.toRows)
private def box17503_6_gram1092_run32 : Option (Grid 11) := box17503_6_gram1092_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1092_run32_eq : (box17503_6_gram1092_run24.bind (run row17503Orientation.signs 3 0x321032a82198)) = box17503_6_gram1092_run32 := by decide +kernel

private theorem box17503_6_gram1092_run : box17503_6_gram1090_right.bind (run row17503Orientation.signs 35 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a9439381438182a0a250215095a891a850a891a4a943954384a1a981a38193814381a0818031) = box17503_6_gram1092_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a9439381438182a0a250215095a891a850a891a4a943954384a1a981a38193814381a0818031 box17503_6_gram1092_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a9439381438182a0a250215095a891a850a891a4a943 box17503_6_gram1092_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a94393814381 box17503_6_gram1092_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a821988295a285928591a482a02130321032a9 box17503_6_gram1092_run24_eq (box17503_6_gram1092_run32_eq))))

def box17503_6_gram1092 : Tree 11 := .close 35 0x321032a821988295a285928591a482a02130321032a995a893a891a8a985a285a9439381438182a0a250215095a891a850a891a4a943954384a1a981a38193814381a0818031
private theorem box17503_6_gram1092_checked : box17503_6_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1090_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1092_run (by decide +kernel)

def box17503_6_gram1090 : Tree 11 := .split 6 0x54a153a891a851a884a1a381 1 8 (135617603363148) box17503_6_gram1091 box17503_6_gram1092
private theorem box17503_6_gram1090_checked : box17503_6_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1086_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1090_run box17503_6_gram1090_left_eq box17503_6_gram1090_right_eq box17503_6_gram1091_checked box17503_6_gram1092_checked

def box17503_6_gram1086 : Tree 11 := .split 3 0x91a451a49381 8 10 (-82749342637074) box17503_6_gram1087 box17503_6_gram1090
private theorem box17503_6_gram1086_checked : box17503_6_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1078_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1086_run box17503_6_gram1086_left_eq box17503_6_gram1086_right_eq box17503_6_gram1087_checked box17503_6_gram1090_checked

def box17503_6_gram1078 : Tree 11 := .split 1 0x8031 1 10 (159067640473903) box17503_6_gram1079 box17503_6_gram1086
private theorem box17503_6_gram1078_checked : box17503_6_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1068_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1078_run box17503_6_gram1078_left_eq box17503_6_gram1078_right_eq box17503_6_gram1079_checked box17503_6_gram1086_checked

def box17503_6_gram1068 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram1069 box17503_6_gram1078
theorem box17503_6_gram1068_checked : box17503_6_gram1068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1067_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1068_run box17503_6_gram1068_left_eq box17503_6_gram1068_right_eq box17503_6_gram1069_checked box17503_6_gram1078_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
