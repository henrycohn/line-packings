module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram137_run : box17503_14_gram125_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram125_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram125_right

private def box17503_14_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram125_right 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram137_left : Option (Grid 11) := box17503_14_gram137_leftRows.map Grid.ofRows
private theorem box17503_14_gram137_left_eq : splitChild? row17503Orientation.signs box17503_14_gram125_right 0 0 8 10 (-126695877778564) false = box17503_14_gram137_left := by decide +kernel

private def box17503_14_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram125_right 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram137_right : Option (Grid 11) := box17503_14_gram137_rightRows.map Grid.ofRows
private theorem box17503_14_gram137_right_eq : splitChild? row17503Orientation.signs box17503_14_gram125_right 0 0 8 10 (-126695877778564) true = box17503_14_gram137_right := by decide +kernel

private def box17503_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram137_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram138_run0 : Option (Grid 11) := box17503_14_gram138_run0Rows.map Grid.ofRows
private theorem box17503_14_gram138_run0_eq : (box17503_14_gram137_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram138_run0 := by decide +kernel

private theorem box17503_14_gram138_run : box17503_14_gram137_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_14_gram138_run0 :=
  box17503_14_gram138_run0_eq

private def box17503_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram138_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram138_left : Option (Grid 11) := box17503_14_gram138_leftRows.map Grid.ofRows
private theorem box17503_14_gram138_left_eq : splitChild? row17503Orientation.signs box17503_14_gram138_run0 0 0 1 8 (176708850399454) false = box17503_14_gram138_left := by decide +kernel

private def box17503_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram138_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram138_right : Option (Grid 11) := box17503_14_gram138_rightRows.map Grid.ofRows
private theorem box17503_14_gram138_right_eq : splitChild? row17503Orientation.signs box17503_14_gram138_run0 0 0 1 8 (176708850399454) true = box17503_14_gram138_right := by decide +kernel

private def box17503_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram138_left.bind (run row17503Orientation.signs 4 0xa041403143818031))).map Grid.toRows)
private def box17503_14_gram139_run0 : Option (Grid 11) := box17503_14_gram139_run0Rows.map Grid.ofRows
private theorem box17503_14_gram139_run0_eq : (box17503_14_gram138_left.bind (run row17503Orientation.signs 4 0xa041403143818031)) = box17503_14_gram139_run0 := by decide +kernel

private theorem box17503_14_gram139_run : box17503_14_gram138_left.bind (run row17503Orientation.signs 4 0xa041403143818031) = box17503_14_gram139_run0 :=
  box17503_14_gram139_run0_eq

private def box17503_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram139_run0 0 0 1 10 (40397740279893) false).map Grid.toRows)
private def box17503_14_gram139_left : Option (Grid 11) := box17503_14_gram139_leftRows.map Grid.ofRows
private theorem box17503_14_gram139_left_eq : splitChild? row17503Orientation.signs box17503_14_gram139_run0 0 0 1 10 (40397740279893) false = box17503_14_gram139_left := by decide +kernel

private def box17503_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram139_run0 0 0 1 10 (40397740279893) true).map Grid.toRows)
private def box17503_14_gram139_right : Option (Grid 11) := box17503_14_gram139_rightRows.map Grid.ofRows
private theorem box17503_14_gram139_right_eq : splitChild? row17503Orientation.signs box17503_14_gram139_run0 0 0 1 10 (40397740279893) true = box17503_14_gram139_right := by decide +kernel

private def box17503_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram139_left.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a1978151a85187708387a175a1512075a851a850a8918487a384a1a981a381a081a041))).map Grid.toRows)
private def box17503_14_gram140_run0 : Option (Grid 11) := box17503_14_gram140_run0Rows.map Grid.ofRows
private theorem box17503_14_gram140_run0_eq : (box17503_14_gram139_left.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a1978151a85187708387a175a1512075a851a850a8918487a384a1a981a381a081a041)) = box17503_14_gram140_run0 := by decide +kernel

private def box17503_14_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram140_run0.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a1978151a85187708387a175a1512075a851a8))).map Grid.toRows)
private def box17503_14_gram140_run8 : Option (Grid 11) := box17503_14_gram140_run8Rows.map Grid.ofRows
private theorem box17503_14_gram140_run8_eq : (box17503_14_gram140_run0.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a1978151a85187708387a175a1512075a851a8)) = box17503_14_gram140_run8 := by decide +kernel

private def box17503_14_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram140_run8.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a19781))).map Grid.toRows)
private def box17503_14_gram140_run16 : Option (Grid 11) := box17503_14_gram140_run16Rows.map Grid.ofRows
private theorem box17503_14_gram140_run16_eq : (box17503_14_gram140_run8.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a19781)) = box17503_14_gram140_run16 := by decide +kernel

private def box17503_14_gram140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram140_run16.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a251))).map Grid.toRows)
private def box17503_14_gram140_run24 : Option (Grid 11) := box17503_14_gram140_run24Rows.map Grid.ofRows
private theorem box17503_14_gram140_run24_eq : (box17503_14_gram140_run16.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a251)) = box17503_14_gram140_run24 := by decide +kernel

private def box17503_14_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram140_run24.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a0))).map Grid.toRows)
private def box17503_14_gram140_run32 : Option (Grid 11) := box17503_14_gram140_run32Rows.map Grid.ofRows
private theorem box17503_14_gram140_run32_eq : (box17503_14_gram140_run24.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a0)) = box17503_14_gram140_run32 := by decide +kernel

private def box17503_14_gram140_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram140_run32.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a941))).map Grid.toRows)
private def box17503_14_gram140_run40 : Option (Grid 11) := box17503_14_gram140_run40Rows.map Grid.ofRows
private theorem box17503_14_gram140_run40_eq : (box17503_14_gram140_run32.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a941)) = box17503_14_gram140_run40 := by decide +kernel

private def box17503_14_gram140_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram140_run40.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a95087))).map Grid.toRows)
private def box17503_14_gram140_run48 : Option (Grid 11) := box17503_14_gram140_run48Rows.map Grid.ofRows
private theorem box17503_14_gram140_run48_eq : (box17503_14_gram140_run40.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a95087)) = box17503_14_gram140_run48 := by decide +kernel

private theorem box17503_14_gram140_run : box17503_14_gram139_left.bind (run row17503Orientation.signs 56 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a1978151a85187708387a175a1512075a851a850a8918487a384a1a981a381a081a041) = box17503_14_gram140_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a1978151a85187708387a175a1512075a851a850a8918487a384a1a981a381a081a041 box17503_14_gram140_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a1978151a85187708387a175a1512075a851a8 box17503_14_gram140_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a19781 box17503_14_gram140_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a251 box17503_14_gram140_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a0 box17503_14_gram140_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a941 box17503_14_gram140_run40_eq (box17503_14_gram140_run48_eq))))))

def box17503_14_gram140 : Tree 11 := .close 56 0x92a1a251a941a92121a0512021a950879276a28591a2976297a192a172a1a94182a021a09276a28591a272a1a25182a021a09276a28572a1a25182a021a0a25121a0518775a1a2515187a07375a1978151a85187708387a175a1512075a851a850a8918487a384a1a981a381a081a041
private theorem box17503_14_gram140_checked : box17503_14_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram139_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram140_run (by decide +kernel)

private theorem box17503_14_gram141_run : box17503_14_gram139_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram139_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram139_right

private def box17503_14_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram139_right 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram141_left : Option (Grid 11) := box17503_14_gram141_leftRows.map Grid.ofRows
private theorem box17503_14_gram141_left_eq : splitChild? row17503Orientation.signs box17503_14_gram139_right 0 0 8 10 (-139024183135517) false = box17503_14_gram141_left := by decide +kernel

private def box17503_14_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram139_right 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram141_right : Option (Grid 11) := box17503_14_gram141_rightRows.map Grid.ofRows
private theorem box17503_14_gram141_right_eq : splitChild? row17503Orientation.signs box17503_14_gram139_right 0 0 8 10 (-139024183135517) true = box17503_14_gram141_right := by decide +kernel

private def box17503_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram141_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a075a1a25151a8518397a153a8a984918484a1a381a081))).map Grid.toRows)
private def box17503_14_gram142_run0 : Option (Grid 11) := box17503_14_gram142_run0Rows.map Grid.ofRows
private theorem box17503_14_gram142_run0_eq : (box17503_14_gram141_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a075a1a25151a8518397a153a8a984918484a1a381a081)) = box17503_14_gram142_run0 := by decide +kernel

private def box17503_14_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram142_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a075a1a25151a8))).map Grid.toRows)
private def box17503_14_gram142_run8 : Option (Grid 11) := box17503_14_gram142_run8Rows.map Grid.ofRows
private theorem box17503_14_gram142_run8_eq : (box17503_14_gram142_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a075a1a25151a8)) = box17503_14_gram142_run8 := by decide +kernel

private def box17503_14_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram142_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276))).map Grid.toRows)
private def box17503_14_gram142_run16 : Option (Grid 11) := box17503_14_gram142_run16Rows.map Grid.ofRows
private theorem box17503_14_gram142_run16_eq : (box17503_14_gram142_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276)) = box17503_14_gram142_run16 := by decide +kernel

private def box17503_14_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram142_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a0))).map Grid.toRows)
private def box17503_14_gram142_run24 : Option (Grid 11) := box17503_14_gram142_run24Rows.map Grid.ofRows
private theorem box17503_14_gram142_run24_eq : (box17503_14_gram142_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a0)) = box17503_14_gram142_run24 := by decide +kernel

private def box17503_14_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram142_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a072969276a285))).map Grid.toRows)
private def box17503_14_gram142_run32 : Option (Grid 11) := box17503_14_gram142_run32Rows.map Grid.ofRows
private theorem box17503_14_gram142_run32_eq : (box17503_14_gram142_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a941a92121a072969276a285)) = box17503_14_gram142_run32 := by decide +kernel

private def box17503_14_gram142_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram142_run32.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_14_gram142_run40 : Option (Grid 11) := box17503_14_gram142_run40Rows.map Grid.ofRows
private theorem box17503_14_gram142_run40_eq : (box17503_14_gram142_run32.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_14_gram142_run40 := by decide +kernel

private theorem box17503_14_gram142_run : box17503_14_gram141_left.bind (run row17503Orientation.signs 42 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a075a1a25151a8518397a153a8a984918484a1a381a081) = box17503_14_gram142_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a075a1a25151a8518397a153a8a984918484a1a381a081 box17503_14_gram142_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a075a1a25151a8 box17503_14_gram142_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276 box17503_14_gram142_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a0 box17503_14_gram142_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x976297a192a172a1a941a92121a072969276a285 box17503_14_gram142_run32_eq (box17503_14_gram142_run40_eq)))))

def box17503_14_gram142 : Tree 11 := .close 42 0x976297a192a172a1a941a92121a072969276a28591a297a192a1a2517251a94182a021a09276a28591a2a251725182a021a09276a251725121a0a25121a075a1a25151a8518397a153a8a984918484a1a381a081
private theorem box17503_14_gram142_checked : box17503_14_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram141_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram142_run (by decide +kernel)

private def box17503_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram141_right.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a19781a25151a85187a0875183708387a1438175a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram143_run0 : Option (Grid 11) := box17503_14_gram143_run0Rows.map Grid.ofRows
private theorem box17503_14_gram143_run0_eq : (box17503_14_gram141_right.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a19781a25151a85187a0875183708387a1438175a8a984918487a384a1a381a081)) = box17503_14_gram143_run0 := by decide +kernel

private def box17503_14_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram143_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a19781a25151a85187a0875183708387a1))).map Grid.toRows)
private def box17503_14_gram143_run8 : Option (Grid 11) := box17503_14_gram143_run8Rows.map Grid.ofRows
private theorem box17503_14_gram143_run8_eq : (box17503_14_gram143_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a19781a25151a85187a0875183708387a1)) = box17503_14_gram143_run8 := by decide +kernel

private def box17503_14_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram143_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a1))).map Grid.toRows)
private def box17503_14_gram143_run16 : Option (Grid 11) := box17503_14_gram143_run16Rows.map Grid.ofRows
private theorem box17503_14_gram143_run16_eq : (box17503_14_gram143_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a1)) = box17503_14_gram143_run16 := by decide +kernel

private def box17503_14_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram143_run16.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a1))).map Grid.toRows)
private def box17503_14_gram143_run24 : Option (Grid 11) := box17503_14_gram143_run24Rows.map Grid.ofRows
private theorem box17503_14_gram143_run24_eq : (box17503_14_gram143_run16.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a1)) = box17503_14_gram143_run24 := by decide +kernel

private def box17503_14_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram143_run24.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a285))).map Grid.toRows)
private def box17503_14_gram143_run32 : Option (Grid 11) := box17503_14_gram143_run32Rows.map Grid.ofRows
private theorem box17503_14_gram143_run32_eq : (box17503_14_gram143_run24.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a285)) = box17503_14_gram143_run32 := by decide +kernel

private def box17503_14_gram143_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram143_run32.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251))).map Grid.toRows)
private def box17503_14_gram143_run40 : Option (Grid 11) := box17503_14_gram143_run40Rows.map Grid.ofRows
private theorem box17503_14_gram143_run40_eq : (box17503_14_gram143_run32.bind (run row17503Orientation.signs 8 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251)) = box17503_14_gram143_run40 := by decide +kernel

private def box17503_14_gram143_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram143_run40.bind (run row17503Orientation.signs 8 0xa29772969276a28572858294429392434392))).map Grid.toRows)
private def box17503_14_gram143_run48 : Option (Grid 11) := box17503_14_gram143_run48Rows.map Grid.ofRows
private theorem box17503_14_gram143_run48_eq : (box17503_14_gram143_run40.bind (run row17503Orientation.signs 8 0xa29772969276a28572858294429392434392)) = box17503_14_gram143_run48 := by decide +kernel

private def box17503_14_gram143_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram143_run48.bind (run row17503Orientation.signs 1 0xa297))).map Grid.toRows)
private def box17503_14_gram143_run56 : Option (Grid 11) := box17503_14_gram143_run56Rows.map Grid.ofRows
private theorem box17503_14_gram143_run56_eq : (box17503_14_gram143_run48.bind (run row17503Orientation.signs 1 0xa297)) = box17503_14_gram143_run56 := by decide +kernel

private theorem box17503_14_gram143_run : box17503_14_gram141_right.bind (run row17503Orientation.signs 57 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a19781a25151a85187a0875183708387a1438175a8a984918487a384a1a381a081) = box17503_14_gram143_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a19781a25151a85187a0875183708387a1438175a8a984918487a384a1a381a081 box17503_14_gram143_run0_eq (run_from_eq row17503Orientation.signs 8 41 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a19781a25151a85187a0875183708387a1 box17503_14_gram143_run8_eq (run_from_eq row17503Orientation.signs 8 33 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a1 box17503_14_gram143_run16_eq (run_from_eq row17503Orientation.signs 8 25 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a1 box17503_14_gram143_run24_eq (run_from_eq row17503Orientation.signs 8 17 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a285 box17503_14_gram143_run32_eq (run_from_eq row17503Orientation.signs 8 9 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251 box17503_14_gram143_run40_eq (run_from_eq row17503Orientation.signs 8 1 0xa29772969276a28572858294429392434392 box17503_14_gram143_run48_eq (box17503_14_gram143_run56_eq)))))))

def box17503_14_gram143 : Tree 11 := .close 57 0xa29772969276a285728582944293924343929762a94297a192a172a142a193814251a94182a021a0321021a942989276a28591a2a251725182a021a09276a28575a154a1725182a021a0518782a597a175a19781a25151a85187a0875183708387a1438175a8a984918487a384a1a381a081
private theorem box17503_14_gram143_checked : box17503_14_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram141_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram143_run (by decide +kernel)

def box17503_14_gram141 : Tree 11 := .split 0 0x0 8 10 (-139024183135517) box17503_14_gram142 box17503_14_gram143
private theorem box17503_14_gram141_checked : box17503_14_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram139_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram141_run box17503_14_gram141_left_eq box17503_14_gram141_right_eq box17503_14_gram142_checked box17503_14_gram143_checked

def box17503_14_gram139 : Tree 11 := .split 4 0xa041403143818031 1 10 (40397740279893) box17503_14_gram140 box17503_14_gram141
private theorem box17503_14_gram139_checked : box17503_14_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram138_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram139_run box17503_14_gram139_left_eq box17503_14_gram139_right_eq box17503_14_gram140_checked box17503_14_gram141_checked

private def box17503_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram138_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031))).map Grid.toRows)
private def box17503_14_gram144_run0 : Option (Grid 11) := box17503_14_gram144_run0Rows.map Grid.ofRows
private theorem box17503_14_gram144_run0_eq : (box17503_14_gram138_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031)) = box17503_14_gram144_run0 := by decide +kernel

private theorem box17503_14_gram144_run : box17503_14_gram138_right.bind (run row17503Orientation.signs 5 0x40314381a08184318031) = box17503_14_gram144_run0 :=
  box17503_14_gram144_run0_eq

private def box17503_14_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram144_run0 0 0 1 10 (40397740279893) false).map Grid.toRows)
private def box17503_14_gram144_left : Option (Grid 11) := box17503_14_gram144_leftRows.map Grid.ofRows
private theorem box17503_14_gram144_left_eq : splitChild? row17503Orientation.signs box17503_14_gram144_run0 0 0 1 10 (40397740279893) false = box17503_14_gram144_left := by decide +kernel

private def box17503_14_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram144_run0 0 0 1 10 (40397740279893) true).map Grid.toRows)
private def box17503_14_gram144_right : Option (Grid 11) := box17503_14_gram144_rightRows.map Grid.ofRows
private theorem box17503_14_gram144_right_eq : splitChild? row17503Orientation.signs box17503_14_gram144_run0 0 0 1 10 (40397740279893) true = box17503_14_gram144_right := by decide +kernel

private def box17503_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram144_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1))).map Grid.toRows)
private def box17503_14_gram145_run0 : Option (Grid 11) := box17503_14_gram145_run0Rows.map Grid.ofRows
private theorem box17503_14_gram145_run0_eq : (box17503_14_gram144_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1)) = box17503_14_gram145_run0 := by decide +kernel

private theorem box17503_14_gram145_run : box17503_14_gram144_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1) = box17503_14_gram145_run0 :=
  box17503_14_gram145_run0_eq

private def box17503_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram145_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram145_left : Option (Grid 11) := box17503_14_gram145_leftRows.map Grid.ofRows
private theorem box17503_14_gram145_left_eq : splitChild? row17503Orientation.signs box17503_14_gram145_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram145_left := by decide +kernel

private def box17503_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram145_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram145_right : Option (Grid 11) := box17503_14_gram145_rightRows.map Grid.ofRows
private theorem box17503_14_gram145_right_eq : splitChild? row17503Orientation.signs box17503_14_gram145_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram145_right := by decide +kernel

private def box17503_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram145_left.bind (run row17503Orientation.signs 4 0x512050a8a285a081))).map Grid.toRows)
private def box17503_14_gram146_run0 : Option (Grid 11) := box17503_14_gram146_run0Rows.map Grid.ofRows
private theorem box17503_14_gram146_run0_eq : (box17503_14_gram145_left.bind (run row17503Orientation.signs 4 0x512050a8a285a081)) = box17503_14_gram146_run0 := by decide +kernel

private theorem box17503_14_gram146_run : box17503_14_gram145_left.bind (run row17503Orientation.signs 4 0x512050a8a285a081) = box17503_14_gram146_run0 :=
  box17503_14_gram146_run0_eq

private def box17503_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram146_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram146_left : Option (Grid 11) := box17503_14_gram146_leftRows.map Grid.ofRows
private theorem box17503_14_gram146_left_eq : splitChild? row17503Orientation.signs box17503_14_gram146_run0 0 0 1 8 (188687280159868) false = box17503_14_gram146_left := by decide +kernel

private def box17503_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram146_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram146_right : Option (Grid 11) := box17503_14_gram146_rightRows.map Grid.ofRows
private theorem box17503_14_gram146_right_eq : splitChild? row17503Orientation.signs box17503_14_gram146_run0 0 0 1 8 (188687280159868) true = box17503_14_gram146_right := by decide +kernel

private def box17503_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram146_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8a98484a1a0818031))).map Grid.toRows)
private def box17503_14_gram147_run0 : Option (Grid 11) := box17503_14_gram147_run0Rows.map Grid.ofRows
private theorem box17503_14_gram147_run0_eq : (box17503_14_gram146_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a051a8a98484a1a0818031)) = box17503_14_gram147_run0 := by decide +kernel

private def box17503_14_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram147_run0.bind (run row17503Orientation.signs 4 0xa21021a9927697a1))).map Grid.toRows)
private def box17503_14_gram147_run8 : Option (Grid 11) := box17503_14_gram147_run8Rows.map Grid.ofRows
private theorem box17503_14_gram147_run8_eq : (box17503_14_gram147_run0.bind (run row17503Orientation.signs 4 0xa21021a9927697a1)) = box17503_14_gram147_run8 := by decide +kernel

private theorem box17503_14_gram147_run : box17503_14_gram146_left.bind (run row17503Orientation.signs 12 0xa21021a9927697a172a1a25121a051a8a98484a1a0818031) = box17503_14_gram147_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a172a1a25121a051a8a98484a1a0818031 box17503_14_gram147_run0_eq (box17503_14_gram147_run8_eq)

def box17503_14_gram147 : Tree 11 := .close 12 0xa21021a9927697a172a1a25121a051a8a98484a1a0818031
private theorem box17503_14_gram147_checked : box17503_14_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram146_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram147_run (by decide +kernel)

private def box17503_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram146_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a984a0818431))).map Grid.toRows)
private def box17503_14_gram148_run0 : Option (Grid 11) := box17503_14_gram148_run0Rows.map Grid.ofRows
private theorem box17503_14_gram148_run0_eq : (box17503_14_gram146_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a984a0818431)) = box17503_14_gram148_run0 := by decide +kernel

private def box17503_14_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram148_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_14_gram148_run8 : Option (Grid 11) := box17503_14_gram148_run8Rows.map Grid.ofRows
private theorem box17503_14_gram148_run8_eq : (box17503_14_gram148_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_14_gram148_run8 := by decide +kernel

private theorem box17503_14_gram148_run : box17503_14_gram146_right.bind (run row17503Orientation.signs 10 0x927697a192a172a1a25121a051a8a984a0818431) = box17503_14_gram148_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a051a8a984a0818431 box17503_14_gram148_run0_eq (box17503_14_gram148_run8_eq)

def box17503_14_gram148 : Tree 11 := .close 10 0x927697a192a172a1a25121a051a8a984a0818431
private theorem box17503_14_gram148_checked : box17503_14_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram146_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram148_run (by decide +kernel)

def box17503_14_gram146 : Tree 11 := .split 4 0x512050a8a285a081 1 8 (188687280159868) box17503_14_gram147 box17503_14_gram148
private theorem box17503_14_gram146_checked : box17503_14_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram145_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram146_run box17503_14_gram146_left_eq box17503_14_gram146_right_eq box17503_14_gram147_checked box17503_14_gram148_checked

private def box17503_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram145_right.bind (run row17503Orientation.signs 6 0x87a575a1a25151a8512050a8))).map Grid.toRows)
private def box17503_14_gram149_run0 : Option (Grid 11) := box17503_14_gram149_run0Rows.map Grid.ofRows
private theorem box17503_14_gram149_run0_eq : (box17503_14_gram145_right.bind (run row17503Orientation.signs 6 0x87a575a1a25151a8512050a8)) = box17503_14_gram149_run0 := by decide +kernel

private theorem box17503_14_gram149_run : box17503_14_gram145_right.bind (run row17503Orientation.signs 6 0x87a575a1a25151a8512050a8) = box17503_14_gram149_run0 :=
  box17503_14_gram149_run0_eq

private def box17503_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram149_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram149_left : Option (Grid 11) := box17503_14_gram149_leftRows.map Grid.ofRows
private theorem box17503_14_gram149_left_eq : splitChild? row17503Orientation.signs box17503_14_gram149_run0 0 0 1 8 (188687280159868) false = box17503_14_gram149_left := by decide +kernel

private def box17503_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram149_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram149_right : Option (Grid 11) := box17503_14_gram149_rightRows.map Grid.ofRows
private theorem box17503_14_gram149_right_eq : splitChild? row17503Orientation.signs box17503_14_gram149_run0 0 0 1 8 (188687280159868) true = box17503_14_gram149_right := by decide +kernel

private def box17503_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram149_left.bind (run row17503Orientation.signs 8 0x512021a95187927697a172a1a25121a0a98051a850a89084904387a184a190a140a1a9814381a0818031))).map Grid.toRows)
private def box17503_14_gram150_run0 : Option (Grid 11) := box17503_14_gram150_run0Rows.map Grid.ofRows
private theorem box17503_14_gram150_run0_eq : (box17503_14_gram149_left.bind (run row17503Orientation.signs 8 0x512021a95187927697a172a1a25121a0a98051a850a89084904387a184a190a140a1a9814381a0818031)) = box17503_14_gram150_run0 := by decide +kernel

private def box17503_14_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram150_run0.bind (run row17503Orientation.signs 8 0x512021a95187927697a172a1a25121a0a98051a850a890849043))).map Grid.toRows)
private def box17503_14_gram150_run8 : Option (Grid 11) := box17503_14_gram150_run8Rows.map Grid.ofRows
private theorem box17503_14_gram150_run8_eq : (box17503_14_gram150_run0.bind (run row17503Orientation.signs 8 0x512021a95187927697a172a1a25121a0a98051a850a890849043)) = box17503_14_gram150_run8 := by decide +kernel

private def box17503_14_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram150_run8.bind (run row17503Orientation.signs 5 0x512021a95187927697a1))).map Grid.toRows)
private def box17503_14_gram150_run16 : Option (Grid 11) := box17503_14_gram150_run16Rows.map Grid.ofRows
private theorem box17503_14_gram150_run16_eq : (box17503_14_gram150_run8.bind (run row17503Orientation.signs 5 0x512021a95187927697a1)) = box17503_14_gram150_run16 := by decide +kernel

private theorem box17503_14_gram150_run : box17503_14_gram149_left.bind (run row17503Orientation.signs 21 0x512021a95187927697a172a1a25121a0a98051a850a89084904387a184a190a140a1a9814381a0818031) = box17503_14_gram150_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x512021a95187927697a172a1a25121a0a98051a850a89084904387a184a190a140a1a9814381a0818031 box17503_14_gram150_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a95187927697a172a1a25121a0a98051a850a890849043 box17503_14_gram150_run8_eq (box17503_14_gram150_run16_eq))

def box17503_14_gram150 : Tree 11 := .close 21 0x512021a95187927697a172a1a25121a0a98051a850a89084904387a184a190a140a1a9814381a0818031
private theorem box17503_14_gram150_checked : box17503_14_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram149_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram150_run (by decide +kernel)

private def box17503_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram149_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a051a8a984918484a1a0818431))).map Grid.toRows)
private def box17503_14_gram151_run0 : Option (Grid 11) := box17503_14_gram151_run0Rows.map Grid.ofRows
private theorem box17503_14_gram151_run0_eq : (box17503_14_gram149_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a051a8a984918484a1a0818431)) = box17503_14_gram151_run0 := by decide +kernel

private def box17503_14_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram151_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1))).map Grid.toRows)
private def box17503_14_gram151_run8 : Option (Grid 11) := box17503_14_gram151_run8Rows.map Grid.ofRows
private theorem box17503_14_gram151_run8_eq : (box17503_14_gram151_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1)) = box17503_14_gram151_run8 := by decide +kernel

private theorem box17503_14_gram151_run : box17503_14_gram149_right.bind (run row17503Orientation.signs 13 0x9276976297a192a172a1a25121a051a8a984918484a1a0818431) = box17503_14_gram151_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9276976297a192a172a1a25121a051a8a984918484a1a0818431 box17503_14_gram151_run0_eq (box17503_14_gram151_run8_eq)

def box17503_14_gram151 : Tree 11 := .close 13 0x9276976297a192a172a1a25121a051a8a984918484a1a0818431
private theorem box17503_14_gram151_checked : box17503_14_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram149_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram151_run (by decide +kernel)

def box17503_14_gram149 : Tree 11 := .split 6 0x87a575a1a25151a8512050a8 1 8 (188687280159868) box17503_14_gram150 box17503_14_gram151
private theorem box17503_14_gram149_checked : box17503_14_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram145_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram149_run box17503_14_gram149_left_eq box17503_14_gram149_right_eq box17503_14_gram150_checked box17503_14_gram151_checked

def box17503_14_gram145 : Tree 11 := .split 7 0xa041403143819041918484a140a1 8 10 (-139024183135517) box17503_14_gram146 box17503_14_gram149
private theorem box17503_14_gram145_checked : box17503_14_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram144_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram145_run box17503_14_gram145_left_eq box17503_14_gram145_right_eq box17503_14_gram146_checked box17503_14_gram149_checked

private def box17503_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram144_right.bind (run row17503Orientation.signs 6 0xa04140314381904184a1a081))).map Grid.toRows)
private def box17503_14_gram152_run0 : Option (Grid 11) := box17503_14_gram152_run0Rows.map Grid.ofRows
private theorem box17503_14_gram152_run0_eq : (box17503_14_gram144_right.bind (run row17503Orientation.signs 6 0xa04140314381904184a1a081)) = box17503_14_gram152_run0 := by decide +kernel

private theorem box17503_14_gram152_run : box17503_14_gram144_right.bind (run row17503Orientation.signs 6 0xa04140314381904184a1a081) = box17503_14_gram152_run0 :=
  box17503_14_gram152_run0_eq

private def box17503_14_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram152_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram152_left : Option (Grid 11) := box17503_14_gram152_leftRows.map Grid.ofRows
private theorem box17503_14_gram152_left_eq : splitChild? row17503Orientation.signs box17503_14_gram152_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram152_left := by decide +kernel

private def box17503_14_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram152_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram152_right : Option (Grid 11) := box17503_14_gram152_rightRows.map Grid.ofRows
private theorem box17503_14_gram152_right_eq : splitChild? row17503Orientation.signs box17503_14_gram152_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram152_right := by decide +kernel

private def box17503_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram152_left.bind (run row17503Orientation.signs 6 0x512050a8a285a9849184a081))).map Grid.toRows)
private def box17503_14_gram153_run0 : Option (Grid 11) := box17503_14_gram153_run0Rows.map Grid.ofRows
private theorem box17503_14_gram153_run0_eq : (box17503_14_gram152_left.bind (run row17503Orientation.signs 6 0x512050a8a285a9849184a081)) = box17503_14_gram153_run0 := by decide +kernel

private theorem box17503_14_gram153_run : box17503_14_gram152_left.bind (run row17503Orientation.signs 6 0x512050a8a285a9849184a081) = box17503_14_gram153_run0 :=
  box17503_14_gram153_run0_eq

private def box17503_14_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram153_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram153_left : Option (Grid 11) := box17503_14_gram153_leftRows.map Grid.ofRows
private theorem box17503_14_gram153_left_eq : splitChild? row17503Orientation.signs box17503_14_gram153_run0 0 0 1 8 (188687280159868) false = box17503_14_gram153_left := by decide +kernel

private def box17503_14_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram153_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram153_right : Option (Grid 11) := box17503_14_gram153_rightRows.map Grid.ofRows
private theorem box17503_14_gram153_right_eq : splitChild? row17503Orientation.signs box17503_14_gram153_run0 0 0 1 8 (188687280159868) true = box17503_14_gram153_right := by decide +kernel

private def box17503_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram153_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908484a190a1a0818031))).map Grid.toRows)
private def box17503_14_gram154_run0 : Option (Grid 11) := box17503_14_gram154_run0Rows.map Grid.ofRows
private theorem box17503_14_gram154_run0_eq : (box17503_14_gram153_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908484a190a1a0818031)) = box17503_14_gram154_run0 := by decide +kernel

private def box17503_14_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram154_run0.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251))).map Grid.toRows)
private def box17503_14_gram154_run8 : Option (Grid 11) := box17503_14_gram154_run8Rows.map Grid.ofRows
private theorem box17503_14_gram154_run8_eq : (box17503_14_gram154_run0.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251)) = box17503_14_gram154_run8 := by decide +kernel

private theorem box17503_14_gram154_run : box17503_14_gram153_left.bind (run row17503Orientation.signs 14 0xa21021a9927697a172a1a25121a0a98051a8908484a190a1a0818031) = box17503_14_gram154_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a172a1a25121a0a98051a8908484a190a1a0818031 box17503_14_gram154_run0_eq (box17503_14_gram154_run8_eq)

def box17503_14_gram154 : Tree 11 := .close 14 0xa21021a9927697a172a1a25121a0a98051a8908484a190a1a0818031
private theorem box17503_14_gram154_checked : box17503_14_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram153_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram154_run (by decide +kernel)

private def box17503_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram153_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031))).map Grid.toRows)
private def box17503_14_gram155_run0 : Option (Grid 11) := box17503_14_gram155_run0Rows.map Grid.ofRows
private theorem box17503_14_gram155_run0_eq : (box17503_14_gram153_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031)) = box17503_14_gram155_run0 := by decide +kernel

private def box17503_14_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram155_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_14_gram155_run8 : Option (Grid 11) := box17503_14_gram155_run8Rows.map Grid.ofRows
private theorem box17503_14_gram155_run8_eq : (box17503_14_gram155_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_14_gram155_run8 := by decide +kernel

private theorem box17503_14_gram155_run : box17503_14_gram153_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031) = box17503_14_gram155_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031 box17503_14_gram155_run0_eq (box17503_14_gram155_run8_eq)

def box17503_14_gram155 : Tree 11 := .close 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031
private theorem box17503_14_gram155_checked : box17503_14_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram153_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram155_run (by decide +kernel)

def box17503_14_gram153 : Tree 11 := .split 6 0x512050a8a285a9849184a081 1 8 (188687280159868) box17503_14_gram154 box17503_14_gram155
private theorem box17503_14_gram153_checked : box17503_14_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram152_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram153_run box17503_14_gram153_left_eq box17503_14_gram153_right_eq box17503_14_gram154_checked box17503_14_gram155_checked

private def box17503_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram152_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_14_gram156_run0 : Option (Grid 11) := box17503_14_gram156_run0Rows.map Grid.ofRows
private theorem box17503_14_gram156_run0_eq : (box17503_14_gram152_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_14_gram156_run0 := by decide +kernel

private theorem box17503_14_gram156_run : box17503_14_gram152_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_14_gram156_run0 :=
  box17503_14_gram156_run0_eq

private def box17503_14_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram156_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram156_left : Option (Grid 11) := box17503_14_gram156_leftRows.map Grid.ofRows
private theorem box17503_14_gram156_left_eq : splitChild? row17503Orientation.signs box17503_14_gram156_run0 0 0 1 8 (188687280159868) false = box17503_14_gram156_left := by decide +kernel

private def box17503_14_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram156_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram156_right : Option (Grid 11) := box17503_14_gram156_rightRows.map Grid.ofRows
private theorem box17503_14_gram156_right_eq : splitChild? row17503Orientation.signs box17503_14_gram156_run0 0 0 1 8 (188687280159868) true = box17503_14_gram156_right := by decide +kernel

private def box17503_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram156_left.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a190a1a251403151a8a984918484a14381a08140818031))).map Grid.toRows)
private def box17503_14_gram157_run0 : Option (Grid 11) := box17503_14_gram157_run0Rows.map Grid.ofRows
private theorem box17503_14_gram157_run0_eq : (box17503_14_gram156_left.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a190a1a251403151a8a984918484a14381a08140818031)) = box17503_14_gram157_run0 := by decide +kernel

private def box17503_14_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram157_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a190a1a2514031))).map Grid.toRows)
private def box17503_14_gram157_run8 : Option (Grid 11) := box17503_14_gram157_run8Rows.map Grid.ofRows
private theorem box17503_14_gram157_run8_eq : (box17503_14_gram157_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a980908475a190a1a2514031)) = box17503_14_gram157_run8 := by decide +kernel

private def box17503_14_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram157_run8.bind (run row17503Orientation.signs 4 0x729697a192a1a251))).map Grid.toRows)
private def box17503_14_gram157_run16 : Option (Grid 11) := box17503_14_gram157_run16Rows.map Grid.ofRows
private theorem box17503_14_gram157_run16_eq : (box17503_14_gram157_run8.bind (run row17503Orientation.signs 4 0x729697a192a1a251)) = box17503_14_gram157_run16 := by decide +kernel

private theorem box17503_14_gram157_run : box17503_14_gram156_left.bind (run row17503Orientation.signs 20 0x729697a192a1a251725121a0a980908475a190a1a251403151a8a984918484a14381a08140818031) = box17503_14_gram157_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x729697a192a1a251725121a0a980908475a190a1a251403151a8a984918484a14381a08140818031 box17503_14_gram157_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x729697a192a1a251725121a0a980908475a190a1a2514031 box17503_14_gram157_run8_eq (box17503_14_gram157_run16_eq))

def box17503_14_gram157 : Tree 11 := .close 20 0x729697a192a1a251725121a0a980908475a190a1a251403151a8a984918484a14381a08140818031
private theorem box17503_14_gram157_checked : box17503_14_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram156_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram157_run (by decide +kernel)

private def box17503_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram156_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8a98491844381a081408184318031))).map Grid.toRows)
private def box17503_14_gram158_run0 : Option (Grid 11) := box17503_14_gram158_run0Rows.map Grid.ofRows
private theorem box17503_14_gram158_run0_eq : (box17503_14_gram156_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8a98491844381a081408184318031)) = box17503_14_gram158_run0 := by decide +kernel

private def box17503_14_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram158_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a04140315120))).map Grid.toRows)
private def box17503_14_gram158_run8 : Option (Grid 11) := box17503_14_gram158_run8Rows.map Grid.ofRows
private theorem box17503_14_gram158_run8_eq : (box17503_14_gram158_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a04140315120)) = box17503_14_gram158_run8 := by decide +kernel

private def box17503_14_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram158_run8.bind (run row17503Orientation.signs 7 0x512021a950a8927697a172a1a251))).map Grid.toRows)
private def box17503_14_gram158_run16 : Option (Grid 11) := box17503_14_gram158_run16Rows.map Grid.ofRows
private theorem box17503_14_gram158_run16_eq : (box17503_14_gram158_run8.bind (run row17503Orientation.signs 7 0x512021a950a8927697a172a1a251)) = box17503_14_gram158_run16 := by decide +kernel

private theorem box17503_14_gram158_run : box17503_14_gram156_right.bind (run row17503Orientation.signs 23 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8a98491844381a081408184318031) = box17503_14_gram158_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8a98491844381a081408184318031 box17503_14_gram158_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a04140315120 box17503_14_gram158_run8_eq (box17503_14_gram158_run16_eq))

def box17503_14_gram158 : Tree 11 := .close 23 0x512021a950a8927697a172a1a25121a0a98051a8908490a1a0414031512050a8a98491844381a081408184318031
private theorem box17503_14_gram158_checked : box17503_14_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram156_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram158_run (by decide +kernel)

def box17503_14_gram156 : Tree 11 := .split 2 0x512050a8 1 8 (188687280159868) box17503_14_gram157 box17503_14_gram158
private theorem box17503_14_gram156_checked : box17503_14_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram152_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram156_run box17503_14_gram156_left_eq box17503_14_gram156_right_eq box17503_14_gram157_checked box17503_14_gram158_checked

def box17503_14_gram152 : Tree 11 := .split 6 0xa04140314381904184a1a081 8 10 (-139024183135517) box17503_14_gram153 box17503_14_gram156
private theorem box17503_14_gram152_checked : box17503_14_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram144_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram152_run box17503_14_gram152_left_eq box17503_14_gram152_right_eq box17503_14_gram153_checked box17503_14_gram156_checked

def box17503_14_gram144 : Tree 11 := .split 5 0x40314381a08184318031 1 10 (40397740279893) box17503_14_gram145 box17503_14_gram152
private theorem box17503_14_gram144_checked : box17503_14_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram138_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram144_run box17503_14_gram144_left_eq box17503_14_gram144_right_eq box17503_14_gram145_checked box17503_14_gram152_checked

def box17503_14_gram138 : Tree 11 := .split 1 0xa285 1 8 (176708850399454) box17503_14_gram139 box17503_14_gram144
private theorem box17503_14_gram138_checked : box17503_14_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram137_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram138_run box17503_14_gram138_left_eq box17503_14_gram138_right_eq box17503_14_gram139_checked box17503_14_gram144_checked

private theorem box17503_14_gram159_run : box17503_14_gram137_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram137_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram137_right

private def box17503_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram137_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram159_left : Option (Grid 11) := box17503_14_gram159_leftRows.map Grid.ofRows
private theorem box17503_14_gram159_left_eq : splitChild? row17503Orientation.signs box17503_14_gram137_right 0 0 1 8 (176708850399454) false = box17503_14_gram159_left := by decide +kernel

private def box17503_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram137_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram159_right : Option (Grid 11) := box17503_14_gram159_rightRows.map Grid.ofRows
private theorem box17503_14_gram159_right_eq : splitChild? row17503Orientation.signs box17503_14_gram137_right 0 0 1 8 (176708850399454) true = box17503_14_gram159_right := by decide +kernel

private def box17503_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram159_left.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a85187a0875183708387a1a0819041403175a8918487a3a08384a1a38143818031))).map Grid.toRows)
private def box17503_14_gram160_run0 : Option (Grid 11) := box17503_14_gram160_run0Rows.map Grid.ofRows
private theorem box17503_14_gram160_run0_eq : (box17503_14_gram159_left.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a85187a0875183708387a1a0819041403175a8918487a3a08384a1a38143818031)) = box17503_14_gram160_run0 := by decide +kernel

private def box17503_14_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram160_run0.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a85187a0875183708387a1a08190414031))).map Grid.toRows)
private def box17503_14_gram160_run8 : Option (Grid 11) := box17503_14_gram160_run8Rows.map Grid.ofRows
private theorem box17503_14_gram160_run8_eq : (box17503_14_gram160_run0.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a85187a0875183708387a1a08190414031)) = box17503_14_gram160_run8 := by decide +kernel

private def box17503_14_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram160_run8.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a8))).map Grid.toRows)
private def box17503_14_gram160_run16 : Option (Grid 11) := box17503_14_gram160_run16Rows.map Grid.ofRows
private theorem box17503_14_gram160_run16_eq : (box17503_14_gram160_run8.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a8)) = box17503_14_gram160_run16 := by decide +kernel

private def box17503_14_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram160_run16.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251))).map Grid.toRows)
private def box17503_14_gram160_run24 : Option (Grid 11) := box17503_14_gram160_run24Rows.map Grid.ofRows
private theorem box17503_14_gram160_run24_eq : (box17503_14_gram160_run16.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251)) = box17503_14_gram160_run24 := by decide +kernel

private def box17503_14_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram160_run24.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2))).map Grid.toRows)
private def box17503_14_gram160_run32 : Option (Grid 11) := box17503_14_gram160_run32Rows.map Grid.ofRows
private theorem box17503_14_gram160_run32_eq : (box17503_14_gram160_run24.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2)) = box17503_14_gram160_run32 := by decide +kernel

private def box17503_14_gram160_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram160_run32.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a1))).map Grid.toRows)
private def box17503_14_gram160_run40 : Option (Grid 11) := box17503_14_gram160_run40Rows.map Grid.ofRows
private theorem box17503_14_gram160_run40_eq : (box17503_14_gram160_run32.bind (run row17503Orientation.signs 8 0xa94242a1a2914251a941a92121a09276a28591a254a1)) = box17503_14_gram160_run40 := by decide +kernel

private def box17503_14_gram160_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram160_run40.bind (run row17503Orientation.signs 3 0xa94242a1a291))).map Grid.toRows)
private def box17503_14_gram160_run48 : Option (Grid 11) := box17503_14_gram160_run48Rows.map Grid.ofRows
private theorem box17503_14_gram160_run48_eq : (box17503_14_gram160_run40.bind (run row17503Orientation.signs 3 0xa94242a1a291)) = box17503_14_gram160_run48 := by decide +kernel

private theorem box17503_14_gram160_run : box17503_14_gram159_left.bind (run row17503Orientation.signs 51 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a85187a0875183708387a1a0819041403175a8918487a3a08384a1a38143818031) = box17503_14_gram160_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a85187a0875183708387a1a0819041403175a8918487a3a08384a1a38143818031 box17503_14_gram160_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a85187a0875183708387a1a08190414031 box17503_14_gram160_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a8 box17503_14_gram160_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251 box17503_14_gram160_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2 box17503_14_gram160_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa94242a1a2914251a941a92121a09276a28591a254a1 box17503_14_gram160_run40_eq (box17503_14_gram160_run48_eq))))))

def box17503_14_gram160 : Tree 11 := .close 51 0xa94242a1a2914251a941a92121a09276a28591a254a172a19781a25182a021a09276a28591a2a251725182a021a05187927675a1a251725121a0a980518775a19781a25151a85187a0875183708387a1a0819041403175a8918487a3a08384a1a38143818031
private theorem box17503_14_gram160_checked : box17503_14_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram159_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram160_run (by decide +kernel)

private def box17503_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram159_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_14_gram161_run0 : Option (Grid 11) := box17503_14_gram161_run0Rows.map Grid.ofRows
private theorem box17503_14_gram161_run0_eq : (box17503_14_gram159_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_14_gram161_run0 := by decide +kernel

private theorem box17503_14_gram161_run : box17503_14_gram159_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_14_gram161_run0 :=
  box17503_14_gram161_run0_eq

private def box17503_14_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram161_run0 0 0 1 10 (40397740279893) false).map Grid.toRows)
private def box17503_14_gram161_left : Option (Grid 11) := box17503_14_gram161_leftRows.map Grid.ofRows
private theorem box17503_14_gram161_left_eq : splitChild? row17503Orientation.signs box17503_14_gram161_run0 0 0 1 10 (40397740279893) false = box17503_14_gram161_left := by decide +kernel

private def box17503_14_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram161_run0 0 0 1 10 (40397740279893) true).map Grid.toRows)
private def box17503_14_gram161_right : Option (Grid 11) := box17503_14_gram161_rightRows.map Grid.ofRows
private theorem box17503_14_gram161_right_eq : splitChild? row17503Orientation.signs box17503_14_gram161_run0 0 0 1 10 (40397740279893) true = box17503_14_gram161_right := by decide +kernel

private def box17503_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram161_left.bind (run row17503Orientation.signs 6 0xa04140315183438153a8a381))).map Grid.toRows)
private def box17503_14_gram162_run0 : Option (Grid 11) := box17503_14_gram162_run0Rows.map Grid.ofRows
private theorem box17503_14_gram162_run0_eq : (box17503_14_gram161_left.bind (run row17503Orientation.signs 6 0xa04140315183438153a8a381)) = box17503_14_gram162_run0 := by decide +kernel

private theorem box17503_14_gram162_run : box17503_14_gram161_left.bind (run row17503Orientation.signs 6 0xa04140315183438153a8a381) = box17503_14_gram162_run0 :=
  box17503_14_gram162_run0_eq

private def box17503_14_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram162_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram162_left : Option (Grid 11) := box17503_14_gram162_leftRows.map Grid.ofRows
private theorem box17503_14_gram162_left_eq : splitChild? row17503Orientation.signs box17503_14_gram162_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram162_left := by decide +kernel

private def box17503_14_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram162_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram162_right : Option (Grid 11) := box17503_14_gram162_rightRows.map Grid.ofRows
private theorem box17503_14_gram162_right_eq : splitChild? row17503Orientation.signs box17503_14_gram162_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram162_right := by decide +kernel

private def box17503_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram162_left.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a19781a041403151a8a0875183708387a1438153a8a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram163_run0 : Option (Grid 11) := box17503_14_gram163_run0Rows.map Grid.ofRows
private theorem box17503_14_gram163_run0_eq : (box17503_14_gram162_left.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a19781a041403151a8a0875183708387a1438153a8a984918487a384a1a381a081)) = box17503_14_gram163_run0 := by decide +kernel

private def box17503_14_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram163_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a19781a041403151a8a0875183708387a1))).map Grid.toRows)
private def box17503_14_gram163_run8 : Option (Grid 11) := box17503_14_gram163_run8Rows.map Grid.ofRows
private theorem box17503_14_gram163_run8_eq : (box17503_14_gram163_run0.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a19781a041403151a8a0875183708387a1)) = box17503_14_gram163_run8 := by decide +kernel

private def box17503_14_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram163_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a1))).map Grid.toRows)
private def box17503_14_gram163_run16 : Option (Grid 11) := box17503_14_gram163_run16Rows.map Grid.ofRows
private theorem box17503_14_gram163_run16_eq : (box17503_14_gram163_run8.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a1)) = box17503_14_gram163_run16 := by decide +kernel

private def box17503_14_gram163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram163_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_14_gram163_run24 : Option (Grid 11) := box17503_14_gram163_run24Rows.map Grid.ofRows
private theorem box17503_14_gram163_run24_eq : (box17503_14_gram163_run16.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a0)) = box17503_14_gram163_run24 := by decide +kernel

private def box17503_14_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram163_run24.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251))).map Grid.toRows)
private def box17503_14_gram163_run32 : Option (Grid 11) := box17503_14_gram163_run32Rows.map Grid.ofRows
private theorem box17503_14_gram163_run32_eq : (box17503_14_gram163_run24.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251)) = box17503_14_gram163_run32 := by decide +kernel

private def box17503_14_gram163_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram163_run32.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a0))).map Grid.toRows)
private def box17503_14_gram163_run40 : Option (Grid 11) := box17503_14_gram163_run40Rows.map Grid.ofRows
private theorem box17503_14_gram163_run40_eq : (box17503_14_gram163_run32.bind (run row17503Orientation.signs 8 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a0)) = box17503_14_gram163_run40 := by decide +kernel

private def box17503_14_gram163_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram163_run40.bind (run row17503Orientation.signs 7 0x927697a4976292a1a941a92121a0))).map Grid.toRows)
private def box17503_14_gram163_run48 : Option (Grid 11) := box17503_14_gram163_run48Rows.map Grid.ofRows
private theorem box17503_14_gram163_run48_eq : (box17503_14_gram163_run40.bind (run row17503Orientation.signs 7 0x927697a4976292a1a941a92121a0)) = box17503_14_gram163_run48 := by decide +kernel

private theorem box17503_14_gram163_run : box17503_14_gram162_left.bind (run row17503Orientation.signs 55 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a19781a041403151a8a0875183708387a1438153a8a984918487a384a1a381a081) = box17503_14_gram163_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a19781a041403151a8a0875183708387a1438153a8a984918487a384a1a381a081 box17503_14_gram163_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a19781a041403151a8a0875183708387a1 box17503_14_gram163_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a1 box17503_14_gram163_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a0 box17503_14_gram163_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251 box17503_14_gram163_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a0 box17503_14_gram163_run40_eq (box17503_14_gram163_run48_eq))))))

def box17503_14_gram163 : Tree 11 := .close 55 0x927697a4976292a1a941a92121a09276a28591a297a172a19781a25182a021a0927691a2a251725121a09276a251725121a0a25121a0a25121a0a25121a074a17451a25121a054a1a251518775a19781a041403151a8a0875183708387a1438153a8a984918487a384a1a381a081
private theorem box17503_14_gram163_checked : box17503_14_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram162_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram163_run (by decide +kernel)

private def box17503_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram162_right.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a092769781a251725121a05187a08787a175a1a25151a870a8a984918487a384a1a081))).map Grid.toRows)
private def box17503_14_gram164_run0 : Option (Grid 11) := box17503_14_gram164_run0Rows.map Grid.ofRows
private theorem box17503_14_gram164_run0_eq : (box17503_14_gram162_right.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a092769781a251725121a05187a08787a175a1a25151a870a8a984918487a384a1a081)) = box17503_14_gram164_run0 := by decide +kernel

private def box17503_14_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram164_run0.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a092769781a251725121a05187a08787a175a1))).map Grid.toRows)
private def box17503_14_gram164_run8 : Option (Grid 11) := box17503_14_gram164_run8Rows.map Grid.ofRows
private theorem box17503_14_gram164_run8_eq : (box17503_14_gram164_run0.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a092769781a251725121a05187a08787a175a1)) = box17503_14_gram164_run8 := by decide +kernel

private def box17503_14_gram164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram164_run8.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a09276))).map Grid.toRows)
private def box17503_14_gram164_run16 : Option (Grid 11) := box17503_14_gram164_run16Rows.map Grid.ofRows
private theorem box17503_14_gram164_run16_eq : (box17503_14_gram164_run8.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a09276)) = box17503_14_gram164_run16 := by decide +kernel

private def box17503_14_gram164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram164_run16.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a09276))).map Grid.toRows)
private def box17503_14_gram164_run24 : Option (Grid 11) := box17503_14_gram164_run24Rows.map Grid.ofRows
private theorem box17503_14_gram164_run24_eq : (box17503_14_gram164_run16.bind (run row17503Orientation.signs 8 0xa94242a1a291a2514251a941a92121a09276)) = box17503_14_gram164_run24 := by decide +kernel

private def box17503_14_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram164_run24.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_14_gram164_run32 : Option (Grid 11) := box17503_14_gram164_run32Rows.map Grid.ofRows
private theorem box17503_14_gram164_run32_eq : (box17503_14_gram164_run24.bind (run row17503Orientation.signs 1 0xa942)) = box17503_14_gram164_run32 := by decide +kernel

private theorem box17503_14_gram164_run : box17503_14_gram162_right.bind (run row17503Orientation.signs 33 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a092769781a251725121a05187a08787a175a1a25151a870a8a984918487a384a1a081) = box17503_14_gram164_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a092769781a251725121a05187a08787a175a1a25151a870a8a984918487a384a1a081 box17503_14_gram164_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a092769781a251725121a05187a08787a175a1 box17503_14_gram164_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a09276 box17503_14_gram164_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa94242a1a291a2514251a941a92121a09276 box17503_14_gram164_run24_eq (box17503_14_gram164_run32_eq))))

def box17503_14_gram164 : Tree 11 := .close 33 0xa94242a1a291a2514251a941a92121a0927691a2976254a192a172a1a25121a092769781a251725121a05187a08787a175a1a25151a870a8a984918487a384a1a081
private theorem box17503_14_gram164_checked : box17503_14_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram162_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram164_run (by decide +kernel)

def box17503_14_gram162 : Tree 11 := .split 6 0xa04140315183438153a8a381 8 10 (-114367572421611) box17503_14_gram163 box17503_14_gram164
private theorem box17503_14_gram162_checked : box17503_14_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram161_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram162_run box17503_14_gram162_left_eq box17503_14_gram162_right_eq box17503_14_gram163_checked box17503_14_gram164_checked

private theorem box17503_14_gram165_run : box17503_14_gram161_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram161_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram161_right

private def box17503_14_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram161_right 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram165_left : Option (Grid 11) := box17503_14_gram165_leftRows.map Grid.ofRows
private theorem box17503_14_gram165_left_eq : splitChild? row17503Orientation.signs box17503_14_gram161_right 0 0 8 10 (-114367572421611) false = box17503_14_gram165_left := by decide +kernel

private def box17503_14_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram161_right 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram165_right : Option (Grid 11) := box17503_14_gram165_rightRows.map Grid.ofRows
private theorem box17503_14_gram165_right_eq : splitChild? row17503Orientation.signs box17503_14_gram161_right 0 0 8 10 (-114367572421611) true = box17503_14_gram165_right := by decide +kernel

private def box17503_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram165_left.bind (run row17503Orientation.signs 6 0xa04140315183438153a8a381))).map Grid.toRows)
private def box17503_14_gram166_run0 : Option (Grid 11) := box17503_14_gram166_run0Rows.map Grid.ofRows
private theorem box17503_14_gram166_run0_eq : (box17503_14_gram165_left.bind (run row17503Orientation.signs 6 0xa04140315183438153a8a381)) = box17503_14_gram166_run0 := by decide +kernel

private theorem box17503_14_gram166_run : box17503_14_gram165_left.bind (run row17503Orientation.signs 6 0xa04140315183438153a8a381) = box17503_14_gram166_run0 :=
  box17503_14_gram166_run0_eq

private def box17503_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram166_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram166_left : Option (Grid 11) := box17503_14_gram166_leftRows.map Grid.ofRows
private theorem box17503_14_gram166_left_eq : splitChild? row17503Orientation.signs box17503_14_gram166_run0 0 0 1 8 (188687280159868) false = box17503_14_gram166_left := by decide +kernel

private def box17503_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram166_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram166_right : Option (Grid 11) := box17503_14_gram166_rightRows.map Grid.ofRows
private theorem box17503_14_gram166_right_eq : splitChild? row17503Orientation.signs box17503_14_gram166_run0 0 0 1 8 (188687280159868) true = box17503_14_gram166_right := by decide +kernel

private def box17503_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram166_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a1a251725182a021a0a9809084904397a175a190a14381a2519041215051a850a8a984918484a140a1a0818031))).map Grid.toRows)
private def box17503_14_gram167_run0 : Option (Grid 11) := box17503_14_gram167_run0Rows.map Grid.ofRows
private theorem box17503_14_gram167_run0_eq : (box17503_14_gram166_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a1a251725182a021a0a9809084904397a175a190a14381a2519041215051a850a8a984918484a140a1a0818031)) = box17503_14_gram167_run0 := by decide +kernel

private def box17503_14_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram167_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a1a251725182a021a0a9809084904397a175a190a14381a25190412150))).map Grid.toRows)
private def box17503_14_gram167_run8 : Option (Grid 11) := box17503_14_gram167_run8Rows.map Grid.ofRows
private theorem box17503_14_gram167_run8_eq : (box17503_14_gram167_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a1a251725182a021a0a9809084904397a175a190a14381a25190412150)) = box17503_14_gram167_run8 := by decide +kernel

private def box17503_14_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram167_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a1a251725182a021a0a9809084))).map Grid.toRows)
private def box17503_14_gram167_run16 : Option (Grid 11) := box17503_14_gram167_run16Rows.map Grid.ofRows
private theorem box17503_14_gram167_run16_eq : (box17503_14_gram167_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285976292a1a251725182a021a0a9809084)) = box17503_14_gram167_run16 := by decide +kernel

private def box17503_14_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram167_run16.bind (run row17503Orientation.signs 5 0x21a921a772969276a285))).map Grid.toRows)
private def box17503_14_gram167_run24 : Option (Grid 11) := box17503_14_gram167_run24Rows.map Grid.ofRows
private theorem box17503_14_gram167_run24_eq : (box17503_14_gram167_run16.bind (run row17503Orientation.signs 5 0x21a921a772969276a285)) = box17503_14_gram167_run24 := by decide +kernel

private theorem box17503_14_gram167_run : box17503_14_gram166_left.bind (run row17503Orientation.signs 29 0x21a921a772969276a285976292a1a251725182a021a0a9809084904397a175a190a14381a2519041215051a850a8a984918484a140a1a0818031) = box17503_14_gram167_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a921a772969276a285976292a1a251725182a021a0a9809084904397a175a190a14381a2519041215051a850a8a984918484a140a1a0818031 box17503_14_gram167_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a921a772969276a285976292a1a251725182a021a0a9809084904397a175a190a14381a25190412150 box17503_14_gram167_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a772969276a285976292a1a251725182a021a0a9809084 box17503_14_gram167_run16_eq (box17503_14_gram167_run24_eq)))

def box17503_14_gram167 : Tree 11 := .close 29 0x21a921a772969276a285976292a1a251725182a021a0a9809084904397a175a190a14381a2519041215051a850a8a984918484a140a1a0818031
private theorem box17503_14_gram167_checked : box17503_14_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram166_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram167_run (by decide +kernel)

private def box17503_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram166_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a1a2519041215051a850a8918484a140a1a08184318031))).map Grid.toRows)
private def box17503_14_gram168_run0 : Option (Grid 11) := box17503_14_gram168_run0Rows.map Grid.ofRows
private theorem box17503_14_gram168_run0_eq : (box17503_14_gram166_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a1a2519041215051a850a8918484a140a1a08184318031)) = box17503_14_gram168_run0 := by decide +kernel

private def box17503_14_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram168_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a1a25190412150))).map Grid.toRows)
private def box17503_14_gram168_run8 : Option (Grid 11) := box17503_14_gram168_run8Rows.map Grid.ofRows
private theorem box17503_14_gram168_run8_eq : (box17503_14_gram168_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a1a25190412150)) = box17503_14_gram168_run8 := by decide +kernel

private def box17503_14_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram168_run8.bind (run row17503Orientation.signs 5 0xa21021a9927697a1a251))).map Grid.toRows)
private def box17503_14_gram168_run16 : Option (Grid 11) := box17503_14_gram168_run16Rows.map Grid.ofRows
private theorem box17503_14_gram168_run16_eq : (box17503_14_gram168_run8.bind (run row17503Orientation.signs 5 0xa21021a9927697a1a251)) = box17503_14_gram168_run16 := by decide +kernel

private theorem box17503_14_gram168_run : box17503_14_gram166_right.bind (run row17503Orientation.signs 21 0xa21021a9927697a1a251725121a0a980908475a1a2519041215051a850a8918484a140a1a08184318031) = box17503_14_gram168_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a9927697a1a251725121a0a980908475a1a2519041215051a850a8918484a140a1a08184318031 box17503_14_gram168_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a1a251725121a0a980908475a1a25190412150 box17503_14_gram168_run8_eq (box17503_14_gram168_run16_eq))

def box17503_14_gram168 : Tree 11 := .close 21 0xa21021a9927697a1a251725121a0a980908475a1a2519041215051a850a8918484a140a1a08184318031
private theorem box17503_14_gram168_checked : box17503_14_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram166_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram168_run (by decide +kernel)

def box17503_14_gram166 : Tree 11 := .split 6 0xa04140315183438153a8a381 1 8 (188687280159868) box17503_14_gram167 box17503_14_gram168
private theorem box17503_14_gram166_checked : box17503_14_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram165_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram166_run box17503_14_gram166_left_eq box17503_14_gram166_right_eq box17503_14_gram167_checked box17503_14_gram168_checked

private def box17503_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram165_right.bind (run row17503Orientation.signs 8 0xa2515187a087708387a187a575a151a8518353a884a1a381))).map Grid.toRows)
private def box17503_14_gram169_run0 : Option (Grid 11) := box17503_14_gram169_run0Rows.map Grid.ofRows
private theorem box17503_14_gram169_run0_eq : (box17503_14_gram165_right.bind (run row17503Orientation.signs 8 0xa2515187a087708387a187a575a151a8518353a884a1a381)) = box17503_14_gram169_run0 := by decide +kernel

private def box17503_14_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram169_run0.bind (run row17503Orientation.signs 4 0xa2515187a0877083))).map Grid.toRows)
private def box17503_14_gram169_run8 : Option (Grid 11) := box17503_14_gram169_run8Rows.map Grid.ofRows
private theorem box17503_14_gram169_run8_eq : (box17503_14_gram169_run0.bind (run row17503Orientation.signs 4 0xa2515187a0877083)) = box17503_14_gram169_run8 := by decide +kernel

private theorem box17503_14_gram169_run : box17503_14_gram165_right.bind (run row17503Orientation.signs 12 0xa2515187a087708387a187a575a151a8518353a884a1a381) = box17503_14_gram169_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa2515187a087708387a187a575a151a8518353a884a1a381 box17503_14_gram169_run0_eq (box17503_14_gram169_run8_eq)

private def box17503_14_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram169_run8 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram169_left : Option (Grid 11) := box17503_14_gram169_leftRows.map Grid.ofRows
private theorem box17503_14_gram169_left_eq : splitChild? row17503Orientation.signs box17503_14_gram169_run8 0 0 1 8 (188687280159868) false = box17503_14_gram169_left := by decide +kernel

private def box17503_14_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram169_run8 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram169_right : Option (Grid 11) := box17503_14_gram169_rightRows.map Grid.ofRows
private theorem box17503_14_gram169_right_eq : splitChild? row17503Orientation.signs box17503_14_gram169_run8 0 0 1 8 (188687280159868) true = box17503_14_gram169_right := by decide +kernel

private def box17503_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram169_left.bind (run row17503Orientation.signs 8 0x512021a951879276a28575a19781725182a0215051a850a8a087a984918487a184a1a0818031))).map Grid.toRows)
private def box17503_14_gram170_run0 : Option (Grid 11) := box17503_14_gram170_run0Rows.map Grid.ofRows
private theorem box17503_14_gram170_run0_eq : (box17503_14_gram169_left.bind (run row17503Orientation.signs 8 0x512021a951879276a28575a19781725182a0215051a850a8a087a984918487a184a1a0818031)) = box17503_14_gram170_run0 := by decide +kernel

private def box17503_14_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram170_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a28575a19781725182a0215051a8))).map Grid.toRows)
private def box17503_14_gram170_run8 : Option (Grid 11) := box17503_14_gram170_run8Rows.map Grid.ofRows
private theorem box17503_14_gram170_run8_eq : (box17503_14_gram170_run0.bind (run row17503Orientation.signs 8 0x512021a951879276a28575a19781725182a0215051a8)) = box17503_14_gram170_run8 := by decide +kernel

private def box17503_14_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram170_run8.bind (run row17503Orientation.signs 3 0x512021a95187))).map Grid.toRows)
private def box17503_14_gram170_run16 : Option (Grid 11) := box17503_14_gram170_run16Rows.map Grid.ofRows
private theorem box17503_14_gram170_run16_eq : (box17503_14_gram170_run8.bind (run row17503Orientation.signs 3 0x512021a95187)) = box17503_14_gram170_run16 := by decide +kernel

private theorem box17503_14_gram170_run : box17503_14_gram169_left.bind (run row17503Orientation.signs 19 0x512021a951879276a28575a19781725182a0215051a850a8a087a984918487a184a1a0818031) = box17503_14_gram170_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x512021a951879276a28575a19781725182a0215051a850a8a087a984918487a184a1a0818031 box17503_14_gram170_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a951879276a28575a19781725182a0215051a8 box17503_14_gram170_run8_eq (box17503_14_gram170_run16_eq))

def box17503_14_gram170 : Tree 11 := .close 19 0x512021a951879276a28575a19781725182a0215051a850a8a087a984918487a184a1a0818031
private theorem box17503_14_gram170_checked : box17503_14_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram169_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram170_run (by decide +kernel)

private def box17503_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram169_right.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a19781a25172519041403182a021a051a850a8a984918484a140a14381a0818031))).map Grid.toRows)
private def box17503_14_gram171_run0 : Option (Grid 11) := box17503_14_gram171_run0Rows.map Grid.ofRows
private theorem box17503_14_gram171_run0_eq : (box17503_14_gram169_right.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a19781a25172519041403182a021a051a850a8a984918484a140a14381a0818031)) = box17503_14_gram171_run0 := by decide +kernel

private def box17503_14_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram171_run0.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a19781a25172519041403182a021a051a8))).map Grid.toRows)
private def box17503_14_gram171_run8 : Option (Grid 11) := box17503_14_gram171_run8Rows.map Grid.ofRows
private theorem box17503_14_gram171_run8_eq : (box17503_14_gram171_run0.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a19781a25172519041403182a021a051a8)) = box17503_14_gram171_run8 := by decide +kernel

private def box17503_14_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram171_run8.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a1))).map Grid.toRows)
private def box17503_14_gram171_run16 : Option (Grid 11) := box17503_14_gram171_run16Rows.map Grid.ofRows
private theorem box17503_14_gram171_run16_eq : (box17503_14_gram171_run8.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a1)) = box17503_14_gram171_run16 := by decide +kernel

private def box17503_14_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram171_run16.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a251425121a0a980))).map Grid.toRows)
private def box17503_14_gram171_run24 : Option (Grid 11) := box17503_14_gram171_run24Rows.map Grid.ofRows
private theorem box17503_14_gram171_run24_eq : (box17503_14_gram171_run16.bind (run row17503Orientation.signs 8 0xa0929052a94292a142a1a251425121a0a980)) = box17503_14_gram171_run24 := by decide +kernel

private def box17503_14_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram171_run24.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_14_gram171_run32 : Option (Grid 11) := box17503_14_gram171_run32Rows.map Grid.ofRows
private theorem box17503_14_gram171_run32_eq : (box17503_14_gram171_run24.bind (run row17503Orientation.signs 1 0xa092)) = box17503_14_gram171_run32 := by decide +kernel

private theorem box17503_14_gram171_run : box17503_14_gram169_right.bind (run row17503Orientation.signs 33 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a19781a25172519041403182a021a051a850a8a984918484a140a14381a0818031) = box17503_14_gram171_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a19781a25172519041403182a021a051a850a8a984918484a140a14381a0818031 box17503_14_gram171_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a19781a25172519041403182a021a051a8 box17503_14_gram171_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a1 box17503_14_gram171_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa0929052a94292a142a1a251425121a0a980 box17503_14_gram171_run24_eq (box17503_14_gram171_run32_eq))))

def box17503_14_gram171 : Tree 11 := .close 33 0xa0929052a94292a142a1a251425121a0a9804298518792769084904397a154a192a19781a25172519041403182a021a051a850a8a984918484a140a14381a0818031
private theorem box17503_14_gram171_checked : box17503_14_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram169_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram171_run (by decide +kernel)

def box17503_14_gram169 : Tree 11 := .split 12 0xa2515187a087708387a187a575a151a8518353a884a1a381 1 8 (188687280159868) box17503_14_gram170 box17503_14_gram171
private theorem box17503_14_gram169_checked : box17503_14_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram165_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram169_run box17503_14_gram169_left_eq box17503_14_gram169_right_eq box17503_14_gram170_checked box17503_14_gram171_checked

def box17503_14_gram165 : Tree 11 := .split 0 0x0 8 10 (-114367572421611) box17503_14_gram166 box17503_14_gram169
private theorem box17503_14_gram165_checked : box17503_14_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram161_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram165_run box17503_14_gram165_left_eq box17503_14_gram165_right_eq box17503_14_gram166_checked box17503_14_gram169_checked

def box17503_14_gram161 : Tree 11 := .split 2 0x84318031 1 10 (40397740279893) box17503_14_gram162 box17503_14_gram165
private theorem box17503_14_gram161_checked : box17503_14_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram159_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram161_run box17503_14_gram161_left_eq box17503_14_gram161_right_eq box17503_14_gram162_checked box17503_14_gram165_checked

def box17503_14_gram159 : Tree 11 := .split 0 0x0 1 8 (176708850399454) box17503_14_gram160 box17503_14_gram161
private theorem box17503_14_gram159_checked : box17503_14_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram137_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram159_run box17503_14_gram159_left_eq box17503_14_gram159_right_eq box17503_14_gram160_checked box17503_14_gram161_checked

def box17503_14_gram137 : Tree 11 := .split 0 0x0 8 10 (-126695877778564) box17503_14_gram138 box17503_14_gram159
theorem box17503_14_gram137_checked : box17503_14_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram125_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram137_run box17503_14_gram137_left_eq box17503_14_gram137_right_eq box17503_14_gram138_checked box17503_14_gram159_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
