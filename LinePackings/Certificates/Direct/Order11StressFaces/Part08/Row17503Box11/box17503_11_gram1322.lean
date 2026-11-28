module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1322_run : box17503_11_gram1321_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1321_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1321_left

private def box17503_11_gram1322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1321_left 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1322_left : Option (Grid 11) := box17503_11_gram1322_leftRows.map Grid.ofRows
private theorem box17503_11_gram1322_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1321_left 0 0 8 10 (-62136645636466) false = box17503_11_gram1322_left := by decide +kernel

private def box17503_11_gram1322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1321_left 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1322_right : Option (Grid 11) := box17503_11_gram1322_rightRows.map Grid.ofRows
private theorem box17503_11_gram1322_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1321_left 0 0 8 10 (-62136645636466) true = box17503_11_gram1322_right := by decide +kernel

private def box17503_11_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1322_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_11_gram1323_run0 : Option (Grid 11) := box17503_11_gram1323_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1323_run0_eq : (box17503_11_gram1322_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_11_gram1323_run0 := by decide +kernel

private theorem box17503_11_gram1323_run : box17503_11_gram1322_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_11_gram1323_run0 :=
  box17503_11_gram1323_run0_eq

private def box17503_11_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1323_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1323_left : Option (Grid 11) := box17503_11_gram1323_leftRows.map Grid.ofRows
private theorem box17503_11_gram1323_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1323_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1323_left := by decide +kernel

private def box17503_11_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1323_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1323_right : Option (Grid 11) := box17503_11_gram1323_rightRows.map Grid.ofRows
private theorem box17503_11_gram1323_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1323_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1323_right := by decide +kernel

private def box17503_11_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1323_left.bind (run row17503Orientation.signs 8 0x905292859543938182a0a2859183938182a0a2859183938182a0a285918382a054a14381a251903153a851a850a89384918484a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram1324_run0 : Option (Grid 11) := box17503_11_gram1324_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1324_run0_eq : (box17503_11_gram1323_left.bind (run row17503Orientation.signs 8 0x905292859543938182a0a2859183938182a0a2859183938182a0a285918382a054a14381a251903153a851a850a89384918484a1a3814381a0818031)) = box17503_11_gram1324_run0 := by decide +kernel

private def box17503_11_gram1324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1324_run0.bind (run row17503Orientation.signs 8 0x905292859543938182a0a2859183938182a0a2859183938182a0a285918382a054a14381a251903153a851a8))).map Grid.toRows)
private def box17503_11_gram1324_run8 : Option (Grid 11) := box17503_11_gram1324_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1324_run8_eq : (box17503_11_gram1324_run0.bind (run row17503Orientation.signs 8 0x905292859543938182a0a2859183938182a0a2859183938182a0a285918382a054a14381a251903153a851a8)) = box17503_11_gram1324_run8 := by decide +kernel

private def box17503_11_gram1324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1324_run8.bind (run row17503Orientation.signs 8 0x905292859543938182a0a2859183938182a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_11_gram1324_run16 : Option (Grid 11) := box17503_11_gram1324_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1324_run16_eq : (box17503_11_gram1324_run8.bind (run row17503Orientation.signs 8 0x905292859543938182a0a2859183938182a0a2859183938182a0a285)) = box17503_11_gram1324_run16 := by decide +kernel

private def box17503_11_gram1324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1324_run16.bind (run row17503Orientation.signs 6 0x905292859543938182a0a285))).map Grid.toRows)
private def box17503_11_gram1324_run24 : Option (Grid 11) := box17503_11_gram1324_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1324_run24_eq : (box17503_11_gram1324_run16.bind (run row17503Orientation.signs 6 0x905292859543938182a0a285)) = box17503_11_gram1324_run24 := by decide +kernel

private theorem box17503_11_gram1324_run : box17503_11_gram1323_left.bind (run row17503Orientation.signs 30 0x905292859543938182a0a2859183938182a0a2859183938182a0a285918382a054a14381a251903153a851a850a89384918484a1a3814381a0818031) = box17503_11_gram1324_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x905292859543938182a0a2859183938182a0a2859183938182a0a285918382a054a14381a251903153a851a850a89384918484a1a3814381a0818031 box17503_11_gram1324_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x905292859543938182a0a2859183938182a0a2859183938182a0a285918382a054a14381a251903153a851a8 box17503_11_gram1324_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x905292859543938182a0a2859183938182a0a2859183938182a0a285 box17503_11_gram1324_run16_eq (box17503_11_gram1324_run24_eq)))

private def box17503_11_gram1324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1324_run24 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1324_left : Option (Grid 11) := box17503_11_gram1324_leftRows.map Grid.ofRows
private theorem box17503_11_gram1324_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1324_run24 0 0 1 10 (105803749436502) false = box17503_11_gram1324_left := by decide +kernel

private def box17503_11_gram1324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1324_run24 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1324_right : Option (Grid 11) := box17503_11_gram1324_rightRows.map Grid.ofRows
private theorem box17503_11_gram1324_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1324_run24 0 0 1 10 (105803749436502) true = box17503_11_gram1324_right := by decide +kernel

private def box17503_11_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1324_left.bind (run row17503Orientation.signs 8 0x927697a192a1725121a0a940908475a140a1a081a941))).map Grid.toRows)
private def box17503_11_gram1325_run0 : Option (Grid 11) := box17503_11_gram1325_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1325_run0_eq : (box17503_11_gram1324_left.bind (run row17503Orientation.signs 8 0x927697a192a1725121a0a940908475a140a1a081a941)) = box17503_11_gram1325_run0 := by decide +kernel

private def box17503_11_gram1325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1325_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_11_gram1325_run8 : Option (Grid 11) := box17503_11_gram1325_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1325_run8_eq : (box17503_11_gram1325_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_11_gram1325_run8 := by decide +kernel

private theorem box17503_11_gram1325_run : box17503_11_gram1324_left.bind (run row17503Orientation.signs 11 0x927697a192a1725121a0a940908475a140a1a081a941) = box17503_11_gram1325_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1725121a0a940908475a140a1a081a941 box17503_11_gram1325_run0_eq (box17503_11_gram1325_run8_eq)

def box17503_11_gram1325 : Tree 11 := .close 11 0x927697a192a1725121a0a940908475a140a1a081a941
private theorem box17503_11_gram1325_checked : box17503_11_gram1325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1324_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1325_run (by decide +kernel)

private def box17503_11_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1324_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a8918475a184a1))).map Grid.toRows)
private def box17503_11_gram1326_run0 : Option (Grid 11) := box17503_11_gram1326_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1326_run0_eq : (box17503_11_gram1324_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a8918475a184a1)) = box17503_11_gram1326_run0 := by decide +kernel

private def box17503_11_gram1326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1326_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_11_gram1326_run8 : Option (Grid 11) := box17503_11_gram1326_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1326_run8_eq : (box17503_11_gram1326_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_11_gram1326_run8 := by decide +kernel

private theorem box17503_11_gram1326_run : box17503_11_gram1324_right.bind (run row17503Orientation.signs 10 0x927697a192a17251a94121a091a8918475a184a1) = box17503_11_gram1326_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a17251a94121a091a8918475a184a1 box17503_11_gram1326_run0_eq (box17503_11_gram1326_run8_eq)

def box17503_11_gram1326 : Tree 11 := .close 10 0x927697a192a17251a94121a091a8918475a184a1
private theorem box17503_11_gram1326_checked : box17503_11_gram1326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1324_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1326_run (by decide +kernel)

def box17503_11_gram1324 : Tree 11 := .split 30 0x905292859543938182a0a2859183938182a0a2859183938182a0a285918382a054a14381a251903153a851a850a89384918484a1a3814381a0818031 1 10 (105803749436502) box17503_11_gram1325 box17503_11_gram1326
private theorem box17503_11_gram1324_checked : box17503_11_gram1324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1323_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1324_run box17503_11_gram1324_left_eq box17503_11_gram1324_right_eq box17503_11_gram1325_checked box17503_11_gram1326_checked

private def box17503_11_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1323_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093814381a251215091a851a850a890a4918484a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram1327_run0 : Option (Grid 11) := box17503_11_gram1327_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1327_run0_eq : (box17503_11_gram1323_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093814381a251215091a851a850a890a4918484a140a1a0818031)) = box17503_11_gram1327_run0 := by decide +kernel

private def box17503_11_gram1327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1327_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093814381a251215091a8))).map Grid.toRows)
private def box17503_11_gram1327_run8 : Option (Grid 11) := box17503_11_gram1327_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1327_run8_eq : (box17503_11_gram1327_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093814381a251215091a8)) = box17503_11_gram1327_run8 := by decide +kernel

private def box17503_11_gram1327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1327_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_11_gram1327_run16 : Option (Grid 11) := box17503_11_gram1327_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1327_run16_eq : (box17503_11_gram1327_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a251)) = box17503_11_gram1327_run16 := by decide +kernel

private def box17503_11_gram1327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1327_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a251))).map Grid.toRows)
private def box17503_11_gram1327_run24 : Option (Grid 11) := box17503_11_gram1327_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1327_run24_eq : (box17503_11_gram1327_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a251)) = box17503_11_gram1327_run24 := by decide +kernel

private def box17503_11_gram1327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1327_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_11_gram1327_run32 : Option (Grid 11) := box17503_11_gram1327_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1327_run32_eq : (box17503_11_gram1327_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram1327_run32 := by decide +kernel

private theorem box17503_11_gram1327_run : box17503_11_gram1323_right.bind (run row17503Orientation.signs 33 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093814381a251215091a851a850a890a4918484a140a1a0818031) = box17503_11_gram1327_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093814381a251215091a851a850a890a4918484a140a1a0818031 box17503_11_gram1327_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093814381a251215091a8 box17503_11_gram1327_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a251 box17503_11_gram1327_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a25121a0a251 box17503_11_gram1327_run24_eq (box17503_11_gram1327_run32_eq))))

private def box17503_11_gram1327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1327_run32 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1327_left : Option (Grid 11) := box17503_11_gram1327_leftRows.map Grid.ofRows
private theorem box17503_11_gram1327_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1327_run32 0 0 1 10 (105803749436502) false = box17503_11_gram1327_left := by decide +kernel

private def box17503_11_gram1327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1327_run32 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1327_right : Option (Grid 11) := box17503_11_gram1327_rightRows.map Grid.ofRows
private theorem box17503_11_gram1327_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1327_run32 0 0 1 10 (105803749436502) true = box17503_11_gram1327_right := by decide +kernel

private def box17503_11_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1327_left.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a94121a051a8918475a184a1a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1328_run0 : Option (Grid 11) := box17503_11_gram1328_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1328_run0_eq : (box17503_11_gram1327_left.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a94121a051a8918475a184a1a081a25121a0)) = box17503_11_gram1328_run0 := by decide +kernel

private def box17503_11_gram1328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1328_run0.bind (run row17503Orientation.signs 7 0x512021a9927697a1a2517251a941))).map Grid.toRows)
private def box17503_11_gram1328_run8 : Option (Grid 11) := box17503_11_gram1328_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1328_run8_eq : (box17503_11_gram1328_run0.bind (run row17503Orientation.signs 7 0x512021a9927697a1a2517251a941)) = box17503_11_gram1328_run8 := by decide +kernel

private theorem box17503_11_gram1328_run : box17503_11_gram1327_left.bind (run row17503Orientation.signs 15 0x512021a9927697a1a2517251a94121a051a8918475a184a1a081a25121a0) = box17503_11_gram1328_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x512021a9927697a1a2517251a94121a051a8918475a184a1a081a25121a0 box17503_11_gram1328_run0_eq (box17503_11_gram1328_run8_eq)

def box17503_11_gram1328 : Tree 11 := .close 15 0x512021a9927697a1a2517251a94121a051a8918475a184a1a081a25121a0
private theorem box17503_11_gram1328_checked : box17503_11_gram1328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1327_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1328_run (by decide +kernel)

private def box17503_11_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1327_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a94121a093a853a891a851a850a8a2859184a94375a184a140a1a381a081a94182a0))).map Grid.toRows)
private def box17503_11_gram1329_run0 : Option (Grid 11) := box17503_11_gram1329_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1329_run0_eq : (box17503_11_gram1327_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a94121a093a853a891a851a850a8a2859184a94375a184a140a1a381a081a94182a0)) = box17503_11_gram1329_run0 := by decide +kernel

private def box17503_11_gram1329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1329_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a94121a093a853a891a851a850a8a2859184))).map Grid.toRows)
private def box17503_11_gram1329_run8 : Option (Grid 11) := box17503_11_gram1329_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1329_run8_eq : (box17503_11_gram1329_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a94121a093a853a891a851a850a8a2859184)) = box17503_11_gram1329_run8 := by decide +kernel

private def box17503_11_gram1329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1329_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a941))).map Grid.toRows)
private def box17503_11_gram1329_run16 : Option (Grid 11) := box17503_11_gram1329_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1329_run16_eq : (box17503_11_gram1329_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a941)) = box17503_11_gram1329_run16 := by decide +kernel

private def box17503_11_gram1329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1329_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943))).map Grid.toRows)
private def box17503_11_gram1329_run24 : Option (Grid 11) := box17503_11_gram1329_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1329_run24_eq : (box17503_11_gram1329_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943)) = box17503_11_gram1329_run24 := by decide +kernel

private def box17503_11_gram1329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1329_run24.bind (run row17503Orientation.signs 8 0x5420421021a940989276a943905297a1))).map Grid.toRows)
private def box17503_11_gram1329_run32 : Option (Grid 11) := box17503_11_gram1329_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1329_run32_eq : (box17503_11_gram1329_run24.bind (run row17503Orientation.signs 8 0x5420421021a940989276a943905297a1)) = box17503_11_gram1329_run32 := by decide +kernel

private theorem box17503_11_gram1329_run : box17503_11_gram1327_right.bind (run row17503Orientation.signs 40 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a94121a093a853a891a851a850a8a2859184a94375a184a140a1a381a081a94182a0) = box17503_11_gram1329_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a94121a093a853a891a851a850a8a2859184a94375a184a140a1a381a081a94182a0 box17503_11_gram1329_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a94121a093a853a891a851a850a8a2859184 box17503_11_gram1329_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a941 box17503_11_gram1329_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943 box17503_11_gram1329_run24_eq (box17503_11_gram1329_run32_eq))))

def box17503_11_gram1329 : Tree 11 := .close 40 0x5420421021a940989276a943905297a192a1a2517251502121a093a89276a943954397a175a154a14381a2517251a94121a093a853a891a851a850a8a2859184a94375a184a140a1a381a081a94182a0
private theorem box17503_11_gram1329_checked : box17503_11_gram1329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1327_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1329_run (by decide +kernel)

def box17503_11_gram1327 : Tree 11 := .split 33 0xa28582a0a28582a0a28582a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a0a25121a093814381a251215091a851a850a890a4918484a140a1a0818031 1 10 (105803749436502) box17503_11_gram1328 box17503_11_gram1329
private theorem box17503_11_gram1327_checked : box17503_11_gram1327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1323_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1327_run box17503_11_gram1327_left_eq box17503_11_gram1327_right_eq box17503_11_gram1328_checked box17503_11_gram1329_checked

def box17503_11_gram1323 : Tree 11 := .split 2 0xa083a381 1 8 (187267179800668) box17503_11_gram1324 box17503_11_gram1327
private theorem box17503_11_gram1323_checked : box17503_11_gram1323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1322_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1323_run box17503_11_gram1323_left_eq box17503_11_gram1323_right_eq box17503_11_gram1324_checked box17503_11_gram1327_checked

private def box17503_11_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1322_right.bind (run row17503Orientation.signs 8 0x87a1745187a575a154a151a8a083a381))).map Grid.toRows)
private def box17503_11_gram1330_run0 : Option (Grid 11) := box17503_11_gram1330_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1330_run0_eq : (box17503_11_gram1322_right.bind (run row17503Orientation.signs 8 0x87a1745187a575a154a151a8a083a381)) = box17503_11_gram1330_run0 := by decide +kernel

private theorem box17503_11_gram1330_run : box17503_11_gram1322_right.bind (run row17503Orientation.signs 8 0x87a1745187a575a154a151a8a083a381) = box17503_11_gram1330_run0 :=
  box17503_11_gram1330_run0_eq

private def box17503_11_gram1330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1330_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1330_left : Option (Grid 11) := box17503_11_gram1330_leftRows.map Grid.ofRows
private theorem box17503_11_gram1330_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1330_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1330_left := by decide +kernel

private def box17503_11_gram1330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1330_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1330_right : Option (Grid 11) := box17503_11_gram1330_rightRows.map Grid.ofRows
private theorem box17503_11_gram1330_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1330_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1330_right := by decide +kernel

private def box17503_11_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1330_left.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a154a193814381a2519031215053a851a850a8918487a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1331_run0 : Option (Grid 11) := box17503_11_gram1331_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1331_run0_eq : (box17503_11_gram1330_left.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a154a193814381a2519031215053a851a850a8918487a184a1a3819381a0818031)) = box17503_11_gram1331_run0 := by decide +kernel

private def box17503_11_gram1331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1331_run0.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a154a193814381a2519031215053a851a8))).map Grid.toRows)
private def box17503_11_gram1331_run8 : Option (Grid 11) := box17503_11_gram1331_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1331_run8_eq : (box17503_11_gram1331_run0.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a154a193814381a2519031215053a851a8)) = box17503_11_gram1331_run8 := by decide +kernel

private def box17503_11_gram1331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1331_run8.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a1))).map Grid.toRows)
private def box17503_11_gram1331_run16 : Option (Grid 11) := box17503_11_gram1331_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1331_run16_eq : (box17503_11_gram1331_run8.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a1)) = box17503_11_gram1331_run16 := by decide +kernel

private def box17503_11_gram1331_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1331_run16.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183))).map Grid.toRows)
private def box17503_11_gram1331_run24 : Option (Grid 11) := box17503_11_gram1331_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1331_run24_eq : (box17503_11_gram1331_run16.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183)) = box17503_11_gram1331_run24 := by decide +kernel

private def box17503_11_gram1331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1331_run24.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543))).map Grid.toRows)
private def box17503_11_gram1331_run32 : Option (Grid 11) := box17503_11_gram1331_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1331_run32_eq : (box17503_11_gram1331_run24.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543)) = box17503_11_gram1331_run32 := by decide +kernel

private def box17503_11_gram1331_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1331_run32.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1))).map Grid.toRows)
private def box17503_11_gram1331_run40 : Option (Grid 11) := box17503_11_gram1331_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1331_run40_eq : (box17503_11_gram1331_run32.bind (run row17503Orientation.signs 8 0x42104098219791877296927692859762905242a1)) = box17503_11_gram1331_run40 := by decide +kernel

private def box17503_11_gram1331_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1331_run40.bind (run row17503Orientation.signs 2 0x42104098))).map Grid.toRows)
private def box17503_11_gram1331_run48 : Option (Grid 11) := box17503_11_gram1331_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1331_run48_eq : (box17503_11_gram1331_run40.bind (run row17503Orientation.signs 2 0x42104098)) = box17503_11_gram1331_run48 := by decide +kernel

private theorem box17503_11_gram1331_run : box17503_11_gram1330_left.bind (run row17503Orientation.signs 50 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a154a193814381a2519031215053a851a850a8918487a184a1a3819381a0818031) = box17503_11_gram1331_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a154a193814381a2519031215053a851a850a8918487a184a1a3819381a0818031 box17503_11_gram1331_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a154a193814381a2519031215053a851a8 box17503_11_gram1331_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a1 box17503_11_gram1331_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183 box17503_11_gram1331_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543 box17503_11_gram1331_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x42104098219791877296927692859762905242a1 box17503_11_gram1331_run40_eq (box17503_11_gram1331_run48_eq))))))

def box17503_11_gram1331 : Tree 11 := .close 50 0x42104098219791877296927692859762905242a1725182a021a072969276a28592859543978193817251425182a021a0a2859183938182a0a2859183938182a0918375a154a193814381a2519031215053a851a850a8918487a184a1a3819381a0818031
private theorem box17503_11_gram1331_checked : box17503_11_gram1331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1330_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1331_run (by decide +kernel)

private def box17503_11_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1330_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a28582a0a251215091a851a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram1332_run0 : Option (Grid 11) := box17503_11_gram1332_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1332_run0_eq : (box17503_11_gram1330_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a28582a0a251215091a851a850a8918484a1a0818031)) = box17503_11_gram1332_run0 := by decide +kernel

private def box17503_11_gram1332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1332_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a28582a0a251))).map Grid.toRows)
private def box17503_11_gram1332_run8 : Option (Grid 11) := box17503_11_gram1332_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1332_run8_eq : (box17503_11_gram1332_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a28582a0a251)) = box17503_11_gram1332_run8 := by decide +kernel

private def box17503_11_gram1332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1332_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a2859381))).map Grid.toRows)
private def box17503_11_gram1332_run16 : Option (Grid 11) := box17503_11_gram1332_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1332_run16_eq : (box17503_11_gram1332_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a2859381)) = box17503_11_gram1332_run16 := by decide +kernel

private def box17503_11_gram1332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1332_run16.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285918382a0))).map Grid.toRows)
private def box17503_11_gram1332_run24 : Option (Grid 11) := box17503_11_gram1332_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1332_run24_eq : (box17503_11_gram1332_run16.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a285918382a0)) = box17503_11_gram1332_run24 := by decide +kernel

private theorem box17503_11_gram1332_run : box17503_11_gram1330_right.bind (run row17503Orientation.signs 31 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a28582a0a251215091a851a850a8918484a1a0818031) = box17503_11_gram1332_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a28582a0a251215091a851a850a8918484a1a0818031 box17503_11_gram1332_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a28582a0a251 box17503_11_gram1332_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a2859381 box17503_11_gram1332_run16_eq (box17503_11_gram1332_run24_eq)))

private def box17503_11_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1332_run24 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram1332_left : Option (Grid 11) := box17503_11_gram1332_leftRows.map Grid.ofRows
private theorem box17503_11_gram1332_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1332_run24 0 0 1 10 (105803749436502) false = box17503_11_gram1332_left := by decide +kernel

private def box17503_11_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1332_run24 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram1332_right : Option (Grid 11) := box17503_11_gram1332_rightRows.map Grid.ofRows
private theorem box17503_11_gram1332_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1332_run24 0 0 1 10 (105803749436502) true = box17503_11_gram1332_right := by decide +kernel

private def box17503_11_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1332_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a143817251a94182a021a093a853a8918475a184a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1333_run0 : Option (Grid 11) := box17503_11_gram1333_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1333_run0_eq : (box17503_11_gram1332_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a143817251a94182a021a093a853a8918475a184a1a381a081a941)) = box17503_11_gram1333_run0 := by decide +kernel

private def box17503_11_gram1333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1333_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a143817251a94182a021a0))).map Grid.toRows)
private def box17503_11_gram1333_run8 : Option (Grid 11) := box17503_11_gram1333_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1333_run8_eq : (box17503_11_gram1333_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a143817251a94182a021a0)) = box17503_11_gram1333_run8 := by decide +kernel

private def box17503_11_gram1333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1333_run8.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_11_gram1333_run16 : Option (Grid 11) := box17503_11_gram1333_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1333_run16_eq : (box17503_11_gram1333_run8.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_11_gram1333_run16 := by decide +kernel

private theorem box17503_11_gram1333_run : box17503_11_gram1332_left.bind (run row17503Orientation.signs 18 0x92769285954397a154a143817251a94182a021a093a853a8918475a184a1a381a081a941) = box17503_11_gram1333_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92769285954397a154a143817251a94182a021a093a853a8918475a184a1a381a081a941 box17503_11_gram1333_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92769285954397a154a143817251a94182a021a0 box17503_11_gram1333_run8_eq (box17503_11_gram1333_run16_eq))

def box17503_11_gram1333 : Tree 11 := .close 18 0x92769285954397a154a143817251a94182a021a093a853a8918475a184a1a381a081a941
private theorem box17503_11_gram1333_checked : box17503_11_gram1333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1332_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1333_run (by decide +kernel)

private def box17503_11_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1332_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1438172514251a94182a021a093a853a891a851a8a285918475a184a174a1a381a081a94182a0))).map Grid.toRows)
private def box17503_11_gram1334_run0 : Option (Grid 11) := box17503_11_gram1334_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1334_run0_eq : (box17503_11_gram1332_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1438172514251a94182a021a093a853a891a851a8a285918475a184a174a1a381a081a94182a0)) = box17503_11_gram1334_run0 := by decide +kernel

private def box17503_11_gram1334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1334_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1438172514251a94182a021a093a853a891a851a8a285))).map Grid.toRows)
private def box17503_11_gram1334_run8 : Option (Grid 11) := box17503_11_gram1334_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1334_run8_eq : (box17503_11_gram1334_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1438172514251a94182a021a093a853a891a851a8a285)) = box17503_11_gram1334_run8 := by decide +kernel

private def box17503_11_gram1334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1334_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1438172514251))).map Grid.toRows)
private def box17503_11_gram1334_run16 : Option (Grid 11) := box17503_11_gram1334_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1334_run16_eq : (box17503_11_gram1334_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1438172514251)) = box17503_11_gram1334_run16 := by decide +kernel

private def box17503_11_gram1334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1334_run16.bind (run row17503Orientation.signs 5 0x429882a742a772969276))).map Grid.toRows)
private def box17503_11_gram1334_run24 : Option (Grid 11) := box17503_11_gram1334_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1334_run24_eq : (box17503_11_gram1334_run16.bind (run row17503Orientation.signs 5 0x429882a742a772969276)) = box17503_11_gram1334_run24 := by decide +kernel

private theorem box17503_11_gram1334_run : box17503_11_gram1332_right.bind (run row17503Orientation.signs 29 0x429882a742a772969276a2859285954397a154a1438172514251a94182a021a093a853a891a851a8a285918475a184a174a1a381a081a94182a0) = box17503_11_gram1334_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x429882a742a772969276a2859285954397a154a1438172514251a94182a021a093a853a891a851a8a285918475a184a174a1a381a081a94182a0 box17503_11_gram1334_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x429882a742a772969276a2859285954397a154a1438172514251a94182a021a093a853a891a851a8a285 box17503_11_gram1334_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x429882a742a772969276a2859285954397a154a1438172514251 box17503_11_gram1334_run16_eq (box17503_11_gram1334_run24_eq)))

def box17503_11_gram1334 : Tree 11 := .close 29 0x429882a742a772969276a2859285954397a154a1438172514251a94182a021a093a853a891a851a8a285918475a184a174a1a381a081a94182a0
private theorem box17503_11_gram1334_checked : box17503_11_gram1334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1332_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1334_run (by decide +kernel)

def box17503_11_gram1332 : Tree 11 := .split 31 0xa28582a0a28582a0a285918382a0a28582a0a28582a0a28582a0a285938182a0a2859183938182a0a28582a0a251215091a851a850a8918484a1a0818031 1 10 (105803749436502) box17503_11_gram1333 box17503_11_gram1334
private theorem box17503_11_gram1332_checked : box17503_11_gram1332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1330_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1332_run box17503_11_gram1332_left_eq box17503_11_gram1332_right_eq box17503_11_gram1333_checked box17503_11_gram1334_checked

def box17503_11_gram1330 : Tree 11 := .split 8 0x87a1745187a575a154a151a8a083a381 1 8 (187267179800668) box17503_11_gram1331 box17503_11_gram1332
private theorem box17503_11_gram1330_checked : box17503_11_gram1330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1322_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1330_run box17503_11_gram1330_left_eq box17503_11_gram1330_right_eq box17503_11_gram1331_checked box17503_11_gram1332_checked

def box17503_11_gram1322 : Tree 11 := .split 0 0x0 8 10 (-62136645636466) box17503_11_gram1323 box17503_11_gram1330
theorem box17503_11_gram1322_checked : box17503_11_gram1322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1321_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1322_run box17503_11_gram1322_left_eq box17503_11_gram1322_right_eq box17503_11_gram1323_checked box17503_11_gram1330_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
