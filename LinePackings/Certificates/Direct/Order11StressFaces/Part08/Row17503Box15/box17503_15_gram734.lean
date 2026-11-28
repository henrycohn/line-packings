module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram722_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_15_gram734_run0 : Option (Grid 11) := box17503_15_gram734_run0Rows.map Grid.ofRows
private theorem box17503_15_gram734_run0_eq : (box17503_15_gram722_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram734_run0 := by decide +kernel

private theorem box17503_15_gram734_run : box17503_15_gram722_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram734_run0 :=
  box17503_15_gram734_run0_eq

private def box17503_15_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram734_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram734_left : Option (Grid 11) := box17503_15_gram734_leftRows.map Grid.ofRows
private theorem box17503_15_gram734_left_eq : splitChild? row17503Orientation.signs box17503_15_gram734_run0 0 0 1 10 (90587810997658) false = box17503_15_gram734_left := by decide +kernel

private def box17503_15_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram734_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram734_right : Option (Grid 11) := box17503_15_gram734_rightRows.map Grid.ofRows
private theorem box17503_15_gram734_right_eq : splitChild? row17503Orientation.signs box17503_15_gram734_run0 0 0 1 10 (90587810997658) true = box17503_15_gram734_right := by decide +kernel

private def box17503_15_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram734_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_15_gram735_run0 : Option (Grid 11) := box17503_15_gram735_run0Rows.map Grid.ofRows
private theorem box17503_15_gram735_run0_eq : (box17503_15_gram734_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_15_gram735_run0 := by decide +kernel

private theorem box17503_15_gram735_run : box17503_15_gram734_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_15_gram735_run0 :=
  box17503_15_gram735_run0_eq

private def box17503_15_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram735_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram735_left : Option (Grid 11) := box17503_15_gram735_leftRows.map Grid.ofRows
private theorem box17503_15_gram735_left_eq : splitChild? row17503Orientation.signs box17503_15_gram735_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram735_left := by decide +kernel

private def box17503_15_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram735_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram735_right : Option (Grid 11) := box17503_15_gram735_rightRows.map Grid.ofRows
private theorem box17503_15_gram735_right_eq : splitChild? row17503Orientation.signs box17503_15_gram735_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram735_right := by decide +kernel

private theorem box17503_15_gram736_run : box17503_15_gram735_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram735_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram735_left

private def box17503_15_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram735_left 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram736_left : Option (Grid 11) := box17503_15_gram736_leftRows.map Grid.ofRows
private theorem box17503_15_gram736_left_eq : splitChild? row17503Orientation.signs box17503_15_gram735_left 0 0 1 8 (189161105121101) false = box17503_15_gram736_left := by decide +kernel

private def box17503_15_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram735_left 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram736_right : Option (Grid 11) := box17503_15_gram736_rightRows.map Grid.ofRows
private theorem box17503_15_gram736_right_eq : splitChild? row17503Orientation.signs box17503_15_gram735_left 0 0 1 8 (189161105121101) true = box17503_15_gram736_right := by decide +kernel

private def box17503_15_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram736_left.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981748143814081a251903153a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram737_run0 : Option (Grid 11) := box17503_15_gram737_run0Rows.map Grid.ofRows
private theorem box17503_15_gram737_run0_eq : (box17503_15_gram736_left.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981748143814081a251903153a851a850a89384918487a384a1a3814381a0818031)) = box17503_15_gram737_run0 := by decide +kernel

private def box17503_15_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram737_run0.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981748143814081a251903153a851a850a8))).map Grid.toRows)
private def box17503_15_gram737_run8 : Option (Grid 11) := box17503_15_gram737_run8Rows.map Grid.ofRows
private theorem box17503_15_gram737_run8_eq : (box17503_15_gram737_run0.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981748143814081a251903153a851a850a8)) = box17503_15_gram737_run8 := by decide +kernel

private def box17503_15_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram737_run8.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981))).map Grid.toRows)
private def box17503_15_gram737_run16 : Option (Grid 11) := box17503_15_gram737_run16Rows.map Grid.ofRows
private theorem box17503_15_gram737_run16_eq : (box17503_15_gram737_run8.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981)) = box17503_15_gram737_run16 := by decide +kernel

private def box17503_15_gram737_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram737_run16.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a28591839543))).map Grid.toRows)
private def box17503_15_gram737_run24 : Option (Grid 11) := box17503_15_gram737_run24Rows.map Grid.ofRows
private theorem box17503_15_gram737_run24_eq : (box17503_15_gram737_run16.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a28591839543)) = box17503_15_gram737_run24 := by decide +kernel

private def box17503_15_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram737_run24.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a28572514251))).map Grid.toRows)
private def box17503_15_gram737_run32 : Option (Grid 11) := box17503_15_gram737_run32Rows.map Grid.ofRows
private theorem box17503_15_gram737_run32_eq : (box17503_15_gram737_run24.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a28572514251)) = box17503_15_gram737_run32 := by decide +kernel

private def box17503_15_gram737_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram737_run32.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a1))).map Grid.toRows)
private def box17503_15_gram737_run40 : Option (Grid 11) := box17503_15_gram737_run40Rows.map Grid.ofRows
private theorem box17503_15_gram737_run40_eq : (box17503_15_gram737_run32.bind (run row17503Orientation.signs 8 0x9276928597a48294429392433240a92042989276a285905292a1)) = box17503_15_gram737_run40 := by decide +kernel

private def box17503_15_gram737_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram737_run40.bind (run row17503Orientation.signs 5 0x9276928597a482944293))).map Grid.toRows)
private def box17503_15_gram737_run48 : Option (Grid 11) := box17503_15_gram737_run48Rows.map Grid.ofRows
private theorem box17503_15_gram737_run48_eq : (box17503_15_gram737_run40.bind (run row17503Orientation.signs 5 0x9276928597a482944293)) = box17503_15_gram737_run48 := by decide +kernel

private theorem box17503_15_gram737_run : box17503_15_gram736_left.bind (run row17503Orientation.signs 53 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981748143814081a251903153a851a850a89384918487a384a1a3814381a0818031) = box17503_15_gram737_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981748143814081a251903153a851a850a89384918487a384a1a3814381a0818031 box17503_15_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981748143814081a251903153a851a850a8 box17503_15_gram737_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981 box17503_15_gram737_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a28591839543 box17503_15_gram737_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a28572514251 box17503_15_gram737_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x9276928597a48294429392433240a92042989276a285905292a1 box17503_15_gram737_run40_eq (box17503_15_gram737_run48_eq))))))

def box17503_15_gram737 : Tree 11 := .close 53 0x9276928597a48294429392433240a92042989276a285905292a142a1725182a021a09276a2857251425182a021a0a285978182a0a2859183954382a09384908487a175a174a154a1a981748143814081a251903153a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_15_gram737_checked : box17503_15_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram736_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram737_run (by decide +kernel)

private def box17503_15_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram736_right.bind (run row17503Orientation.signs 8 0x4381a2519031215051a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_15_gram738_run0 : Option (Grid 11) := box17503_15_gram738_run0Rows.map Grid.ofRows
private theorem box17503_15_gram738_run0_eq : (box17503_15_gram736_right.bind (run row17503Orientation.signs 8 0x4381a2519031215051a850a89384918484a14381a0818031)) = box17503_15_gram738_run0 := by decide +kernel

private def box17503_15_gram738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram738_run0.bind (run row17503Orientation.signs 4 0x4381a25190312150))).map Grid.toRows)
private def box17503_15_gram738_run8 : Option (Grid 11) := box17503_15_gram738_run8Rows.map Grid.ofRows
private theorem box17503_15_gram738_run8_eq : (box17503_15_gram738_run0.bind (run row17503Orientation.signs 4 0x4381a25190312150)) = box17503_15_gram738_run8 := by decide +kernel

private theorem box17503_15_gram738_run : box17503_15_gram736_right.bind (run row17503Orientation.signs 12 0x4381a2519031215051a850a89384918484a14381a0818031) = box17503_15_gram738_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x4381a2519031215051a850a89384918484a14381a0818031 box17503_15_gram738_run0_eq (box17503_15_gram738_run8_eq)

private def box17503_15_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram738_run8 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram738_left : Option (Grid 11) := box17503_15_gram738_leftRows.map Grid.ofRows
private theorem box17503_15_gram738_left_eq : splitChild? row17503Orientation.signs box17503_15_gram738_run8 0 0 1 10 (84448490776068) false = box17503_15_gram738_left := by decide +kernel

private def box17503_15_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram738_run8 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram738_right : Option (Grid 11) := box17503_15_gram738_rightRows.map Grid.ofRows
private theorem box17503_15_gram738_right_eq : splitChild? row17503Orientation.signs box17503_15_gram738_run8 0 0 1 10 (84448490776068) true = box17503_15_gram738_right := by decide +kernel

private def box17503_15_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram738_left.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a09276954397a1a981a2517251215053a851a850a89384918475a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram739_run0 : Option (Grid 11) := box17503_15_gram739_run0Rows.map Grid.ofRows
private theorem box17503_15_gram739_run0_eq : (box17503_15_gram738_left.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a09276954397a1a981a2517251215053a851a850a89384918475a184a154a140a1a381a081)) = box17503_15_gram739_run0 := by decide +kernel

private def box17503_15_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram739_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a09276954397a1a981a2517251215053a851a850a8))).map Grid.toRows)
private def box17503_15_gram739_run8 : Option (Grid 11) := box17503_15_gram739_run8Rows.map Grid.ofRows
private theorem box17503_15_gram739_run8_eq : (box17503_15_gram739_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a09276954397a1a981a2517251215053a851a850a8)) = box17503_15_gram739_run8 := by decide +kernel

private def box17503_15_gram739_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram739_run8.bind (run row17503Orientation.signs 7 0x8094905292a1a25121a092769543))).map Grid.toRows)
private def box17503_15_gram739_run16 : Option (Grid 11) := box17503_15_gram739_run16Rows.map Grid.ofRows
private theorem box17503_15_gram739_run16_eq : (box17503_15_gram739_run8.bind (run row17503Orientation.signs 7 0x8094905292a1a25121a092769543)) = box17503_15_gram739_run16 := by decide +kernel

private theorem box17503_15_gram739_run : box17503_15_gram738_left.bind (run row17503Orientation.signs 23 0x8094905292a1a25121a09276954397a1a981a2517251215053a851a850a89384918475a184a154a140a1a381a081) = box17503_15_gram739_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292a1a25121a09276954397a1a981a2517251215053a851a850a89384918475a184a154a140a1a381a081 box17503_15_gram739_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a25121a09276954397a1a981a2517251215053a851a850a8 box17503_15_gram739_run8_eq (box17503_15_gram739_run16_eq))

def box17503_15_gram739 : Tree 11 := .close 23 0x8094905292a1a25121a09276954397a1a981a2517251215053a851a850a89384918475a184a154a140a1a381a081
private theorem box17503_15_gram739_checked : box17503_15_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram738_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram739_run (by decide +kernel)

private def box17503_15_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram738_right.bind (run row17503Orientation.signs 8 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a2517251a94121a053a891a851a850a893849184908475a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram740_run0 : Option (Grid 11) := box17503_15_gram740_run0Rows.map Grid.ofRows
private theorem box17503_15_gram740_run0_eq : (box17503_15_gram738_right.bind (run row17503Orientation.signs 8 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a2517251a94121a053a891a851a850a893849184908475a184a154a140a1a381a081)) = box17503_15_gram740_run0 := by decide +kernel

private def box17503_15_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram740_run0.bind (run row17503Orientation.signs 8 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a2517251a94121a053a891a851a850a89384))).map Grid.toRows)
private def box17503_15_gram740_run8 : Option (Grid 11) := box17503_15_gram740_run8Rows.map Grid.ofRows
private theorem box17503_15_gram740_run8_eq : (box17503_15_gram740_run0.bind (run row17503Orientation.signs 8 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a2517251a94121a053a891a851a850a89384)) = box17503_15_gram740_run8 := by decide +kernel

private def box17503_15_gram740_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram740_run8.bind (run row17503Orientation.signs 8 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a251))).map Grid.toRows)
private def box17503_15_gram740_run16 : Option (Grid 11) := box17503_15_gram740_run16Rows.map Grid.ofRows
private theorem box17503_15_gram740_run16_eq : (box17503_15_gram740_run8.bind (run row17503Orientation.signs 8 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a251)) = box17503_15_gram740_run16 := by decide +kernel

private def box17503_15_gram740_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram740_run16.bind (run row17503Orientation.signs 8 0x5421429092402140421021a940989276905292a1a2517251))).map Grid.toRows)
private def box17503_15_gram740_run24 : Option (Grid 11) := box17503_15_gram740_run24Rows.map Grid.ofRows
private theorem box17503_15_gram740_run24_eq : (box17503_15_gram740_run16.bind (run row17503Orientation.signs 8 0x5421429092402140421021a940989276905292a1a2517251)) = box17503_15_gram740_run24 := by decide +kernel

private def box17503_15_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram740_run24.bind (run row17503Orientation.signs 4 0x5421429092402140))).map Grid.toRows)
private def box17503_15_gram740_run32 : Option (Grid 11) := box17503_15_gram740_run32Rows.map Grid.ofRows
private theorem box17503_15_gram740_run32_eq : (box17503_15_gram740_run24.bind (run row17503Orientation.signs 4 0x5421429092402140)) = box17503_15_gram740_run32 := by decide +kernel

private theorem box17503_15_gram740_run : box17503_15_gram738_right.bind (run row17503Orientation.signs 36 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a2517251a94121a053a891a851a850a893849184908475a184a154a140a1a381a081) = box17503_15_gram740_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a2517251a94121a053a891a851a850a893849184908475a184a154a140a1a381a081 box17503_15_gram740_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a2517251a94121a053a891a851a850a89384 box17503_15_gram740_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a251 box17503_15_gram740_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x5421429092402140421021a940989276905292a1a2517251 box17503_15_gram740_run24_eq (box17503_15_gram740_run32_eq))))

def box17503_15_gram740 : Tree 11 := .close 36 0x5421429092402140421021a940989276905292a1a2517251425121a09276954397a175a14381a2517251a94121a053a891a851a850a893849184908475a184a154a140a1a381a081
private theorem box17503_15_gram740_checked : box17503_15_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram738_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram740_run (by decide +kernel)

def box17503_15_gram738 : Tree 11 := .split 12 0x4381a2519031215051a850a89384918484a14381a0818031 1 10 (84448490776068) box17503_15_gram739 box17503_15_gram740
private theorem box17503_15_gram738_checked : box17503_15_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram736_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram738_run box17503_15_gram738_left_eq box17503_15_gram738_right_eq box17503_15_gram739_checked box17503_15_gram740_checked

def box17503_15_gram736 : Tree 11 := .split 0 0x0 1 8 (189161105121101) box17503_15_gram737 box17503_15_gram738
private theorem box17503_15_gram736_checked : box17503_15_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram735_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram736_run box17503_15_gram736_left_eq box17503_15_gram736_right_eq box17503_15_gram737_checked box17503_15_gram738_checked

private def box17503_15_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram735_right.bind (run row17503Orientation.signs 3 0x87a575a151a8))).map Grid.toRows)
private def box17503_15_gram741_run0 : Option (Grid 11) := box17503_15_gram741_run0Rows.map Grid.ofRows
private theorem box17503_15_gram741_run0_eq : (box17503_15_gram735_right.bind (run row17503Orientation.signs 3 0x87a575a151a8)) = box17503_15_gram741_run0 := by decide +kernel

private theorem box17503_15_gram741_run : box17503_15_gram735_right.bind (run row17503Orientation.signs 3 0x87a575a151a8) = box17503_15_gram741_run0 :=
  box17503_15_gram741_run0_eq

private def box17503_15_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram741_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram741_left : Option (Grid 11) := box17503_15_gram741_leftRows.map Grid.ofRows
private theorem box17503_15_gram741_left_eq : splitChild? row17503Orientation.signs box17503_15_gram741_run0 0 0 1 8 (189161105121101) false = box17503_15_gram741_left := by decide +kernel

private def box17503_15_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram741_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram741_right : Option (Grid 11) := box17503_15_gram741_rightRows.map Grid.ofRows
private theorem box17503_15_gram741_right_eq : splitChild? row17503Orientation.signs box17503_15_gram741_run0 0 0 1 8 (189161105121101) true = box17503_15_gram741_right := by decide +kernel

private def box17503_15_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram741_left.bind (run row17503Orientation.signs 8 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a871a851a870a850a8a087938491849183708387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram742_run0 : Option (Grid 11) := box17503_15_gram742_run0Rows.map Grid.ofRows
private theorem box17503_15_gram742_run0_eq : (box17503_15_gram741_left.bind (run row17503Orientation.signs 8 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a871a851a870a850a8a087938491849183708387a184a1a38193814381a0818031)) = box17503_15_gram742_run0 := by decide +kernel

private def box17503_15_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram742_run0.bind (run row17503Orientation.signs 8 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a871a851a870a850a8a087938491849183))).map Grid.toRows)
private def box17503_15_gram742_run8 : Option (Grid 11) := box17503_15_gram742_run8Rows.map Grid.ofRows
private theorem box17503_15_gram742_run8_eq : (box17503_15_gram742_run0.bind (run row17503Orientation.signs 8 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a871a851a870a850a8a087938491849183)) = box17503_15_gram742_run8 := by decide +kernel

private def box17503_15_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram742_run8.bind (run row17503Orientation.signs 8 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a8))).map Grid.toRows)
private def box17503_15_gram742_run16 : Option (Grid 11) := box17503_15_gram742_run16Rows.map Grid.ofRows
private theorem box17503_15_gram742_run16_eq : (box17503_15_gram742_run8.bind (run row17503Orientation.signs 8 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a8)) = box17503_15_gram742_run16 := by decide +kernel

private def box17503_15_gram742_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram742_run16.bind (run row17503Orientation.signs 8 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1))).map Grid.toRows)
private def box17503_15_gram742_run24 : Option (Grid 11) := box17503_15_gram742_run24Rows.map Grid.ofRows
private theorem box17503_15_gram742_run24_eq : (box17503_15_gram742_run16.bind (run row17503Orientation.signs 8 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1)) = box17503_15_gram742_run24 := by decide +kernel

private def box17503_15_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram742_run24.bind (run row17503Orientation.signs 8 0x905295a19231a92121a0321021a99276a285728591839543))).map Grid.toRows)
private def box17503_15_gram742_run32 : Option (Grid 11) := box17503_15_gram742_run32Rows.map Grid.ofRows
private theorem box17503_15_gram742_run32_eq : (box17503_15_gram742_run24.bind (run row17503Orientation.signs 8 0x905295a19231a92121a0321021a99276a285728591839543)) = box17503_15_gram742_run32 := by decide +kernel

private def box17503_15_gram742_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram742_run32.bind (run row17503Orientation.signs 4 0x905295a19231a921))).map Grid.toRows)
private def box17503_15_gram742_run40 : Option (Grid 11) := box17503_15_gram742_run40Rows.map Grid.ofRows
private theorem box17503_15_gram742_run40_eq : (box17503_15_gram742_run32.bind (run row17503Orientation.signs 4 0x905295a19231a921)) = box17503_15_gram742_run40 := by decide +kernel

private theorem box17503_15_gram742_run : box17503_15_gram741_left.bind (run row17503Orientation.signs 44 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a871a851a870a850a8a087938491849183708387a184a1a38193814381a0818031) = box17503_15_gram742_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a871a851a870a850a8a087938491849183708387a184a1a38193814381a0818031 box17503_15_gram742_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a871a851a870a850a8a087938491849183 box17503_15_gram742_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a8 box17503_15_gram742_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1 box17503_15_gram742_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x905295a19231a92121a0321021a99276a285728591839543 box17503_15_gram742_run32_eq (box17503_15_gram742_run40_eq)))))

def box17503_15_gram742 : Tree 11 := .close 44 0x905295a19231a92121a0321021a99276a2857285918395439781938182a0a0879084918375a154a1a981938143814081a2519031215053a871a851a870a850a8a087938491849183708387a184a1a38193814381a0818031
private theorem box17503_15_gram742_checked : box17503_15_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram741_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram742_run (by decide +kernel)

private def box17503_15_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram741_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393814381903191a851a89384918484a143818031))).map Grid.toRows)
private def box17503_15_gram743_run0 : Option (Grid 11) := box17503_15_gram743_run0Rows.map Grid.ofRows
private theorem box17503_15_gram743_run0_eq : (box17503_15_gram741_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393814381903191a851a89384918484a143818031)) = box17503_15_gram743_run0 := by decide +kernel

private def box17503_15_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram743_run0.bind (run row17503Orientation.signs 7 0x9183938191839381918393814381))).map Grid.toRows)
private def box17503_15_gram743_run8 : Option (Grid 11) := box17503_15_gram743_run8Rows.map Grid.ofRows
private theorem box17503_15_gram743_run8_eq : (box17503_15_gram743_run0.bind (run row17503Orientation.signs 7 0x9183938191839381918393814381)) = box17503_15_gram743_run8 := by decide +kernel

private theorem box17503_15_gram743_run : box17503_15_gram741_right.bind (run row17503Orientation.signs 15 0x9183938191839381918393814381903191a851a89384918484a143818031) = box17503_15_gram743_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9183938191839381918393814381903191a851a89384918484a143818031 box17503_15_gram743_run0_eq (box17503_15_gram743_run8_eq)

private def box17503_15_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram743_run8 0 0 1 10 (84448490776068) false).map Grid.toRows)
private def box17503_15_gram743_left : Option (Grid 11) := box17503_15_gram743_leftRows.map Grid.ofRows
private theorem box17503_15_gram743_left_eq : splitChild? row17503Orientation.signs box17503_15_gram743_run8 0 0 1 10 (84448490776068) false = box17503_15_gram743_left := by decide +kernel

private def box17503_15_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram743_run8 0 0 1 10 (84448490776068) true).map Grid.toRows)
private def box17503_15_gram743_right : Option (Grid 11) := box17503_15_gram743_rightRows.map Grid.ofRows
private theorem box17503_15_gram743_right_eq : splitChild? row17503Orientation.signs box17503_15_gram743_run8 0 0 1 10 (84448490776068) true = box17503_15_gram743_right := by decide +kernel

private def box17503_15_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram743_left.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941215053a871a851a850a8938491849084918387a175a184a140a1a3819381a081))).map Grid.toRows)
private def box17503_15_gram744_run0 : Option (Grid 11) := box17503_15_gram744_run0Rows.map Grid.ofRows
private theorem box17503_15_gram744_run0_eq : (box17503_15_gram743_left.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941215053a871a851a850a8938491849084918387a175a184a140a1a3819381a081)) = box17503_15_gram744_run0 := by decide +kernel

private def box17503_15_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram744_run0.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941215053a871a851a850a8938491849084))).map Grid.toRows)
private def box17503_15_gram744_run8 : Option (Grid 11) := box17503_15_gram744_run8Rows.map Grid.ofRows
private theorem box17503_15_gram744_run8_eq : (box17503_15_gram744_run0.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941215053a871a851a850a8938491849084)) = box17503_15_gram744_run8 := by decide +kernel

private def box17503_15_gram744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram744_run8.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941))).map Grid.toRows)
private def box17503_15_gram744_run16 : Option (Grid 11) := box17503_15_gram744_run16Rows.map Grid.ofRows
private theorem box17503_15_gram744_run16_eq : (box17503_15_gram744_run8.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941)) = box17503_15_gram744_run16 := by decide +kernel

private def box17503_15_gram744_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram744_run16.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183))).map Grid.toRows)
private def box17503_15_gram744_run24 : Option (Grid 11) := box17503_15_gram744_run24Rows.map Grid.ofRows
private theorem box17503_15_gram744_run24_eq : (box17503_15_gram744_run16.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183)) = box17503_15_gram744_run24 := by decide +kernel

private def box17503_15_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram744_run24.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a285918395439052))).map Grid.toRows)
private def box17503_15_gram744_run32 : Option (Grid 11) := box17503_15_gram744_run32Rows.map Grid.ofRows
private theorem box17503_15_gram744_run32_eq : (box17503_15_gram744_run24.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a285918395439052)) = box17503_15_gram744_run32 := by decide +kernel

private def box17503_15_gram744_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram744_run32.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a941))).map Grid.toRows)
private def box17503_15_gram744_run40 : Option (Grid 11) := box17503_15_gram744_run40Rows.map Grid.ofRows
private theorem box17503_15_gram744_run40_eq : (box17503_15_gram744_run32.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a941)) = box17503_15_gram744_run40 := by decide +kernel

private def box17503_15_gram744_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram744_run40.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a94098))).map Grid.toRows)
private def box17503_15_gram744_run48 : Option (Grid 11) := box17503_15_gram744_run48Rows.map Grid.ofRows
private theorem box17503_15_gram744_run48_eq : (box17503_15_gram744_run40.bind (run row17503Orientation.signs 8 0x943242a1a251a2909380a940324021404310421021a94098)) = box17503_15_gram744_run48 := by decide +kernel

private def box17503_15_gram744_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram744_run48.bind (run row17503Orientation.signs 4 0x943242a1a251a290))).map Grid.toRows)
private def box17503_15_gram744_run56 : Option (Grid 11) := box17503_15_gram744_run56Rows.map Grid.ofRows
private theorem box17503_15_gram744_run56_eq : (box17503_15_gram744_run48.bind (run row17503Orientation.signs 4 0x943242a1a251a290)) = box17503_15_gram744_run56 := by decide +kernel

private theorem box17503_15_gram744_run : box17503_15_gram743_left.bind (run row17503Orientation.signs 60 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941215053a871a851a850a8938491849084918387a175a184a140a1a3819381a081) = box17503_15_gram744_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941215053a871a851a850a8938491849084918387a175a184a140a1a3819381a081 box17503_15_gram744_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941215053a871a851a850a8938491849084 box17503_15_gram744_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941 box17503_15_gram744_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183 box17503_15_gram744_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a285918395439052 box17503_15_gram744_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a941 box17503_15_gram744_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x943242a1a251a2909380a940324021404310421021a94098 box17503_15_gram744_run48_eq (box17503_15_gram744_run56_eq)))))))

def box17503_15_gram744 : Tree 11 := .close 60 0x943242a1a251a2909380a940324021404310421021a940989276a2857285905297a192a14251a94182a021a0a9809276a28591839543905297a192a17251a94182a0927693849183954397a175a154a14381a2517251a941215053a871a851a850a8938491849084918387a175a184a140a1a3819381a081
private theorem box17503_15_gram744_checked : box17503_15_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram743_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram744_run (by decide +kernel)

private def box17503_15_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram743_right.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a09384918375a154a14381a251215053a851a850a89384918484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram745_run0 : Option (Grid 11) := box17503_15_gram745_run0Rows.map Grid.ofRows
private theorem box17503_15_gram745_run0_eq : (box17503_15_gram743_right.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a09384918375a154a14381a251215053a851a850a89384918484a140a1a381a081)) = box17503_15_gram745_run0 := by decide +kernel

private def box17503_15_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram745_run0.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a09384918375a154a14381a251215053a8))).map Grid.toRows)
private def box17503_15_gram745_run8 : Option (Grid 11) := box17503_15_gram745_run8Rows.map Grid.ofRows
private theorem box17503_15_gram745_run8_eq : (box17503_15_gram745_run0.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a09384918375a154a14381a251215053a8)) = box17503_15_gram745_run8 := by decide +kernel

private def box17503_15_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram745_run8.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a0))).map Grid.toRows)
private def box17503_15_gram745_run16 : Option (Grid 11) := box17503_15_gram745_run16Rows.map Grid.ofRows
private theorem box17503_15_gram745_run16_eq : (box17503_15_gram745_run8.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a0)) = box17503_15_gram745_run16 := by decide +kernel

private def box17503_15_gram745_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram745_run16.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a0))).map Grid.toRows)
private def box17503_15_gram745_run24 : Option (Grid 11) := box17503_15_gram745_run24Rows.map Grid.ofRows
private theorem box17503_15_gram745_run24_eq : (box17503_15_gram745_run16.bind (run row17503Orientation.signs 8 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a0)) = box17503_15_gram745_run24 := by decide +kernel

private def box17503_15_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram745_run24.bind (run row17503Orientation.signs 7 0x9084905292a150a140a1a0418490))).map Grid.toRows)
private def box17503_15_gram745_run32 : Option (Grid 11) := box17503_15_gram745_run32Rows.map Grid.ofRows
private theorem box17503_15_gram745_run32_eq : (box17503_15_gram745_run24.bind (run row17503Orientation.signs 7 0x9084905292a150a140a1a0418490)) = box17503_15_gram745_run32 := by decide +kernel

private theorem box17503_15_gram745_run : box17503_15_gram743_right.bind (run row17503Orientation.signs 39 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a09384918375a154a14381a251215053a851a850a89384918484a140a1a381a081) = box17503_15_gram745_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a09384918375a154a14381a251215053a851a850a89384918484a140a1a381a081 box17503_15_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a09384918375a154a14381a251215053a8 box17503_15_gram745_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a0 box17503_15_gram745_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a0 box17503_15_gram745_run24_eq (box17503_15_gram745_run32_eq))))

def box17503_15_gram745 : Tree 11 := .close 39 0x9084905292a150a140a1a0418490a94040989276905292a1a251725121a09276a285954397a17251a94182a021a09384918375a154a14381a251215053a851a850a89384918484a140a1a381a081
private theorem box17503_15_gram745_checked : box17503_15_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram743_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram745_run (by decide +kernel)

def box17503_15_gram743 : Tree 11 := .split 15 0x9183938191839381918393814381903191a851a89384918484a143818031 1 10 (84448490776068) box17503_15_gram744 box17503_15_gram745
private theorem box17503_15_gram743_checked : box17503_15_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram741_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram743_run box17503_15_gram743_left_eq box17503_15_gram743_right_eq box17503_15_gram744_checked box17503_15_gram745_checked

def box17503_15_gram741 : Tree 11 := .split 3 0x87a575a151a8 1 8 (189161105121101) box17503_15_gram742 box17503_15_gram743
private theorem box17503_15_gram741_checked : box17503_15_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram735_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram741_run box17503_15_gram741_left_eq box17503_15_gram741_right_eq box17503_15_gram742_checked box17503_15_gram743_checked

def box17503_15_gram735 : Tree 11 := .split 2 0xa083a381 8 10 (-66030530111298) box17503_15_gram736 box17503_15_gram741
private theorem box17503_15_gram735_checked : box17503_15_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram734_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram735_run box17503_15_gram735_left_eq box17503_15_gram735_right_eq box17503_15_gram736_checked box17503_15_gram741_checked

private def box17503_15_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram734_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_15_gram746_run0 : Option (Grid 11) := box17503_15_gram746_run0Rows.map Grid.ofRows
private theorem box17503_15_gram746_run0_eq : (box17503_15_gram734_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram746_run0 := by decide +kernel

private theorem box17503_15_gram746_run : box17503_15_gram734_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_15_gram746_run0 :=
  box17503_15_gram746_run0_eq

private def box17503_15_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram746_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram746_left : Option (Grid 11) := box17503_15_gram746_leftRows.map Grid.ofRows
private theorem box17503_15_gram746_left_eq : splitChild? row17503Orientation.signs box17503_15_gram746_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram746_left := by decide +kernel

private def box17503_15_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram746_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram746_right : Option (Grid 11) := box17503_15_gram746_rightRows.map Grid.ofRows
private theorem box17503_15_gram746_right_eq : splitChild? row17503Orientation.signs box17503_15_gram746_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram746_right := by decide +kernel

private def box17503_15_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram746_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_15_gram747_run0 : Option (Grid 11) := box17503_15_gram747_run0Rows.map Grid.ofRows
private theorem box17503_15_gram747_run0_eq : (box17503_15_gram746_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_15_gram747_run0 := by decide +kernel

private theorem box17503_15_gram747_run : box17503_15_gram746_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_15_gram747_run0 :=
  box17503_15_gram747_run0_eq

private def box17503_15_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram747_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram747_left : Option (Grid 11) := box17503_15_gram747_leftRows.map Grid.ofRows
private theorem box17503_15_gram747_left_eq : splitChild? row17503Orientation.signs box17503_15_gram747_run0 0 0 1 8 (189161105121101) false = box17503_15_gram747_left := by decide +kernel

private def box17503_15_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram747_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram747_right : Option (Grid 11) := box17503_15_gram747_rightRows.map Grid.ofRows
private theorem box17503_15_gram747_right_eq : splitChild? row17503Orientation.signs box17503_15_gram747_run0 0 0 1 8 (189161105121101) true = box17503_15_gram747_right := by decide +kernel

private def box17503_15_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram747_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8a0818031))).map Grid.toRows)
private def box17503_15_gram748_run0 : Option (Grid 11) := box17503_15_gram748_run0Rows.map Grid.ofRows
private theorem box17503_15_gram748_run0_eq : (box17503_15_gram747_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8a0818031)) = box17503_15_gram748_run0 := by decide +kernel

private def box17503_15_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram748_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram748_run8 : Option (Grid 11) := box17503_15_gram748_run8Rows.map Grid.ofRows
private theorem box17503_15_gram748_run8_eq : (box17503_15_gram748_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram748_run8 := by decide +kernel

private theorem box17503_15_gram748_run : box17503_15_gram747_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a0a28582a0a25151a8a0818031) = box17503_15_gram748_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a25151a8a0818031 box17503_15_gram748_run0_eq (box17503_15_gram748_run8_eq)

private def box17503_15_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram748_run8 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram748_left : Option (Grid 11) := box17503_15_gram748_leftRows.map Grid.ofRows
private theorem box17503_15_gram748_left_eq : splitChild? row17503Orientation.signs box17503_15_gram748_run8 0 0 1 10 (96727131219248) false = box17503_15_gram748_left := by decide +kernel

private def box17503_15_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram748_run8 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram748_right : Option (Grid 11) := box17503_15_gram748_rightRows.map Grid.ofRows
private theorem box17503_15_gram748_right_eq : splitChild? row17503Orientation.signs box17503_15_gram748_run8 0 0 1 10 (96727131219248) true = box17503_15_gram748_right := by decide +kernel

private def box17503_15_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram748_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a051a8918475a184a1a081))).map Grid.toRows)
private def box17503_15_gram749_run0 : Option (Grid 11) := box17503_15_gram749_run0Rows.map Grid.ofRows
private theorem box17503_15_gram749_run0_eq : (box17503_15_gram748_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a051a8918475a184a1a081)) = box17503_15_gram749_run0 := by decide +kernel

private def box17503_15_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram749_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_15_gram749_run8 : Option (Grid 11) := box17503_15_gram749_run8Rows.map Grid.ofRows
private theorem box17503_15_gram749_run8_eq : (box17503_15_gram749_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_15_gram749_run8 := by decide +kernel

private theorem box17503_15_gram749_run : box17503_15_gram748_left.bind (run row17503Orientation.signs 11 0x927697a192a1a981725121a051a8918475a184a1a081) = box17503_15_gram749_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1a981725121a051a8918475a184a1a081 box17503_15_gram749_run0_eq (box17503_15_gram749_run8_eq)

def box17503_15_gram749 : Tree 11 := .close 11 0x927697a192a1a981725121a051a8918475a184a1a081
private theorem box17503_15_gram749_checked : box17503_15_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram748_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram749_run (by decide +kernel)

private def box17503_15_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram748_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981725182a021a091a851a8a285918475a184a1a08182a0))).map Grid.toRows)
private def box17503_15_gram750_run0 : Option (Grid 11) := box17503_15_gram750_run0Rows.map Grid.ofRows
private theorem box17503_15_gram750_run0_eq : (box17503_15_gram748_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981725182a021a091a851a8a285918475a184a1a08182a0)) = box17503_15_gram750_run0 := by decide +kernel

private def box17503_15_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram750_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981725182a021a0))).map Grid.toRows)
private def box17503_15_gram750_run8 : Option (Grid 11) := box17503_15_gram750_run8Rows.map Grid.ofRows
private theorem box17503_15_gram750_run8_eq : (box17503_15_gram750_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a981725182a021a0)) = box17503_15_gram750_run8 := by decide +kernel

private def box17503_15_gram750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram750_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_15_gram750_run16 : Option (Grid 11) := box17503_15_gram750_run16Rows.map Grid.ofRows
private theorem box17503_15_gram750_run16_eq : (box17503_15_gram750_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_15_gram750_run16 := by decide +kernel

private theorem box17503_15_gram750_run : box17503_15_gram748_right.bind (run row17503Orientation.signs 20 0x21a7219772969276a285976297a192a1a981725182a021a091a851a8a285918475a184a1a08182a0) = box17503_15_gram750_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a285976297a192a1a981725182a021a091a851a8a285918475a184a1a08182a0 box17503_15_gram750_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a285976297a192a1a981725182a021a0 box17503_15_gram750_run8_eq (box17503_15_gram750_run16_eq))

def box17503_15_gram750 : Tree 11 := .close 20 0x21a7219772969276a285976297a192a1a981725182a021a091a851a8a285918475a184a1a08182a0
private theorem box17503_15_gram750_checked : box17503_15_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram748_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram750_run (by decide +kernel)

def box17503_15_gram748 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a0a28582a0a25151a8a0818031 1 10 (96727131219248) box17503_15_gram749 box17503_15_gram750
private theorem box17503_15_gram748_checked : box17503_15_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram747_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram748_run box17503_15_gram748_left_eq box17503_15_gram748_right_eq box17503_15_gram749_checked box17503_15_gram750_checked

private def box17503_15_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram747_right.bind (run row17503Orientation.signs 8 0xa2519031215091a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_15_gram751_run0 : Option (Grid 11) := box17503_15_gram751_run0Rows.map Grid.ofRows
private theorem box17503_15_gram751_run0_eq : (box17503_15_gram747_right.bind (run row17503Orientation.signs 8 0xa2519031215091a851a850a89384918484a14381a0818031)) = box17503_15_gram751_run0 := by decide +kernel

private def box17503_15_gram751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram751_run0.bind (run row17503Orientation.signs 4 0xa2519031215091a8))).map Grid.toRows)
private def box17503_15_gram751_run8 : Option (Grid 11) := box17503_15_gram751_run8Rows.map Grid.ofRows
private theorem box17503_15_gram751_run8_eq : (box17503_15_gram751_run0.bind (run row17503Orientation.signs 4 0xa2519031215091a8)) = box17503_15_gram751_run8 := by decide +kernel

private theorem box17503_15_gram751_run : box17503_15_gram747_right.bind (run row17503Orientation.signs 12 0xa2519031215091a851a850a89384918484a14381a0818031) = box17503_15_gram751_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa2519031215091a851a850a89384918484a14381a0818031 box17503_15_gram751_run0_eq (box17503_15_gram751_run8_eq)

private def box17503_15_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram751_run8 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram751_left : Option (Grid 11) := box17503_15_gram751_leftRows.map Grid.ofRows
private theorem box17503_15_gram751_left_eq : splitChild? row17503Orientation.signs box17503_15_gram751_run8 0 0 1 10 (96727131219248) false = box17503_15_gram751_left := by decide +kernel

private def box17503_15_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram751_run8 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram751_right : Option (Grid 11) := box17503_15_gram751_rightRows.map Grid.ofRows
private theorem box17503_15_gram751_right_eq : splitChild? row17503Orientation.signs box17503_15_gram751_run8 0 0 1 10 (96727131219248) true = box17503_15_gram751_right := by decide +kernel

private def box17503_15_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram751_left.bind (run row17503Orientation.signs 8 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a175a154a14381a251a94121a053a851a850a89184908484a140a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram752_run0 : Option (Grid 11) := box17503_15_gram752_run0Rows.map Grid.ofRows
private theorem box17503_15_gram752_run0_eq : (box17503_15_gram751_left.bind (run row17503Orientation.signs 8 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a175a154a14381a251a94121a053a851a850a89184908484a140a1a381a081a251)) = box17503_15_gram752_run0 := by decide +kernel

private def box17503_15_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram752_run0.bind (run row17503Orientation.signs 8 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a175a154a14381a251a94121a053a851a8))).map Grid.toRows)
private def box17503_15_gram752_run8 : Option (Grid 11) := box17503_15_gram752_run8Rows.map Grid.ofRows
private theorem box17503_15_gram752_run8_eq : (box17503_15_gram752_run0.bind (run row17503Orientation.signs 8 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a175a154a14381a251a94121a053a851a8)) = box17503_15_gram752_run8 := by decide +kernel

private def box17503_15_gram752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram752_run8.bind (run row17503Orientation.signs 8 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a1))).map Grid.toRows)
private def box17503_15_gram752_run16 : Option (Grid 11) := box17503_15_gram752_run16Rows.map Grid.ofRows
private theorem box17503_15_gram752_run16_eq : (box17503_15_gram752_run8.bind (run row17503Orientation.signs 8 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a1)) = box17503_15_gram752_run16 := by decide +kernel

private def box17503_15_gram752_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram752_run16.bind (run row17503Orientation.signs 8 0xa941a921914021409130421021a940989276905292a1a25172514251))).map Grid.toRows)
private def box17503_15_gram752_run24 : Option (Grid 11) := box17503_15_gram752_run24Rows.map Grid.ofRows
private theorem box17503_15_gram752_run24_eq : (box17503_15_gram752_run16.bind (run row17503Orientation.signs 8 0xa941a921914021409130421021a940989276905292a1a25172514251)) = box17503_15_gram752_run24 := by decide +kernel

private def box17503_15_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram752_run24.bind (run row17503Orientation.signs 6 0xa941a9219140214091304210))).map Grid.toRows)
private def box17503_15_gram752_run32 : Option (Grid 11) := box17503_15_gram752_run32Rows.map Grid.ofRows
private theorem box17503_15_gram752_run32_eq : (box17503_15_gram752_run24.bind (run row17503Orientation.signs 6 0xa941a9219140214091304210)) = box17503_15_gram752_run32 := by decide +kernel

private theorem box17503_15_gram752_run : box17503_15_gram751_left.bind (run row17503Orientation.signs 38 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a175a154a14381a251a94121a053a851a850a89184908484a140a1a381a081a251) = box17503_15_gram752_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a175a154a14381a251a94121a053a851a850a89184908484a140a1a381a081a251 box17503_15_gram752_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a175a154a14381a251a94121a053a851a8 box17503_15_gram752_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a1 box17503_15_gram752_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a921914021409130421021a940989276905292a1a25172514251 box17503_15_gram752_run24_eq (box17503_15_gram752_run32_eq))))

def box17503_15_gram752 : Tree 11 := .close 38 0xa941a921914021409130421021a940989276905292a1a2517251425121a092769543a251725121a0938497a175a154a14381a251a94121a053a851a850a89184908484a140a1a381a081a251
private theorem box17503_15_gram752_checked : box17503_15_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram751_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram752_run (by decide +kernel)

private def box17503_15_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram751_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a897a175a154a14381a251a94121a053a891a851a850a89384918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram753_run0 : Option (Grid 11) := box17503_15_gram753_run0Rows.map Grid.ofRows
private theorem box17503_15_gram753_run0_eq : (box17503_15_gram751_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a897a175a154a14381a251a94121a053a891a851a850a89384918484a1a381a081)) = box17503_15_gram753_run0 := by decide +kernel

private def box17503_15_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram753_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a897a175a154a14381a251a94121a053a8))).map Grid.toRows)
private def box17503_15_gram753_run8 : Option (Grid 11) := box17503_15_gram753_run8Rows.map Grid.ofRows
private theorem box17503_15_gram753_run8_eq : (box17503_15_gram753_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a897a175a154a14381a251a94121a053a8)) = box17503_15_gram753_run8 := by decide +kernel

private def box17503_15_gram753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram753_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a8))).map Grid.toRows)
private def box17503_15_gram753_run16 : Option (Grid 11) := box17503_15_gram753_run16Rows.map Grid.ofRows
private theorem box17503_15_gram753_run16_eq : (box17503_15_gram753_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a8)) = box17503_15_gram753_run16 := by decide +kernel

private def box17503_15_gram753_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram753_run16.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0))).map Grid.toRows)
private def box17503_15_gram753_run24 : Option (Grid 11) := box17503_15_gram753_run24Rows.map Grid.ofRows
private theorem box17503_15_gram753_run24_eq : (box17503_15_gram753_run16.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0)) = box17503_15_gram753_run24 := by decide +kernel

private def box17503_15_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram753_run24.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1))).map Grid.toRows)
private def box17503_15_gram753_run32 : Option (Grid 11) := box17503_15_gram753_run32Rows.map Grid.ofRows
private theorem box17503_15_gram753_run32_eq : (box17503_15_gram753_run24.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1)) = box17503_15_gram753_run32 := by decide +kernel

private def box17503_15_gram753_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram753_run32.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1))).map Grid.toRows)
private def box17503_15_gram753_run40 : Option (Grid 11) := box17503_15_gram753_run40Rows.map Grid.ofRows
private theorem box17503_15_gram753_run40_eq : (box17503_15_gram753_run32.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1)) = box17503_15_gram753_run40 := by decide +kernel

private def box17503_15_gram753_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram753_run40.bind (run row17503Orientation.signs 6 0x4098809490a2905292a1a251))).map Grid.toRows)
private def box17503_15_gram753_run48 : Option (Grid 11) := box17503_15_gram753_run48Rows.map Grid.ofRows
private theorem box17503_15_gram753_run48_eq : (box17503_15_gram753_run40.bind (run row17503Orientation.signs 6 0x4098809490a2905292a1a251)) = box17503_15_gram753_run48 := by decide +kernel

private theorem box17503_15_gram753_run : box17503_15_gram751_right.bind (run row17503Orientation.signs 54 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a897a175a154a14381a251a94121a053a891a851a850a89384918484a1a381a081) = box17503_15_gram753_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a897a175a154a14381a251a94121a053a891a851a850a89384918484a1a381a081 box17503_15_gram753_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a897a175a154a14381a251a94121a053a8 box17503_15_gram753_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a8 box17503_15_gram753_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0 box17503_15_gram753_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1 box17503_15_gram753_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1 box17503_15_gram753_run40_eq (box17503_15_gram753_run48_eq))))))

def box17503_15_gram753 : Tree 11 := .close 54 0x4098809490a2905292a1a251a04121a0a94040989084905292a140a1a251a041502121a040989276905292a1a2517251502121a09276a251725121a0a25121a0a25121a09543a25121a093a897a175a154a14381a251a94121a053a891a851a850a89384918484a1a381a081
private theorem box17503_15_gram753_checked : box17503_15_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram751_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram753_run (by decide +kernel)

def box17503_15_gram751 : Tree 11 := .split 12 0xa2519031215091a851a850a89384918484a14381a0818031 1 10 (96727131219248) box17503_15_gram752 box17503_15_gram753
private theorem box17503_15_gram751_checked : box17503_15_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram747_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram751_run box17503_15_gram751_left_eq box17503_15_gram751_right_eq box17503_15_gram752_checked box17503_15_gram753_checked

def box17503_15_gram747 : Tree 11 := .split 2 0xa083a381 1 8 (189161105121101) box17503_15_gram748 box17503_15_gram751
private theorem box17503_15_gram747_checked : box17503_15_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram746_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram747_run box17503_15_gram747_left_eq box17503_15_gram747_right_eq box17503_15_gram748_checked box17503_15_gram751_checked

private def box17503_15_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram746_right.bind (run row17503Orientation.signs 8 0xa087708387a1745187a575a154a151a8))).map Grid.toRows)
private def box17503_15_gram754_run0 : Option (Grid 11) := box17503_15_gram754_run0Rows.map Grid.ofRows
private theorem box17503_15_gram754_run0_eq : (box17503_15_gram746_right.bind (run row17503Orientation.signs 8 0xa087708387a1745187a575a154a151a8)) = box17503_15_gram754_run0 := by decide +kernel

private theorem box17503_15_gram754_run : box17503_15_gram746_right.bind (run row17503Orientation.signs 8 0xa087708387a1745187a575a154a151a8) = box17503_15_gram754_run0 :=
  box17503_15_gram754_run0_eq

private def box17503_15_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram754_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram754_left : Option (Grid 11) := box17503_15_gram754_leftRows.map Grid.ofRows
private theorem box17503_15_gram754_left_eq : splitChild? row17503Orientation.signs box17503_15_gram754_run0 0 0 1 8 (189161105121101) false = box17503_15_gram754_left := by decide +kernel

private def box17503_15_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram754_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram754_right : Option (Grid 11) := box17503_15_gram754_rightRows.map Grid.ofRows
private theorem box17503_15_gram754_right_eq : splitChild? row17503Orientation.signs box17503_15_gram754_run0 0 0 1 8 (189161105121101) true = box17503_15_gram754_right := by decide +kernel

private def box17503_15_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram754_left.bind (run row17503Orientation.signs 8 0xa28582a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0918375a1a25151a89384918487a184a14381a0818031))).map Grid.toRows)
private def box17503_15_gram755_run0 : Option (Grid 11) := box17503_15_gram755_run0Rows.map Grid.ofRows
private theorem box17503_15_gram755_run0_eq : (box17503_15_gram754_left.bind (run row17503Orientation.signs 8 0xa28582a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0918375a1a25151a89384918487a184a14381a0818031)) = box17503_15_gram755_run0 := by decide +kernel

private def box17503_15_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram755_run0.bind (run row17503Orientation.signs 8 0xa28582a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0918375a1a251))).map Grid.toRows)
private def box17503_15_gram755_run8 : Option (Grid 11) := box17503_15_gram755_run8Rows.map Grid.ofRows
private theorem box17503_15_gram755_run8_eq : (box17503_15_gram755_run0.bind (run row17503Orientation.signs 8 0xa28582a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0918375a1a251)) = box17503_15_gram755_run8 := by decide +kernel

private def box17503_15_gram755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram755_run8.bind (run row17503Orientation.signs 8 0xa28582a0a2859183938182a0a28582a0a28591839381))).map Grid.toRows)
private def box17503_15_gram755_run16 : Option (Grid 11) := box17503_15_gram755_run16Rows.map Grid.ofRows
private theorem box17503_15_gram755_run16_eq : (box17503_15_gram755_run8.bind (run row17503Orientation.signs 8 0xa28582a0a2859183938182a0a28582a0a28591839381)) = box17503_15_gram755_run16 := by decide +kernel

private def box17503_15_gram755_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram755_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_15_gram755_run24 : Option (Grid 11) := box17503_15_gram755_run24Rows.map Grid.ofRows
private theorem box17503_15_gram755_run24_eq : (box17503_15_gram755_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_15_gram755_run24 := by decide +kernel

private theorem box17503_15_gram755_run : box17503_15_gram754_left.bind (run row17503Orientation.signs 27 0xa28582a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0918375a1a25151a89384918487a184a14381a0818031) = box17503_15_gram755_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa28582a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0918375a1a25151a89384918487a184a14381a0818031 box17503_15_gram755_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0918375a1a251 box17503_15_gram755_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a2859183938182a0a28582a0a28591839381 box17503_15_gram755_run16_eq (box17503_15_gram755_run24_eq)))

private def box17503_15_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram755_run24 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram755_left : Option (Grid 11) := box17503_15_gram755_leftRows.map Grid.ofRows
private theorem box17503_15_gram755_left_eq : splitChild? row17503Orientation.signs box17503_15_gram755_run24 0 0 1 10 (96727131219248) false = box17503_15_gram755_left := by decide +kernel

private def box17503_15_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram755_run24 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram755_right : Option (Grid 11) := box17503_15_gram755_rightRows.map Grid.ofRows
private theorem box17503_15_gram755_right_eq : splitChild? row17503Orientation.signs box17503_15_gram755_run24 0 0 1 10 (96727131219248) true = box17503_15_gram755_right := by decide +kernel

private def box17503_15_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram755_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859543976297a175a154a192a1a98193814381725182a021a075a853a851a8a285918487a175a184a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram756_run0 : Option (Grid 11) := box17503_15_gram756_run0Rows.map Grid.ofRows
private theorem box17503_15_gram756_run0_eq : (box17503_15_gram755_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859543976297a175a154a192a1a98193814381725182a021a075a853a851a8a285918487a175a184a1a381a08182a0)) = box17503_15_gram756_run0 := by decide +kernel

private def box17503_15_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram756_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859543976297a175a154a192a1a98193814381725182a021a075a853a851a8))).map Grid.toRows)
private def box17503_15_gram756_run8 : Option (Grid 11) := box17503_15_gram756_run8Rows.map Grid.ofRows
private theorem box17503_15_gram756_run8_eq : (box17503_15_gram756_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859543976297a175a154a192a1a98193814381725182a021a075a853a851a8)) = box17503_15_gram756_run8 := by decide +kernel

private def box17503_15_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram756_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859543976297a175a154a192a1a981))).map Grid.toRows)
private def box17503_15_gram756_run16 : Option (Grid 11) := box17503_15_gram756_run16Rows.map Grid.ofRows
private theorem box17503_15_gram756_run16_eq : (box17503_15_gram756_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928572859543976297a175a154a192a1a981)) = box17503_15_gram756_run16 := by decide +kernel

private def box17503_15_gram756_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram756_run16.bind (run row17503Orientation.signs 6 0x21a7219772969276a2859285))).map Grid.toRows)
private def box17503_15_gram756_run24 : Option (Grid 11) := box17503_15_gram756_run24Rows.map Grid.ofRows
private theorem box17503_15_gram756_run24_eq : (box17503_15_gram756_run16.bind (run row17503Orientation.signs 6 0x21a7219772969276a2859285)) = box17503_15_gram756_run24 := by decide +kernel

private theorem box17503_15_gram756_run : box17503_15_gram755_left.bind (run row17503Orientation.signs 30 0x21a7219772969276a285928572859543976297a175a154a192a1a98193814381725182a021a075a853a851a8a285918487a175a184a1a381a08182a0) = box17503_15_gram756_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a7219772969276a285928572859543976297a175a154a192a1a98193814381725182a021a075a853a851a8a285918487a175a184a1a381a08182a0 box17503_15_gram756_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7219772969276a285928572859543976297a175a154a192a1a98193814381725182a021a075a853a851a8 box17503_15_gram756_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276a285928572859543976297a175a154a192a1a981 box17503_15_gram756_run16_eq (box17503_15_gram756_run24_eq)))

def box17503_15_gram756 : Tree 11 := .close 30 0x21a7219772969276a285928572859543976297a175a154a192a1a98193814381725182a021a075a853a851a8a285918487a175a184a1a381a08182a0
private theorem box17503_15_gram756_checked : box17503_15_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram755_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram756_run (by decide +kernel)

private def box17503_15_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram755_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a021a053a851a8a285918484a174a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram757_run0 : Option (Grid 11) := box17503_15_gram757_run0Rows.map Grid.ofRows
private theorem box17503_15_gram757_run0_eq : (box17503_15_gram755_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a021a053a851a8a285918484a174a1a381a08182a0)) = box17503_15_gram757_run0 := by decide +kernel

private def box17503_15_gram757_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram757_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a021a053a8))).map Grid.toRows)
private def box17503_15_gram757_run8 : Option (Grid 11) := box17503_15_gram757_run8Rows.map Grid.ofRows
private theorem box17503_15_gram757_run8_eq : (box17503_15_gram757_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a021a053a8)) = box17503_15_gram757_run8 := by decide +kernel

private def box17503_15_gram757_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram757_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a981))).map Grid.toRows)
private def box17503_15_gram757_run16 : Option (Grid 11) := box17503_15_gram757_run16Rows.map Grid.ofRows
private theorem box17503_15_gram757_run16_eq : (box17503_15_gram757_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a154a1a981)) = box17503_15_gram757_run16 := by decide +kernel

private def box17503_15_gram757_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram757_run16.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_15_gram757_run24 : Option (Grid 11) := box17503_15_gram757_run24Rows.map Grid.ofRows
private theorem box17503_15_gram757_run24_eq : (box17503_15_gram757_run16.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_15_gram757_run24 := by decide +kernel

private theorem box17503_15_gram757_run : box17503_15_gram755_right.bind (run row17503Orientation.signs 27 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a021a053a851a8a285918484a174a1a381a08182a0) = box17503_15_gram757_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a021a053a851a8a285918484a174a1a381a08182a0 box17503_15_gram757_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a021a053a8 box17503_15_gram757_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a772969276a2859285954397a154a1a981 box17503_15_gram757_run16_eq (box17503_15_gram757_run24_eq)))

def box17503_15_gram757 : Tree 11 := .close 27 0x429882a742a772969276a2859285954397a154a1a9819781938143817251425182a021a053a851a8a285918484a174a1a381a08182a0
private theorem box17503_15_gram757_checked : box17503_15_gram757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram755_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram757_run (by decide +kernel)

def box17503_15_gram755 : Tree 11 := .split 27 0xa28582a0a2859183938182a0a28582a0a2859183938182a0a2859183938182a0918375a1a25151a89384918487a184a14381a0818031 1 10 (96727131219248) box17503_15_gram756 box17503_15_gram757
private theorem box17503_15_gram755_checked : box17503_15_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram754_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram755_run box17503_15_gram755_left_eq box17503_15_gram755_right_eq box17503_15_gram756_checked box17503_15_gram757_checked

private def box17503_15_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram754_right.bind (run row17503Orientation.signs 6 0x90319384918484a143818031))).map Grid.toRows)
private def box17503_15_gram758_run0 : Option (Grid 11) := box17503_15_gram758_run0Rows.map Grid.ofRows
private theorem box17503_15_gram758_run0_eq : (box17503_15_gram754_right.bind (run row17503Orientation.signs 6 0x90319384918484a143818031)) = box17503_15_gram758_run0 := by decide +kernel

private theorem box17503_15_gram758_run : box17503_15_gram754_right.bind (run row17503Orientation.signs 6 0x90319384918484a143818031) = box17503_15_gram758_run0 :=
  box17503_15_gram758_run0_eq

private def box17503_15_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram758_run0 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram758_left : Option (Grid 11) := box17503_15_gram758_leftRows.map Grid.ofRows
private theorem box17503_15_gram758_left_eq : splitChild? row17503Orientation.signs box17503_15_gram758_run0 0 0 1 10 (96727131219248) false = box17503_15_gram758_left := by decide +kernel

private def box17503_15_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram758_run0 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram758_right : Option (Grid 11) := box17503_15_gram758_rightRows.map Grid.ofRows
private theorem box17503_15_gram758_right_eq : splitChild? row17503Orientation.signs box17503_15_gram758_run0 0 0 1 10 (96727131219248) true = box17503_15_gram758_right := by decide +kernel

private def box17503_15_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram758_left.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a285918382a0938475a154a14381a251215053a851a850a89184908484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram759_run0 : Option (Grid 11) := box17503_15_gram759_run0Rows.map Grid.ofRows
private theorem box17503_15_gram759_run0_eq : (box17503_15_gram758_left.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a285918382a0938475a154a14381a251215053a851a850a89184908484a140a1a381a081)) = box17503_15_gram759_run0 := by decide +kernel

private def box17503_15_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram759_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a285918382a0938475a154a14381a251215053a8))).map Grid.toRows)
private def box17503_15_gram759_run8 : Option (Grid 11) := box17503_15_gram759_run8Rows.map Grid.ofRows
private theorem box17503_15_gram759_run8_eq : (box17503_15_gram759_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a285918382a0938475a154a14381a251215053a8)) = box17503_15_gram759_run8 := by decide +kernel

private def box17503_15_gram759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram759_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a2859183))).map Grid.toRows)
private def box17503_15_gram759_run16 : Option (Grid 11) := box17503_15_gram759_run16Rows.map Grid.ofRows
private theorem box17503_15_gram759_run16_eq : (box17503_15_gram759_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a2859183)) = box17503_15_gram759_run16 := by decide +kernel

private def box17503_15_gram759_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram759_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285))).map Grid.toRows)
private def box17503_15_gram759_run24 : Option (Grid 11) := box17503_15_gram759_run24Rows.map Grid.ofRows
private theorem box17503_15_gram759_run24_eq : (box17503_15_gram759_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285)) = box17503_15_gram759_run24 := by decide +kernel

private def box17503_15_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram759_run24.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276))).map Grid.toRows)
private def box17503_15_gram759_run32 : Option (Grid 11) := box17503_15_gram759_run32Rows.map Grid.ofRows
private theorem box17503_15_gram759_run32_eq : (box17503_15_gram759_run24.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276)) = box17503_15_gram759_run32 := by decide +kernel

private def box17503_15_gram759_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram759_run32.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a1))).map Grid.toRows)
private def box17503_15_gram759_run40 : Option (Grid 11) := box17503_15_gram759_run40Rows.map Grid.ofRows
private theorem box17503_15_gram759_run40_eq : (box17503_15_gram759_run32.bind (run row17503Orientation.signs 8 0x5420421021a940989276a285905297a1)) = box17503_15_gram759_run40 := by decide +kernel

private theorem box17503_15_gram759_run : box17503_15_gram758_left.bind (run row17503Orientation.signs 48 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a285918382a0938475a154a14381a251215053a851a850a89184908484a140a1a381a081) = box17503_15_gram759_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a285918382a0938475a154a14381a251215053a851a850a89184908484a140a1a381a081 box17503_15_gram759_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a285918382a0938475a154a14381a251215053a8 box17503_15_gram759_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a2859183 box17503_15_gram759_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285 box17503_15_gram759_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276 box17503_15_gram759_run32_eq (box17503_15_gram759_run40_eq)))))

def box17503_15_gram759 : Tree 11 := .close 48 0x5420421021a940989276a285905297a17251425182a021a0a980a94040989276a285905292a1725182a021a09276a285954397a17251a94182a021a0a285918382a0938475a154a14381a251215053a851a850a89184908484a140a1a381a081
private theorem box17503_15_gram759_checked : box17503_15_gram759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram758_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram759_run (by decide +kernel)

private def box17503_15_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram758_right.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8938475a154a14381a251a941215053a891a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram760_run0 : Option (Grid 11) := box17503_15_gram760_run0Rows.map Grid.ofRows
private theorem box17503_15_gram760_run0_eq : (box17503_15_gram758_right.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8938475a154a14381a251a941215053a891a851a850a8918484a140a1a381a081)) = box17503_15_gram760_run0 := by decide +kernel

private def box17503_15_gram760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram760_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8938475a154a14381a251a941215053a8))).map Grid.toRows)
private def box17503_15_gram760_run8 : Option (Grid 11) := box17503_15_gram760_run8Rows.map Grid.ofRows
private theorem box17503_15_gram760_run8_eq : (box17503_15_gram760_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8938475a154a14381a251a941215053a8)) = box17503_15_gram760_run8 := by decide +kernel

private def box17503_15_gram760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram760_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8))).map Grid.toRows)
private def box17503_15_gram760_run16 : Option (Grid 11) := box17503_15_gram760_run16Rows.map Grid.ofRows
private theorem box17503_15_gram760_run16_eq : (box17503_15_gram760_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8)) = box17503_15_gram760_run16 := by decide +kernel

private def box17503_15_gram760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram760_run16.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a0))).map Grid.toRows)
private def box17503_15_gram760_run24 : Option (Grid 11) := box17503_15_gram760_run24Rows.map Grid.ofRows
private theorem box17503_15_gram760_run24_eq : (box17503_15_gram760_run16.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a0)) = box17503_15_gram760_run24 := by decide +kernel

private def box17503_15_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram760_run24.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8))).map Grid.toRows)
private def box17503_15_gram760_run32 : Option (Grid 11) := box17503_15_gram760_run32Rows.map Grid.ofRows
private theorem box17503_15_gram760_run32_eq : (box17503_15_gram760_run24.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8)) = box17503_15_gram760_run32 := by decide +kernel

private def box17503_15_gram760_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram760_run32.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a941))).map Grid.toRows)
private def box17503_15_gram760_run40 : Option (Grid 11) := box17503_15_gram760_run40Rows.map Grid.ofRows
private theorem box17503_15_gram760_run40_eq : (box17503_15_gram760_run32.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989276905297a192a17251a941)) = box17503_15_gram760_run40 := by decide +kernel

private def box17503_15_gram760_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram760_run40.bind (run row17503Orientation.signs 6 0x40988094905250a140a1a041))).map Grid.toRows)
private def box17503_15_gram760_run48 : Option (Grid 11) := box17503_15_gram760_run48Rows.map Grid.ofRows
private theorem box17503_15_gram760_run48_eq : (box17503_15_gram760_run40.bind (run row17503Orientation.signs 6 0x40988094905250a140a1a041)) = box17503_15_gram760_run48 := by decide +kernel

private theorem box17503_15_gram760_run : box17503_15_gram758_right.bind (run row17503Orientation.signs 54 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8938475a154a14381a251a941215053a891a851a850a8918484a140a1a381a081) = box17503_15_gram760_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8938475a154a14381a251a941215053a891a851a850a8918484a140a1a381a081 box17503_15_gram760_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8938475a154a14381a251a941215053a8 box17503_15_gram760_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8 box17503_15_gram760_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a0 box17503_15_gram760_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8 box17503_15_gram760_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x40988094905250a140a1a041849040989276905297a192a17251a941 box17503_15_gram760_run40_eq (box17503_15_gram760_run48_eq))))))

def box17503_15_gram760 : Tree 11 := .close 54 0x40988094905250a140a1a041849040989276905297a192a17251a94121a09276a2859183725182a021a093a8a28597a1a94182a091839543a25121a093a8a251a94121a09183a25121a093a8938475a154a14381a251a941215053a891a851a850a8918484a140a1a381a081
private theorem box17503_15_gram760_checked : box17503_15_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram758_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram760_run (by decide +kernel)

def box17503_15_gram758 : Tree 11 := .split 6 0x90319384918484a143818031 1 10 (96727131219248) box17503_15_gram759 box17503_15_gram760
private theorem box17503_15_gram758_checked : box17503_15_gram758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram754_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram758_run box17503_15_gram758_left_eq box17503_15_gram758_right_eq box17503_15_gram759_checked box17503_15_gram760_checked

def box17503_15_gram754 : Tree 11 := .split 8 0xa087708387a1745187a575a154a151a8 1 8 (189161105121101) box17503_15_gram755 box17503_15_gram758
private theorem box17503_15_gram754_checked : box17503_15_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram746_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram754_run box17503_15_gram754_left_eq box17503_15_gram754_right_eq box17503_15_gram755_checked box17503_15_gram758_checked

def box17503_15_gram746 : Tree 11 := .split 1 0x51a4 8 10 (-66030530111298) box17503_15_gram747 box17503_15_gram754
private theorem box17503_15_gram746_checked : box17503_15_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram734_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram746_run box17503_15_gram746_left_eq box17503_15_gram746_right_eq box17503_15_gram747_checked box17503_15_gram754_checked

def box17503_15_gram734 : Tree 11 := .split 1 0x8431 1 10 (90587810997658) box17503_15_gram735 box17503_15_gram746
theorem box17503_15_gram734_checked : box17503_15_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram722_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram734_run box17503_15_gram734_left_eq box17503_15_gram734_right_eq box17503_15_gram735_checked box17503_15_gram746_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
