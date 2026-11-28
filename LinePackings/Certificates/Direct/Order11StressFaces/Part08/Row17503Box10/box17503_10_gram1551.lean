module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1533_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_10_gram1551_run0 : Option (Grid 11) := box17503_10_gram1551_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1551_run0_eq : (box17503_10_gram1533_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram1551_run0 := by decide +kernel

private theorem box17503_10_gram1551_run : box17503_10_gram1533_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram1551_run0 :=
  box17503_10_gram1551_run0_eq

private def box17503_10_gram1551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1551_run0 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1551_left : Option (Grid 11) := box17503_10_gram1551_leftRows.map Grid.ofRows
private theorem box17503_10_gram1551_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1551_run0 0 0 8 10 (-11066392646451) false = box17503_10_gram1551_left := by decide +kernel

private def box17503_10_gram1551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1551_run0 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1551_right : Option (Grid 11) := box17503_10_gram1551_rightRows.map Grid.ofRows
private theorem box17503_10_gram1551_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1551_run0 0 0 8 10 (-11066392646451) true = box17503_10_gram1551_right := by decide +kernel

private def box17503_10_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1551_left.bind (run row17503Orientation.signs 4 0x95a851a8a2859183))).map Grid.toRows)
private def box17503_10_gram1552_run0 : Option (Grid 11) := box17503_10_gram1552_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1552_run0_eq : (box17503_10_gram1551_left.bind (run row17503Orientation.signs 4 0x95a851a8a2859183)) = box17503_10_gram1552_run0 := by decide +kernel

private theorem box17503_10_gram1552_run : box17503_10_gram1551_left.bind (run row17503Orientation.signs 4 0x95a851a8a2859183) = box17503_10_gram1552_run0 :=
  box17503_10_gram1552_run0_eq

private def box17503_10_gram1552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1552_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1552_left : Option (Grid 11) := box17503_10_gram1552_leftRows.map Grid.ofRows
private theorem box17503_10_gram1552_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1552_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1552_left := by decide +kernel

private def box17503_10_gram1552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1552_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1552_right : Option (Grid 11) := box17503_10_gram1552_rightRows.map Grid.ofRows
private theorem box17503_10_gram1552_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1552_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1552_right := by decide +kernel

private def box17503_10_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1552_left.bind (run row17503Orientation.signs 4 0x87a5918475a184a1))).map Grid.toRows)
private def box17503_10_gram1553_run0 : Option (Grid 11) := box17503_10_gram1553_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1553_run0_eq : (box17503_10_gram1552_left.bind (run row17503Orientation.signs 4 0x87a5918475a184a1)) = box17503_10_gram1553_run0 := by decide +kernel

private theorem box17503_10_gram1553_run : box17503_10_gram1552_left.bind (run row17503Orientation.signs 4 0x87a5918475a184a1) = box17503_10_gram1553_run0 :=
  box17503_10_gram1553_run0_eq

private def box17503_10_gram1553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1553_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1553_left : Option (Grid 11) := box17503_10_gram1553_leftRows.map Grid.ofRows
private theorem box17503_10_gram1553_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1553_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1553_left := by decide +kernel

private def box17503_10_gram1553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1553_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1553_right : Option (Grid 11) := box17503_10_gram1553_rightRows.map Grid.ofRows
private theorem box17503_10_gram1553_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1553_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1553_right := by decide +kernel

private def box17503_10_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1553_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a94154a151a89184918387a184a1a381938143818031))).map Grid.toRows)
private def box17503_10_gram1554_run0 : Option (Grid 11) := box17503_10_gram1554_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1554_run0_eq : (box17503_10_gram1553_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a94154a151a89184918387a184a1a381938143818031)) = box17503_10_gram1554_run0 := by decide +kernel

private def box17503_10_gram1554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1554_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a94154a151a8))).map Grid.toRows)
private def box17503_10_gram1554_run8 : Option (Grid 11) := box17503_10_gram1554_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1554_run8_eq : (box17503_10_gram1554_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a94154a151a8)) = box17503_10_gram1554_run8 := by decide +kernel

private def box17503_10_gram1554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1554_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8))).map Grid.toRows)
private def box17503_10_gram1554_run16 : Option (Grid 11) := box17503_10_gram1554_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1554_run16_eq : (box17503_10_gram1554_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8)) = box17503_10_gram1554_run16 := by decide +kernel

private def box17503_10_gram1554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1554_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_10_gram1554_run24 : Option (Grid 11) := box17503_10_gram1554_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1554_run24_eq : (box17503_10_gram1554_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a941)) = box17503_10_gram1554_run24 := by decide +kernel

private theorem box17503_10_gram1554_run : box17503_10_gram1553_left.bind (run row17503Orientation.signs 32 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a94154a151a89184918387a184a1a381938143818031) = box17503_10_gram1554_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a94154a151a89184918387a184a1a381938143818031 box17503_10_gram1554_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a94154a151a8 box17503_10_gram1554_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8 box17503_10_gram1554_run16_eq (box17503_10_gram1554_run24_eq)))

private def box17503_10_gram1554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1554_run24 0 0 8 10 (-17329054546780) false).map Grid.toRows)
private def box17503_10_gram1554_left : Option (Grid 11) := box17503_10_gram1554_leftRows.map Grid.ofRows
private theorem box17503_10_gram1554_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1554_run24 0 0 8 10 (-17329054546780) false = box17503_10_gram1554_left := by decide +kernel

private def box17503_10_gram1554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1554_run24 0 0 8 10 (-17329054546780) true).map Grid.toRows)
private def box17503_10_gram1554_right : Option (Grid 11) := box17503_10_gram1554_rightRows.map Grid.ofRows
private theorem box17503_10_gram1554_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1554_run24 0 0 8 10 (-17329054546780) true = box17503_10_gram1554_right := by decide +kernel

private def box17503_10_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1554_left.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a192a1a2514251a941903197a893a853a891a851a870a8a2859183a381a081a941))).map Grid.toRows)
private def box17503_10_gram1555_run0 : Option (Grid 11) := box17503_10_gram1555_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1555_run0_eq : (box17503_10_gram1554_left.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a192a1a2514251a941903197a893a853a891a851a870a8a2859183a381a081a941)) = box17503_10_gram1555_run0 := by decide +kernel

private def box17503_10_gram1555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1555_run0.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a192a1a2514251a941903197a893a853a8))).map Grid.toRows)
private def box17503_10_gram1555_run8 : Option (Grid 11) := box17503_10_gram1555_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1555_run8_eq : (box17503_10_gram1555_run0.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a192a1a2514251a941903197a893a853a8)) = box17503_10_gram1555_run8 := by decide +kernel

private def box17503_10_gram1555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1555_run8.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a1))).map Grid.toRows)
private def box17503_10_gram1555_run16 : Option (Grid 11) := box17503_10_gram1555_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1555_run16_eq : (box17503_10_gram1555_run8.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a1)) = box17503_10_gram1555_run16 := by decide +kernel

private def box17503_10_gram1555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1555_run16.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251))).map Grid.toRows)
private def box17503_10_gram1555_run24 : Option (Grid 11) := box17503_10_gram1555_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1555_run24_eq : (box17503_10_gram1555_run16.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251)) = box17503_10_gram1555_run24 := by decide +kernel

private def box17503_10_gram1555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1555_run24.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941))).map Grid.toRows)
private def box17503_10_gram1555_run32 : Option (Grid 11) := box17503_10_gram1555_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1555_run32_eq : (box17503_10_gram1555_run24.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941)) = box17503_10_gram1555_run32 := by decide +kernel

private def box17503_10_gram1555_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1555_run32.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a8))).map Grid.toRows)
private def box17503_10_gram1555_run40 : Option (Grid 11) := box17503_10_gram1555_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1555_run40_eq : (box17503_10_gram1555_run32.bind (run row17503Orientation.signs 8 0x906292a1a251a941a2909180215091a8)) = box17503_10_gram1555_run40 := by decide +kernel

private theorem box17503_10_gram1555_run : box17503_10_gram1554_left.bind (run row17503Orientation.signs 48 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a192a1a2514251a941903197a893a853a891a851a870a8a2859183a381a081a941) = box17503_10_gram1555_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a192a1a2514251a941903197a893a853a891a851a870a8a2859183a381a081a941 box17503_10_gram1555_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a192a1a2514251a941903197a893a853a8 box17503_10_gram1555_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a1 box17503_10_gram1555_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251 box17503_10_gram1555_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941 box17503_10_gram1555_run32_eq (box17503_10_gram1555_run40_eq)))))

def box17503_10_gram1555 : Tree 11 := .close 48 0x906292a1a251a941a2909180215091a890a850a8a0986072906292a1a251a941213091a872963254607292a1a2514251a941213097a891a872963254918354a192a1a2514251a941903197a893a853a891a851a870a8a2859183a381a081a941
private theorem box17503_10_gram1555_checked : box17503_10_gram1555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1554_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1555_run (by decide +kernel)

private def box17503_10_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1554_right.bind (run row17503Orientation.signs 8 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251a941903197a853a891a851a870a850a8a285918387a184a1a981a381a081a941))).map Grid.toRows)
private def box17503_10_gram1556_run0 : Option (Grid 11) := box17503_10_gram1556_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1556_run0_eq : (box17503_10_gram1554_right.bind (run row17503Orientation.signs 8 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251a941903197a853a891a851a870a850a8a285918387a184a1a981a381a081a941)) = box17503_10_gram1556_run0 := by decide +kernel

private def box17503_10_gram1556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1556_run0.bind (run row17503Orientation.signs 8 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251a941903197a853a891a851a870a850a8))).map Grid.toRows)
private def box17503_10_gram1556_run8 : Option (Grid 11) := box17503_10_gram1556_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1556_run8_eq : (box17503_10_gram1556_run0.bind (run row17503Orientation.signs 8 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251a941903197a853a891a851a870a850a8)) = box17503_10_gram1556_run8 := by decide +kernel

private def box17503_10_gram1556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1556_run8.bind (run row17503Orientation.signs 8 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251))).map Grid.toRows)
private def box17503_10_gram1556_run16 : Option (Grid 11) := box17503_10_gram1556_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1556_run16_eq : (box17503_10_gram1556_run8.bind (run row17503Orientation.signs 8 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251)) = box17503_10_gram1556_run16 := by decide +kernel

private def box17503_10_gram1556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1556_run16.bind (run row17503Orientation.signs 8 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a8))).map Grid.toRows)
private def box17503_10_gram1556_run24 : Option (Grid 11) := box17503_10_gram1556_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1556_run24_eq : (box17503_10_gram1556_run16.bind (run row17503Orientation.signs 8 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a8)) = box17503_10_gram1556_run24 := by decide +kernel

private def box17503_10_gram1556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1556_run24.bind (run row17503Orientation.signs 7 0x905295a150a1a941a04192a0a980))).map Grid.toRows)
private def box17503_10_gram1556_run32 : Option (Grid 11) := box17503_10_gram1556_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1556_run32_eq : (box17503_10_gram1556_run24.bind (run row17503Orientation.signs 7 0x905295a150a1a941a04192a0a980)) = box17503_10_gram1556_run32 := by decide +kernel

private theorem box17503_10_gram1556_run : box17503_10_gram1554_right.bind (run row17503Orientation.signs 39 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251a941903197a853a891a851a870a850a8a285918387a184a1a981a381a081a941) = box17503_10_gram1556_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251a941903197a853a891a851a870a850a8a285918387a184a1a981a381a081a941 box17503_10_gram1556_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251a941903197a853a891a851a870a850a8 box17503_10_gram1556_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251 box17503_10_gram1556_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a8 box17503_10_gram1556_run24_eq (box17503_10_gram1556_run32_eq))))

def box17503_10_gram1556 : Tree 11 := .close 39 0x905295a150a1a941a04192a0a9809580a098409890766072a251213097a891a890a87296325454a192a1a2514251a941903197a853a891a851a870a850a8a285918387a184a1a981a381a081a941
private theorem box17503_10_gram1556_checked : box17503_10_gram1556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1554_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1556_run (by decide +kernel)

def box17503_10_gram1554 : Tree 11 := .split 32 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a8a94191a8918393a8a941918393a8a94154a151a89184918387a184a1a381938143818031 8 10 (-17329054546780) box17503_10_gram1555 box17503_10_gram1556
private theorem box17503_10_gram1554_checked : box17503_10_gram1554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1553_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1554_run box17503_10_gram1554_left_eq box17503_10_gram1554_right_eq box17503_10_gram1555_checked box17503_10_gram1556_checked

private def box17503_10_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1553_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a89184a941918354a184a1a38193818031))).map Grid.toRows)
private def box17503_10_gram1557_run0 : Option (Grid 11) := box17503_10_gram1557_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1557_run0_eq : (box17503_10_gram1553_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a89184a941918354a184a1a38193818031)) = box17503_10_gram1557_run0 := by decide +kernel

private def box17503_10_gram1557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1557_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8))).map Grid.toRows)
private def box17503_10_gram1557_run8 : Option (Grid 11) := box17503_10_gram1557_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1557_run8_eq : (box17503_10_gram1557_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8)) = box17503_10_gram1557_run8 := by decide +kernel

private def box17503_10_gram1557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1557_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a941))).map Grid.toRows)
private def box17503_10_gram1557_run16 : Option (Grid 11) := box17503_10_gram1557_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1557_run16_eq : (box17503_10_gram1557_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a8a941)) = box17503_10_gram1557_run16 := by decide +kernel

private def box17503_10_gram1557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1557_run16.bind (run row17503Orientation.signs 3 0x93a891a89183))).map Grid.toRows)
private def box17503_10_gram1557_run24 : Option (Grid 11) := box17503_10_gram1557_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1557_run24_eq : (box17503_10_gram1557_run16.bind (run row17503Orientation.signs 3 0x93a891a89183)) = box17503_10_gram1557_run24 := by decide +kernel

private theorem box17503_10_gram1557_run : box17503_10_gram1553_right.bind (run row17503Orientation.signs 27 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a89184a941918354a184a1a38193818031) = box17503_10_gram1557_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a89184a941918354a184a1a38193818031 box17503_10_gram1557_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a8 box17503_10_gram1557_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x93a891a89183a94193a891a89183a94193a891a8a941 box17503_10_gram1557_run16_eq (box17503_10_gram1557_run24_eq)))

private def box17503_10_gram1557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1557_run24 0 0 8 10 (-17329054546780) false).map Grid.toRows)
private def box17503_10_gram1557_left : Option (Grid 11) := box17503_10_gram1557_leftRows.map Grid.ofRows
private theorem box17503_10_gram1557_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1557_run24 0 0 8 10 (-17329054546780) false = box17503_10_gram1557_left := by decide +kernel

private def box17503_10_gram1557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1557_run24 0 0 8 10 (-17329054546780) true).map Grid.toRows)
private def box17503_10_gram1557_right : Option (Grid 11) := box17503_10_gram1557_rightRows.map Grid.ofRows
private theorem box17503_10_gram1557_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1557_run24 0 0 8 10 (-17329054546780) true = box17503_10_gram1557_right := by decide +kernel

private def box17503_10_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1557_left.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8a941918393a891a851a8a381a9419031))).map Grid.toRows)
private def box17503_10_gram1558_run0 : Option (Grid 11) := box17503_10_gram1558_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1558_run0_eq : (box17503_10_gram1557_left.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8a941918393a891a851a8a381a9419031)) = box17503_10_gram1558_run0 := by decide +kernel

private def box17503_10_gram1558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1558_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8))).map Grid.toRows)
private def box17503_10_gram1558_run8 : Option (Grid 11) := box17503_10_gram1558_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1558_run8_eq : (box17503_10_gram1558_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8)) = box17503_10_gram1558_run8 := by decide +kernel

private def box17503_10_gram1558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1558_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8))).map Grid.toRows)
private def box17503_10_gram1558_run16 : Option (Grid 11) := box17503_10_gram1558_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1558_run16_eq : (box17503_10_gram1558_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8)) = box17503_10_gram1558_run16 := by decide +kernel

private def box17503_10_gram1558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1558_run16.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a391a94193a891a89183a391))).map Grid.toRows)
private def box17503_10_gram1558_run24 : Option (Grid 11) := box17503_10_gram1558_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1558_run24_eq : (box17503_10_gram1558_run16.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a391a94193a891a89183a391)) = box17503_10_gram1558_run24 := by decide +kernel

private def box17503_10_gram1558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1558_run24.bind (run row17503Orientation.signs 4 0x91a89183a94193a8))).map Grid.toRows)
private def box17503_10_gram1558_run32 : Option (Grid 11) := box17503_10_gram1558_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1558_run32_eq : (box17503_10_gram1558_run24.bind (run row17503Orientation.signs 4 0x91a89183a94193a8)) = box17503_10_gram1558_run32 := by decide +kernel

private theorem box17503_10_gram1558_run : box17503_10_gram1557_left.bind (run row17503Orientation.signs 36 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8a941918393a891a851a8a381a9419031) = box17503_10_gram1558_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8a941918393a891a851a8a381a9419031 box17503_10_gram1558_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8 box17503_10_gram1558_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8 box17503_10_gram1558_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x91a89183a94193a891a89183a391a94193a891a89183a391 box17503_10_gram1558_run24_eq (box17503_10_gram1558_run32_eq))))

private def box17503_10_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1558_run32 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram1558_left : Option (Grid 11) := box17503_10_gram1558_leftRows.map Grid.ofRows
private theorem box17503_10_gram1558_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1558_run32 0 0 1 10 (130056968752688) false = box17503_10_gram1558_left := by decide +kernel

private def box17503_10_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1558_run32 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram1558_right : Option (Grid 11) := box17503_10_gram1558_rightRows.map Grid.ofRows
private theorem box17503_10_gram1558_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1558_run32 0 0 1 10 (130056968752688) true = box17503_10_gram1558_right := by decide +kernel

private def box17503_10_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1558_left.bind (run row17503Orientation.signs 7 0x905292a195a890a850a895a1a081))).map Grid.toRows)
private def box17503_10_gram1559_run0 : Option (Grid 11) := box17503_10_gram1559_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1559_run0_eq : (box17503_10_gram1558_left.bind (run row17503Orientation.signs 7 0x905292a195a890a850a895a1a081)) = box17503_10_gram1559_run0 := by decide +kernel

private theorem box17503_10_gram1559_run : box17503_10_gram1558_left.bind (run row17503Orientation.signs 7 0x905292a195a890a850a895a1a081) = box17503_10_gram1559_run0 :=
  box17503_10_gram1559_run0_eq

def box17503_10_gram1559 : Tree 11 := .close 7 0x905292a195a890a850a895a1a081
private theorem box17503_10_gram1559_checked : box17503_10_gram1559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1558_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1559_run (by decide +kernel)

private def box17503_10_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1558_right.bind (run row17503Orientation.signs 8 0x905295a890a850a895a192a1a081a941))).map Grid.toRows)
private def box17503_10_gram1560_run0 : Option (Grid 11) := box17503_10_gram1560_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1560_run0_eq : (box17503_10_gram1558_right.bind (run row17503Orientation.signs 8 0x905295a890a850a895a192a1a081a941)) = box17503_10_gram1560_run0 := by decide +kernel

private theorem box17503_10_gram1560_run : box17503_10_gram1558_right.bind (run row17503Orientation.signs 8 0x905295a890a850a895a192a1a081a941) = box17503_10_gram1560_run0 :=
  box17503_10_gram1560_run0_eq

def box17503_10_gram1560 : Tree 11 := .close 8 0x905295a890a850a895a192a1a081a941
private theorem box17503_10_gram1560_checked : box17503_10_gram1560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1558_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1560_run (by decide +kernel)

def box17503_10_gram1558 : Tree 11 := .split 36 0x91a89183a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a89183a391a94193a891a8a391a94191a8a941918393a891a851a8a381a9419031 1 10 (130056968752688) box17503_10_gram1559 box17503_10_gram1560
private theorem box17503_10_gram1558_checked : box17503_10_gram1558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1557_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1558_run box17503_10_gram1558_left_eq box17503_10_gram1558_right_eq box17503_10_gram1559_checked box17503_10_gram1560_checked

private def box17503_10_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1557_right.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a891836073a941213063a993a891a8a697325454a1a39143814251a94197a853a891a851a870a8918387a1a381a081a9419031))).map Grid.toRows)
private def box17503_10_gram1561_run0 : Option (Grid 11) := box17503_10_gram1561_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1561_run0_eq : (box17503_10_gram1557_right.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a891836073a941213063a993a891a8a697325454a1a39143814251a94197a853a891a851a870a8918387a1a381a081a9419031)) = box17503_10_gram1561_run0 := by decide +kernel

private def box17503_10_gram1561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1561_run0.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a891836073a941213063a993a891a8a697325454a1a39143814251a94197a853a891a8))).map Grid.toRows)
private def box17503_10_gram1561_run8 : Option (Grid 11) := box17503_10_gram1561_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1561_run8_eq : (box17503_10_gram1561_run0.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a891836073a941213063a993a891a8a697325454a1a39143814251a94197a853a891a8)) = box17503_10_gram1561_run8 := by decide +kernel

private def box17503_10_gram1561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1561_run8.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a891836073a941213063a993a891a8a6973254))).map Grid.toRows)
private def box17503_10_gram1561_run16 : Option (Grid 11) := box17503_10_gram1561_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1561_run16_eq : (box17503_10_gram1561_run8.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a891836073a941213063a993a891a8a6973254)) = box17503_10_gram1561_run16 := by decide +kernel

private def box17503_10_gram1561_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1561_run16.bind (run row17503Orientation.signs 7 0x906292a1a251a94191a890a89183))).map Grid.toRows)
private def box17503_10_gram1561_run24 : Option (Grid 11) := box17503_10_gram1561_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1561_run24_eq : (box17503_10_gram1561_run16.bind (run row17503Orientation.signs 7 0x906292a1a251a94191a890a89183)) = box17503_10_gram1561_run24 := by decide +kernel

private theorem box17503_10_gram1561_run : box17503_10_gram1557_right.bind (run row17503Orientation.signs 31 0x906292a1a251a94191a890a891836073a941213063a993a891a8a697325454a1a39143814251a94197a853a891a851a870a8918387a1a381a081a9419031) = box17503_10_gram1561_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x906292a1a251a94191a890a891836073a941213063a993a891a8a697325454a1a39143814251a94197a853a891a851a870a8918387a1a381a081a9419031 box17503_10_gram1561_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x906292a1a251a94191a890a891836073a941213063a993a891a8a697325454a1a39143814251a94197a853a891a8 box17503_10_gram1561_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x906292a1a251a94191a890a891836073a941213063a993a891a8a6973254 box17503_10_gram1561_run16_eq (box17503_10_gram1561_run24_eq)))

def box17503_10_gram1561 : Tree 11 := .close 31 0x906292a1a251a94191a890a891836073a941213063a993a891a8a697325454a1a39143814251a94197a853a891a851a870a8918387a1a381a081a9419031
private theorem box17503_10_gram1561_checked : box17503_10_gram1561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1557_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1561_run (by decide +kernel)

def box17503_10_gram1557 : Tree 11 := .split 27 0x93a891a89183a94193a891a89183a94193a891a8a94191a89183a94193a891a8a941918393a89184a941918354a184a1a38193818031 8 10 (-17329054546780) box17503_10_gram1558 box17503_10_gram1561
private theorem box17503_10_gram1557_checked : box17503_10_gram1557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1553_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1557_run box17503_10_gram1557_left_eq box17503_10_gram1557_right_eq box17503_10_gram1558_checked box17503_10_gram1561_checked

def box17503_10_gram1553 : Tree 11 := .split 4 0x87a5918475a184a1 1 8 (186794272551659) box17503_10_gram1554 box17503_10_gram1557
private theorem box17503_10_gram1553_checked : box17503_10_gram1553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1552_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1553_run box17503_10_gram1553_left_eq box17503_10_gram1553_right_eq box17503_10_gram1554_checked box17503_10_gram1557_checked

private def box17503_10_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1552_right.bind (run row17503Orientation.signs 4 0x9031938191a451a4))).map Grid.toRows)
private def box17503_10_gram1562_run0 : Option (Grid 11) := box17503_10_gram1562_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1562_run0_eq : (box17503_10_gram1552_right.bind (run row17503Orientation.signs 4 0x9031938191a451a4)) = box17503_10_gram1562_run0 := by decide +kernel

private theorem box17503_10_gram1562_run : box17503_10_gram1552_right.bind (run row17503Orientation.signs 4 0x9031938191a451a4) = box17503_10_gram1562_run0 :=
  box17503_10_gram1562_run0_eq

private def box17503_10_gram1562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1562_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1562_left : Option (Grid 11) := box17503_10_gram1562_leftRows.map Grid.ofRows
private theorem box17503_10_gram1562_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1562_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1562_left := by decide +kernel

private def box17503_10_gram1562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1562_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1562_right : Option (Grid 11) := box17503_10_gram1562_rightRows.map Grid.ofRows
private theorem box17503_10_gram1562_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1562_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1562_right := by decide +kernel

private def box17503_10_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1562_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a891a8a94191a8918393a8a941918393a8a94151a89184918384a1a38143818031))).map Grid.toRows)
private def box17503_10_gram1563_run0 : Option (Grid 11) := box17503_10_gram1563_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1563_run0_eq : (box17503_10_gram1562_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a891a8a94191a8918393a8a941918393a8a94151a89184918384a1a38143818031)) = box17503_10_gram1563_run0 := by decide +kernel

private def box17503_10_gram1563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1563_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a891a8a94191a8918393a8a941918393a8))).map Grid.toRows)
private def box17503_10_gram1563_run8 : Option (Grid 11) := box17503_10_gram1563_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1563_run8_eq : (box17503_10_gram1563_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a891a8a94191a8918393a8a941918393a8)) = box17503_10_gram1563_run8 := by decide +kernel

private def box17503_10_gram1563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1563_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8))).map Grid.toRows)
private def box17503_10_gram1563_run16 : Option (Grid 11) := box17503_10_gram1563_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1563_run16_eq : (box17503_10_gram1563_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8)) = box17503_10_gram1563_run16 := by decide +kernel

private def box17503_10_gram1563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1563_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_10_gram1563_run24 : Option (Grid 11) := box17503_10_gram1563_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1563_run24_eq : (box17503_10_gram1563_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_10_gram1563_run24 := by decide +kernel

private def box17503_10_gram1563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1563_run24.bind (run row17503Orientation.signs 5 0x93a891a89183a94193a8))).map Grid.toRows)
private def box17503_10_gram1563_run32 : Option (Grid 11) := box17503_10_gram1563_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1563_run32_eq : (box17503_10_gram1563_run24.bind (run row17503Orientation.signs 5 0x93a891a89183a94193a8)) = box17503_10_gram1563_run32 := by decide +kernel

private theorem box17503_10_gram1563_run : box17503_10_gram1562_left.bind (run row17503Orientation.signs 37 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a891a8a94191a8918393a8a941918393a8a94151a89184918384a1a38143818031) = box17503_10_gram1563_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a891a8a94191a8918393a8a941918393a8a94151a89184918384a1a38143818031 box17503_10_gram1563_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a891a8a94191a8918393a8a941918393a8 box17503_10_gram1563_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8 box17503_10_gram1563_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_10_gram1563_run24_eq (box17503_10_gram1563_run32_eq))))

private def box17503_10_gram1563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1563_run32 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1563_left : Option (Grid 11) := box17503_10_gram1563_leftRows.map Grid.ofRows
private theorem box17503_10_gram1563_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1563_run32 0 0 1 10 (142582292553344) false = box17503_10_gram1563_left := by decide +kernel

private def box17503_10_gram1563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1563_run32 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1563_right : Option (Grid 11) := box17503_10_gram1563_rightRows.map Grid.ofRows
private theorem box17503_10_gram1563_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1563_run32 0 0 1 10 (142582292553344) true = box17503_10_gram1563_right := by decide +kernel

private def box17503_10_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1563_left.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a83254918354a1a2514251a94193a853a891a851a870a8439887a384a154a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram1564_run0 : Option (Grid 11) := box17503_10_gram1564_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1564_run0_eq : (box17503_10_gram1563_left.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a83254918354a1a2514251a94193a853a891a851a870a8439887a384a154a1a381a081a941)) = box17503_10_gram1564_run0 := by decide +kernel

private def box17503_10_gram1564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1564_run0.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a83254918354a1a2514251a94193a853a891a851a8))).map Grid.toRows)
private def box17503_10_gram1564_run8 : Option (Grid 11) := box17503_10_gram1564_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1564_run8_eq : (box17503_10_gram1564_run0.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a83254918354a1a2514251a94193a853a891a851a8)) = box17503_10_gram1564_run8 := by decide +kernel

private def box17503_10_gram1564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1564_run8.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a832549183))).map Grid.toRows)
private def box17503_10_gram1564_run16 : Option (Grid 11) := box17503_10_gram1564_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1564_run16_eq : (box17503_10_gram1564_run8.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a832549183)) = box17503_10_gram1564_run16 := by decide +kernel

private def box17503_10_gram1564_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1564_run16.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251))).map Grid.toRows)
private def box17503_10_gram1564_run24 : Option (Grid 11) := box17503_10_gram1564_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1564_run24_eq : (box17503_10_gram1564_run16.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251)) = box17503_10_gram1564_run24 := by decide +kernel

private def box17503_10_gram1564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1564_run24.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0))).map Grid.toRows)
private def box17503_10_gram1564_run32 : Option (Grid 11) := box17503_10_gram1564_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1564_run32_eq : (box17503_10_gram1564_run24.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0)) = box17503_10_gram1564_run32 := by decide +kernel

private def box17503_10_gram1564_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1564_run32.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251))).map Grid.toRows)
private def box17503_10_gram1564_run40 : Option (Grid 11) := box17503_10_gram1564_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1564_run40_eq : (box17503_10_gram1564_run32.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251)) = box17503_10_gram1564_run40 := by decide +kernel

private def box17503_10_gram1564_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1564_run40.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a9809580))).map Grid.toRows)
private def box17503_10_gram1564_run48 : Option (Grid 11) := box17503_10_gram1564_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1564_run48_eq : (box17503_10_gram1564_run40.bind (run row17503Orientation.signs 8 0x905295a192a150a1a251a941a041a290a9809580)) = box17503_10_gram1564_run48 := by decide +kernel

private def box17503_10_gram1564_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1564_run48.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_10_gram1564_run56 : Option (Grid 11) := box17503_10_gram1564_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1564_run56_eq : (box17503_10_gram1564_run48.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_10_gram1564_run56 := by decide +kernel

private theorem box17503_10_gram1564_run : box17503_10_gram1563_left.bind (run row17503Orientation.signs 58 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a83254918354a1a2514251a94193a853a891a851a870a8439887a384a154a1a381a081a941) = box17503_10_gram1564_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a83254918354a1a2514251a94193a853a891a851a870a8439887a384a154a1a381a081a941 box17503_10_gram1564_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a83254918354a1a2514251a94193a853a891a851a8 box17503_10_gram1564_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a832549183 box17503_10_gram1564_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251 box17503_10_gram1564_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0 box17503_10_gram1564_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251 box17503_10_gram1564_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a150a1a251a941a041a290a9809580 box17503_10_gram1564_run48_eq (box17503_10_gram1564_run56_eq)))))))

def box17503_10_gram1564 : Tree 11 := .close 58 0x905295a192a150a1a251a941a041a290a98095809180215090a850a8a098409890629251a941954191a8928591836072a94182a0213093a891a8729692853254a2514251a941954182a0213097a891a83254918354a1a2514251a94193a853a891a851a870a8439887a384a154a1a381a081a941
private theorem box17503_10_gram1564_checked : box17503_10_gram1564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1563_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1564_run (by decide +kernel)

private def box17503_10_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1563_right.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251a94193a853a891a851a870a8439851a487a3918384a154a140a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram1565_run0 : Option (Grid 11) := box17503_10_gram1565_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1565_run0_eq : (box17503_10_gram1563_right.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251a94193a853a891a851a870a8439851a487a3918384a154a140a1a381a081a941)) = box17503_10_gram1565_run0 := by decide +kernel

private def box17503_10_gram1565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1565_run0.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251a94193a853a891a851a870a8439851a4))).map Grid.toRows)
private def box17503_10_gram1565_run8 : Option (Grid 11) := box17503_10_gram1565_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1565_run8_eq : (box17503_10_gram1565_run0.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251a94193a853a891a851a870a8439851a4)) = box17503_10_gram1565_run8 := by decide +kernel

private def box17503_10_gram1565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1565_run8.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251))).map Grid.toRows)
private def box17503_10_gram1565_run16 : Option (Grid 11) := box17503_10_gram1565_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1565_run16_eq : (box17503_10_gram1565_run8.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251)) = box17503_10_gram1565_run16 := by decide +kernel

private def box17503_10_gram1565_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1565_run16.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a8))).map Grid.toRows)
private def box17503_10_gram1565_run24 : Option (Grid 11) := box17503_10_gram1565_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1565_run24_eq : (box17503_10_gram1565_run16.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a8)) = box17503_10_gram1565_run24 := by decide +kernel

private def box17503_10_gram1565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1565_run24.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a872969285))).map Grid.toRows)
private def box17503_10_gram1565_run32 : Option (Grid 11) := box17503_10_gram1565_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1565_run32_eq : (box17503_10_gram1565_run24.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a872969285)) = box17503_10_gram1565_run32 := by decide +kernel

private def box17503_10_gram1565_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1565_run32.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_10_gram1565_run40 : Option (Grid 11) := box17503_10_gram1565_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1565_run40_eq : (box17503_10_gram1565_run32.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_10_gram1565_run40 := by decide +kernel

private theorem box17503_10_gram1565_run : box17503_10_gram1563_right.bind (run row17503Orientation.signs 42 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251a94193a853a891a851a870a8439851a487a3918384a154a140a1a381a081a941) = box17503_10_gram1565_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251a94193a853a891a851a870a8439851a487a3918384a154a140a1a381a081a941 box17503_10_gram1565_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251a94193a853a891a851a870a8439851a4 box17503_10_gram1565_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251 box17503_10_gram1565_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a8 box17503_10_gram1565_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x84104098906292856072954182a091a872969285 box17503_10_gram1565_run32_eq (box17503_10_gram1565_run40_eq)))))

def box17503_10_gram1565 : Tree 11 := .close 42 0x84104098906292856072954182a091a872969285918354a1a251a941954182a0213097a893a891a851a43254918354a1a2514251a94193a853a891a851a870a8439851a487a3918384a154a140a1a381a081a941
private theorem box17503_10_gram1565_checked : box17503_10_gram1565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1563_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1565_run (by decide +kernel)

def box17503_10_gram1563 : Tree 11 := .split 37 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a891a8a94191a8918393a8a941918393a8a94151a89184918384a1a38143818031 1 10 (142582292553344) box17503_10_gram1564 box17503_10_gram1565
private theorem box17503_10_gram1563_checked : box17503_10_gram1563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1562_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1563_run box17503_10_gram1563_left_eq box17503_10_gram1563_right_eq box17503_10_gram1564_checked box17503_10_gram1565_checked

private def box17503_10_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1562_right.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183a94193a891a8a941918393a882a554a1a251a94151a8918384a1a38150818031))).map Grid.toRows)
private def box17503_10_gram1566_run0 : Option (Grid 11) := box17503_10_gram1566_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1566_run0_eq : (box17503_10_gram1562_right.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183a94193a891a8a941918393a882a554a1a251a94151a8918384a1a38150818031)) = box17503_10_gram1566_run0 := by decide +kernel

private def box17503_10_gram1566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1566_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183a94193a891a8a941918393a882a554a1))).map Grid.toRows)
private def box17503_10_gram1566_run8 : Option (Grid 11) := box17503_10_gram1566_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1566_run8_eq : (box17503_10_gram1566_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183a94193a891a8a941918393a882a554a1)) = box17503_10_gram1566_run8 := by decide +kernel

private def box17503_10_gram1566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1566_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183))).map Grid.toRows)
private def box17503_10_gram1566_run16 : Option (Grid 11) := box17503_10_gram1566_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1566_run16_eq : (box17503_10_gram1566_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183)) = box17503_10_gram1566_run16 := by decide +kernel

private def box17503_10_gram1566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1566_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381))).map Grid.toRows)
private def box17503_10_gram1566_run24 : Option (Grid 11) := box17503_10_gram1566_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1566_run24_eq : (box17503_10_gram1566_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381)) = box17503_10_gram1566_run24 := by decide +kernel

private def box17503_10_gram1566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1566_run24.bind (run row17503Orientation.signs 3 0x93a891a88493))).map Grid.toRows)
private def box17503_10_gram1566_run32 : Option (Grid 11) := box17503_10_gram1566_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1566_run32_eq : (box17503_10_gram1566_run24.bind (run row17503Orientation.signs 3 0x93a891a88493)) = box17503_10_gram1566_run32 := by decide +kernel

private theorem box17503_10_gram1566_run : box17503_10_gram1562_right.bind (run row17503Orientation.signs 35 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183a94193a891a8a941918393a882a554a1a251a94151a8918384a1a38150818031) = box17503_10_gram1566_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183a94193a891a8a941918393a882a554a1a251a94151a8918384a1a38150818031 box17503_10_gram1566_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183a94193a891a8a941918393a882a554a1 box17503_10_gram1566_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183 box17503_10_gram1566_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x93a891a8849391834381a94193a891a8849391834381 box17503_10_gram1566_run24_eq (box17503_10_gram1566_run32_eq))))

private def box17503_10_gram1566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1566_run32 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1566_left : Option (Grid 11) := box17503_10_gram1566_leftRows.map Grid.ofRows
private theorem box17503_10_gram1566_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1566_run32 0 0 1 10 (142582292553344) false = box17503_10_gram1566_left := by decide +kernel

private def box17503_10_gram1566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1566_run32 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1566_right : Option (Grid 11) := box17503_10_gram1566_rightRows.map Grid.ofRows
private theorem box17503_10_gram1566_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1566_run32 0 0 1 10 (142582292553344) true = box17503_10_gram1566_right := by decide +kernel

private def box17503_10_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1566_left.bind (run row17503Orientation.signs 8 0x905295a890a850a8a0989052a941954191a850a8928554a1a0819541))).map Grid.toRows)
private def box17503_10_gram1567_run0 : Option (Grid 11) := box17503_10_gram1567_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1567_run0_eq : (box17503_10_gram1566_left.bind (run row17503Orientation.signs 8 0x905295a890a850a8a0989052a941954191a850a8928554a1a0819541)) = box17503_10_gram1567_run0 := by decide +kernel

private def box17503_10_gram1567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1567_run0.bind (run row17503Orientation.signs 6 0x905295a890a850a8a0989052))).map Grid.toRows)
private def box17503_10_gram1567_run8 : Option (Grid 11) := box17503_10_gram1567_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1567_run8_eq : (box17503_10_gram1567_run0.bind (run row17503Orientation.signs 6 0x905295a890a850a8a0989052)) = box17503_10_gram1567_run8 := by decide +kernel

private theorem box17503_10_gram1567_run : box17503_10_gram1566_left.bind (run row17503Orientation.signs 14 0x905295a890a850a8a0989052a941954191a850a8928554a1a0819541) = box17503_10_gram1567_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905295a890a850a8a0989052a941954191a850a8928554a1a0819541 box17503_10_gram1567_run0_eq (box17503_10_gram1567_run8_eq)

def box17503_10_gram1567 : Tree 11 := .close 14 0x905295a890a850a8a0989052a941954191a850a8928554a1a0819541
private theorem box17503_10_gram1567_checked : box17503_10_gram1567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1566_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1567_run (by decide +kernel)

private def box17503_10_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1566_right.bind (run row17503Orientation.signs 8 0x809484934093905292a1438150819541503193a853a891a851a890a8439851a48493918384a154a140a1a3814381a081a941))).map Grid.toRows)
private def box17503_10_gram1568_run0 : Option (Grid 11) := box17503_10_gram1568_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1568_run0_eq : (box17503_10_gram1566_right.bind (run row17503Orientation.signs 8 0x809484934093905292a1438150819541503193a853a891a851a890a8439851a48493918384a154a140a1a3814381a081a941)) = box17503_10_gram1568_run0 := by decide +kernel

private def box17503_10_gram1568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1568_run0.bind (run row17503Orientation.signs 8 0x809484934093905292a1438150819541503193a853a891a851a890a8439851a48493))).map Grid.toRows)
private def box17503_10_gram1568_run8 : Option (Grid 11) := box17503_10_gram1568_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1568_run8_eq : (box17503_10_gram1568_run0.bind (run row17503Orientation.signs 8 0x809484934093905292a1438150819541503193a853a891a851a890a8439851a48493)) = box17503_10_gram1568_run8 := by decide +kernel

private def box17503_10_gram1568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1568_run8.bind (run row17503Orientation.signs 8 0x809484934093905292a14381508195415031))).map Grid.toRows)
private def box17503_10_gram1568_run16 : Option (Grid 11) := box17503_10_gram1568_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1568_run16_eq : (box17503_10_gram1568_run8.bind (run row17503Orientation.signs 8 0x809484934093905292a14381508195415031)) = box17503_10_gram1568_run16 := by decide +kernel

private def box17503_10_gram1568_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1568_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram1568_run24 : Option (Grid 11) := box17503_10_gram1568_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1568_run24_eq : (box17503_10_gram1568_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram1568_run24 := by decide +kernel

private theorem box17503_10_gram1568_run : box17503_10_gram1566_right.bind (run row17503Orientation.signs 25 0x809484934093905292a1438150819541503193a853a891a851a890a8439851a48493918384a154a140a1a3814381a081a941) = box17503_10_gram1568_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809484934093905292a1438150819541503193a853a891a851a890a8439851a48493918384a154a140a1a3814381a081a941 box17503_10_gram1568_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809484934093905292a1438150819541503193a853a891a851a890a8439851a48493 box17503_10_gram1568_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809484934093905292a14381508195415031 box17503_10_gram1568_run16_eq (box17503_10_gram1568_run24_eq)))

def box17503_10_gram1568 : Tree 11 := .close 25 0x809484934093905292a1438150819541503193a853a891a851a890a8439851a48493918384a154a140a1a3814381a081a941
private theorem box17503_10_gram1568_checked : box17503_10_gram1568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1566_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1568_run (by decide +kernel)

def box17503_10_gram1566 : Tree 11 := .split 35 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884934381a94191a89183a94193a891a8a941918393a882a554a1a251a94151a8918384a1a38150818031 1 10 (142582292553344) box17503_10_gram1567 box17503_10_gram1568
private theorem box17503_10_gram1566_checked : box17503_10_gram1566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1562_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1566_run box17503_10_gram1566_left_eq box17503_10_gram1566_right_eq box17503_10_gram1567_checked box17503_10_gram1568_checked

def box17503_10_gram1562 : Tree 11 := .split 4 0x9031938191a451a4 1 8 (186794272551659) box17503_10_gram1563 box17503_10_gram1566
private theorem box17503_10_gram1562_checked : box17503_10_gram1562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1552_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1562_run box17503_10_gram1562_left_eq box17503_10_gram1562_right_eq box17503_10_gram1563_checked box17503_10_gram1566_checked

def box17503_10_gram1552 : Tree 11 := .split 4 0x95a851a8a2859183 1 10 (136319630653016) box17503_10_gram1553 box17503_10_gram1562
private theorem box17503_10_gram1552_checked : box17503_10_gram1552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1551_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1552_run box17503_10_gram1552_left_eq box17503_10_gram1552_right_eq box17503_10_gram1553_checked box17503_10_gram1562_checked

private def box17503_10_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1551_right.bind (run row17503Orientation.signs 8 0x93819183938195a851a89184918384a1))).map Grid.toRows)
private def box17503_10_gram1569_run0 : Option (Grid 11) := box17503_10_gram1569_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1569_run0_eq : (box17503_10_gram1551_right.bind (run row17503Orientation.signs 8 0x93819183938195a851a89184918384a1)) = box17503_10_gram1569_run0 := by decide +kernel

private theorem box17503_10_gram1569_run : box17503_10_gram1551_right.bind (run row17503Orientation.signs 8 0x93819183938195a851a89184918384a1) = box17503_10_gram1569_run0 :=
  box17503_10_gram1569_run0_eq

private def box17503_10_gram1569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1569_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1569_left : Option (Grid 11) := box17503_10_gram1569_leftRows.map Grid.ofRows
private theorem box17503_10_gram1569_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1569_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1569_left := by decide +kernel

private def box17503_10_gram1569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1569_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1569_right : Option (Grid 11) := box17503_10_gram1569_rightRows.map Grid.ofRows
private theorem box17503_10_gram1569_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1569_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1569_right := by decide +kernel

private def box17503_10_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1569_left.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a89183a94175a893a8918354a19381a94187a5918475a184a1a381a371))).map Grid.toRows)
private def box17503_10_gram1570_run0 : Option (Grid 11) := box17503_10_gram1570_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1570_run0_eq : (box17503_10_gram1569_left.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a89183a94175a893a8918354a19381a94187a5918475a184a1a381a371)) = box17503_10_gram1570_run0 := by decide +kernel

private def box17503_10_gram1570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1570_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a89183a94175a893a8918354a1))).map Grid.toRows)
private def box17503_10_gram1570_run8 : Option (Grid 11) := box17503_10_gram1570_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1570_run8_eq : (box17503_10_gram1570_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a89183a94175a893a8918354a1)) = box17503_10_gram1570_run8 := by decide +kernel

private def box17503_10_gram1570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1570_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_10_gram1570_run16 : Option (Grid 11) := box17503_10_gram1570_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1570_run16_eq : (box17503_10_gram1570_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183)) = box17503_10_gram1570_run16 := by decide +kernel

private def box17503_10_gram1570_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1570_run16.bind (run row17503Orientation.signs 2 0x91a89183))).map Grid.toRows)
private def box17503_10_gram1570_run24 : Option (Grid 11) := box17503_10_gram1570_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1570_run24_eq : (box17503_10_gram1570_run16.bind (run row17503Orientation.signs 2 0x91a89183)) = box17503_10_gram1570_run24 := by decide +kernel

private theorem box17503_10_gram1570_run : box17503_10_gram1569_left.bind (run row17503Orientation.signs 26 0x91a89183a94193a891a89183a94193a891a89183a94193a89183a94175a893a8918354a19381a94187a5918475a184a1a381a371) = box17503_10_gram1570_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x91a89183a94193a891a89183a94193a891a89183a94193a89183a94175a893a8918354a19381a94187a5918475a184a1a381a371 box17503_10_gram1570_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x91a89183a94193a891a89183a94193a891a89183a94193a89183a94175a893a8918354a1 box17503_10_gram1570_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x91a89183a94193a891a89183a94193a891a89183 box17503_10_gram1570_run16_eq (box17503_10_gram1570_run24_eq)))

private def box17503_10_gram1570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1570_run24 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1570_left : Option (Grid 11) := box17503_10_gram1570_leftRows.map Grid.ofRows
private theorem box17503_10_gram1570_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1570_run24 0 0 1 8 (186794272551659) false = box17503_10_gram1570_left := by decide +kernel

private def box17503_10_gram1570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1570_run24 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1570_right : Option (Grid 11) := box17503_10_gram1570_rightRows.map Grid.ofRows
private theorem box17503_10_gram1570_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1570_run24 0 0 1 8 (186794272551659) true = box17503_10_gram1570_right := by decide +kernel

private def box17503_10_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1570_left.bind (run row17503Orientation.signs 8 0x431040989076605454a1657190314031612097a875a851a870a850a843986194918487a184a1a9814381a081a9418031))).map Grid.toRows)
private def box17503_10_gram1571_run0 : Option (Grid 11) := box17503_10_gram1571_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1571_run0_eq : (box17503_10_gram1570_left.bind (run row17503Orientation.signs 8 0x431040989076605454a1657190314031612097a875a851a870a850a843986194918487a184a1a9814381a081a9418031)) = box17503_10_gram1571_run0 := by decide +kernel

private def box17503_10_gram1571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1571_run0.bind (run row17503Orientation.signs 8 0x431040989076605454a1657190314031612097a875a851a870a850a843986194))).map Grid.toRows)
private def box17503_10_gram1571_run8 : Option (Grid 11) := box17503_10_gram1571_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1571_run8_eq : (box17503_10_gram1571_run0.bind (run row17503Orientation.signs 8 0x431040989076605454a1657190314031612097a875a851a870a850a843986194)) = box17503_10_gram1571_run8 := by decide +kernel

private def box17503_10_gram1571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1571_run8.bind (run row17503Orientation.signs 8 0x431040989076605454a1657190314031))).map Grid.toRows)
private def box17503_10_gram1571_run16 : Option (Grid 11) := box17503_10_gram1571_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1571_run16_eq : (box17503_10_gram1571_run8.bind (run row17503Orientation.signs 8 0x431040989076605454a1657190314031)) = box17503_10_gram1571_run16 := by decide +kernel

private theorem box17503_10_gram1571_run : box17503_10_gram1570_left.bind (run row17503Orientation.signs 24 0x431040989076605454a1657190314031612097a875a851a870a850a843986194918487a184a1a9814381a081a9418031) = box17503_10_gram1571_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x431040989076605454a1657190314031612097a875a851a870a850a843986194918487a184a1a9814381a081a9418031 box17503_10_gram1571_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x431040989076605454a1657190314031612097a875a851a870a850a843986194 box17503_10_gram1571_run8_eq (box17503_10_gram1571_run16_eq))

def box17503_10_gram1571 : Tree 11 := .close 24 0x431040989076605454a1657190314031612097a875a851a870a850a843986194918487a184a1a9814381a081a9418031
private theorem box17503_10_gram1571_checked : box17503_10_gram1571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1570_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1571_run (by decide +kernel)

private def box17503_10_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1570_right.bind (run row17503Orientation.signs 8 0x90629251954192313240213091a890a83254605454a165714251a9419031403153a851a850a843986194918384a14381a0818031))).map Grid.toRows)
private def box17503_10_gram1572_run0 : Option (Grid 11) := box17503_10_gram1572_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1572_run0_eq : (box17503_10_gram1570_right.bind (run row17503Orientation.signs 8 0x90629251954192313240213091a890a83254605454a165714251a9419031403153a851a850a843986194918384a14381a0818031)) = box17503_10_gram1572_run0 := by decide +kernel

private def box17503_10_gram1572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1572_run0.bind (run row17503Orientation.signs 8 0x90629251954192313240213091a890a83254605454a165714251a9419031403153a851a8))).map Grid.toRows)
private def box17503_10_gram1572_run8 : Option (Grid 11) := box17503_10_gram1572_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1572_run8_eq : (box17503_10_gram1572_run0.bind (run row17503Orientation.signs 8 0x90629251954192313240213091a890a83254605454a165714251a9419031403153a851a8)) = box17503_10_gram1572_run8 := by decide +kernel

private def box17503_10_gram1572_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1572_run8.bind (run row17503Orientation.signs 8 0x90629251954192313240213091a890a832546054))).map Grid.toRows)
private def box17503_10_gram1572_run16 : Option (Grid 11) := box17503_10_gram1572_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1572_run16_eq : (box17503_10_gram1572_run8.bind (run row17503Orientation.signs 8 0x90629251954192313240213091a890a832546054)) = box17503_10_gram1572_run16 := by decide +kernel

private def box17503_10_gram1572_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1572_run16.bind (run row17503Orientation.signs 2 0x90629251))).map Grid.toRows)
private def box17503_10_gram1572_run24 : Option (Grid 11) := box17503_10_gram1572_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1572_run24_eq : (box17503_10_gram1572_run16.bind (run row17503Orientation.signs 2 0x90629251)) = box17503_10_gram1572_run24 := by decide +kernel

private theorem box17503_10_gram1572_run : box17503_10_gram1570_right.bind (run row17503Orientation.signs 26 0x90629251954192313240213091a890a83254605454a165714251a9419031403153a851a850a843986194918384a14381a0818031) = box17503_10_gram1572_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90629251954192313240213091a890a83254605454a165714251a9419031403153a851a850a843986194918384a14381a0818031 box17503_10_gram1572_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90629251954192313240213091a890a83254605454a165714251a9419031403153a851a8 box17503_10_gram1572_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x90629251954192313240213091a890a832546054 box17503_10_gram1572_run16_eq (box17503_10_gram1572_run24_eq)))

def box17503_10_gram1572 : Tree 11 := .close 26 0x90629251954192313240213091a890a83254605454a165714251a9419031403153a851a850a843986194918384a14381a0818031
private theorem box17503_10_gram1572_checked : box17503_10_gram1572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1570_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1572_run (by decide +kernel)

def box17503_10_gram1570 : Tree 11 := .split 26 0x91a89183a94193a891a89183a94193a891a89183a94193a89183a94175a893a8918354a19381a94187a5918475a184a1a381a371 1 8 (186794272551659) box17503_10_gram1571 box17503_10_gram1572
private theorem box17503_10_gram1570_checked : box17503_10_gram1570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1569_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1570_run box17503_10_gram1570_left_eq box17503_10_gram1570_right_eq box17503_10_gram1571_checked box17503_10_gram1572_checked

private def box17503_10_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1569_right.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8a941918393a891a8a941918393a882a5a941918354a1a251903151a851a4918484a1a381a371))).map Grid.toRows)
private def box17503_10_gram1573_run0 : Option (Grid 11) := box17503_10_gram1573_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1573_run0_eq : (box17503_10_gram1569_right.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8a941918393a891a8a941918393a882a5a941918354a1a251903151a851a4918484a1a381a371)) = box17503_10_gram1573_run0 := by decide +kernel

private def box17503_10_gram1573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1573_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8a941918393a891a8a941918393a882a5a941918354a1))).map Grid.toRows)
private def box17503_10_gram1573_run8 : Option (Grid 11) := box17503_10_gram1573_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1573_run8_eq : (box17503_10_gram1573_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8a941918393a891a8a941918393a882a5a941918354a1)) = box17503_10_gram1573_run8 := by decide +kernel

private def box17503_10_gram1573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1573_run8.bind (run row17503Orientation.signs 7 0x93a891a8a94191a8a941918393a8))).map Grid.toRows)
private def box17503_10_gram1573_run16 : Option (Grid 11) := box17503_10_gram1573_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1573_run16_eq : (box17503_10_gram1573_run8.bind (run row17503Orientation.signs 7 0x93a891a8a94191a8a941918393a8)) = box17503_10_gram1573_run16 := by decide +kernel

private theorem box17503_10_gram1573_run : box17503_10_gram1569_right.bind (run row17503Orientation.signs 23 0x93a891a8a94191a8a941918393a891a8a941918393a882a5a941918354a1a251903151a851a4918484a1a381a371) = box17503_10_gram1573_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x93a891a8a94191a8a941918393a891a8a941918393a882a5a941918354a1a251903151a851a4918484a1a381a371 box17503_10_gram1573_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x93a891a8a94191a8a941918393a891a8a941918393a882a5a941918354a1 box17503_10_gram1573_run8_eq (box17503_10_gram1573_run16_eq))

private def box17503_10_gram1573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1573_run16 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1573_left : Option (Grid 11) := box17503_10_gram1573_leftRows.map Grid.ofRows
private theorem box17503_10_gram1573_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1573_run16 0 0 1 8 (186794272551659) false = box17503_10_gram1573_left := by decide +kernel

private def box17503_10_gram1573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1573_run16 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1573_right : Option (Grid 11) := box17503_10_gram1573_rightRows.map Grid.ofRows
private theorem box17503_10_gram1573_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1573_run16 0 0 1 8 (186794272551659) true = box17503_10_gram1573_right := by decide +kernel

private def box17503_10_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1573_left.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054657142514051a94175a853a891a850a8a3814381a08180316120))).map Grid.toRows)
private def box17503_10_gram1574_run0 : Option (Grid 11) := box17503_10_gram1574_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1574_run0_eq : (box17503_10_gram1573_left.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054657142514051a94175a853a891a850a8a3814381a08180316120)) = box17503_10_gram1574_run0 := by decide +kernel

private def box17503_10_gram1574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1574_run0.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054657142514051a94175a8))).map Grid.toRows)
private def box17503_10_gram1574_run8 : Option (Grid 11) := box17503_10_gram1574_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1574_run8_eq : (box17503_10_gram1574_run0.bind (run row17503Orientation.signs 8 0x9062925195419231213091a890a832546054657142514051a94175a8)) = box17503_10_gram1574_run8 := by decide +kernel

private def box17503_10_gram1574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1574_run8.bind (run row17503Orientation.signs 6 0x9062925195419231213091a8))).map Grid.toRows)
private def box17503_10_gram1574_run16 : Option (Grid 11) := box17503_10_gram1574_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1574_run16_eq : (box17503_10_gram1574_run8.bind (run row17503Orientation.signs 6 0x9062925195419231213091a8)) = box17503_10_gram1574_run16 := by decide +kernel

private theorem box17503_10_gram1574_run : box17503_10_gram1573_left.bind (run row17503Orientation.signs 22 0x9062925195419231213091a890a832546054657142514051a94175a853a891a850a8a3814381a08180316120) = box17503_10_gram1574_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9062925195419231213091a890a832546054657142514051a94175a853a891a850a8a3814381a08180316120 box17503_10_gram1574_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9062925195419231213091a890a832546054657142514051a94175a8 box17503_10_gram1574_run8_eq (box17503_10_gram1574_run16_eq))

def box17503_10_gram1574 : Tree 11 := .close 22 0x9062925195419231213091a890a832546054657142514051a94175a853a891a850a8a3814381a08180316120
private theorem box17503_10_gram1574_checked : box17503_10_gram1574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1573_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1574_run (by decide +kernel)

private def box17503_10_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1573_right.bind (run row17503Orientation.signs 8 0x843043104098849390524381925140519541215093a891a851a850a892858493918384a1a3814381a0815081a94195418031))).map Grid.toRows)
private def box17503_10_gram1575_run0 : Option (Grid 11) := box17503_10_gram1575_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1575_run0_eq : (box17503_10_gram1573_right.bind (run row17503Orientation.signs 8 0x843043104098849390524381925140519541215093a891a851a850a892858493918384a1a3814381a0815081a94195418031)) = box17503_10_gram1575_run0 := by decide +kernel

private def box17503_10_gram1575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1575_run0.bind (run row17503Orientation.signs 8 0x843043104098849390524381925140519541215093a891a851a850a8928584939183))).map Grid.toRows)
private def box17503_10_gram1575_run8 : Option (Grid 11) := box17503_10_gram1575_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1575_run8_eq : (box17503_10_gram1575_run0.bind (run row17503Orientation.signs 8 0x843043104098849390524381925140519541215093a891a851a850a8928584939183)) = box17503_10_gram1575_run8 := by decide +kernel

private def box17503_10_gram1575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1575_run8.bind (run row17503Orientation.signs 8 0x843043104098849390524381925140519541))).map Grid.toRows)
private def box17503_10_gram1575_run16 : Option (Grid 11) := box17503_10_gram1575_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1575_run16_eq : (box17503_10_gram1575_run8.bind (run row17503Orientation.signs 8 0x843043104098849390524381925140519541)) = box17503_10_gram1575_run16 := by decide +kernel

private def box17503_10_gram1575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1575_run16.bind (run row17503Orientation.signs 1 0x8430))).map Grid.toRows)
private def box17503_10_gram1575_run24 : Option (Grid 11) := box17503_10_gram1575_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1575_run24_eq : (box17503_10_gram1575_run16.bind (run row17503Orientation.signs 1 0x8430)) = box17503_10_gram1575_run24 := by decide +kernel

private theorem box17503_10_gram1575_run : box17503_10_gram1573_right.bind (run row17503Orientation.signs 25 0x843043104098849390524381925140519541215093a891a851a850a892858493918384a1a3814381a0815081a94195418031) = box17503_10_gram1575_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x843043104098849390524381925140519541215093a891a851a850a892858493918384a1a3814381a0815081a94195418031 box17503_10_gram1575_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x843043104098849390524381925140519541215093a891a851a850a8928584939183 box17503_10_gram1575_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x843043104098849390524381925140519541 box17503_10_gram1575_run16_eq (box17503_10_gram1575_run24_eq)))

def box17503_10_gram1575 : Tree 11 := .close 25 0x843043104098849390524381925140519541215093a891a851a850a892858493918384a1a3814381a0815081a94195418031
private theorem box17503_10_gram1575_checked : box17503_10_gram1575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1573_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1575_run (by decide +kernel)

def box17503_10_gram1573 : Tree 11 := .split 23 0x93a891a8a94191a8a941918393a891a8a941918393a882a5a941918354a1a251903151a851a4918484a1a381a371 1 8 (186794272551659) box17503_10_gram1574 box17503_10_gram1575
private theorem box17503_10_gram1573_checked : box17503_10_gram1573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1569_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1573_run box17503_10_gram1573_left_eq box17503_10_gram1573_right_eq box17503_10_gram1574_checked box17503_10_gram1575_checked

def box17503_10_gram1569 : Tree 11 := .split 8 0x93819183938195a851a89184918384a1 1 10 (136319630653016) box17503_10_gram1570 box17503_10_gram1573
private theorem box17503_10_gram1569_checked : box17503_10_gram1569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1551_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1569_run box17503_10_gram1569_left_eq box17503_10_gram1569_right_eq box17503_10_gram1570_checked box17503_10_gram1573_checked

def box17503_10_gram1551 : Tree 11 := .split 1 0x8431 8 10 (-11066392646451) box17503_10_gram1552 box17503_10_gram1569
theorem box17503_10_gram1551_checked : box17503_10_gram1551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1533_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1551_run box17503_10_gram1551_left_eq box17503_10_gram1551_right_eq box17503_10_gram1552_checked box17503_10_gram1569_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
