module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1891_right.bind (run row17503Orientation.signs 7 0x87a187a5918375a151a4918484a1))).map Grid.toRows)
private def box17503_13_gram1899_run0 : Option (Grid 11) := box17503_13_gram1899_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1899_run0_eq : (box17503_13_gram1891_right.bind (run row17503Orientation.signs 7 0x87a187a5918375a151a4918484a1)) = box17503_13_gram1899_run0 := by decide +kernel

private theorem box17503_13_gram1899_run : box17503_13_gram1891_right.bind (run row17503Orientation.signs 7 0x87a187a5918375a151a4918484a1) = box17503_13_gram1899_run0 :=
  box17503_13_gram1899_run0_eq

private def box17503_13_gram1899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1899_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1899_left : Option (Grid 11) := box17503_13_gram1899_leftRows.map Grid.ofRows
private theorem box17503_13_gram1899_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1899_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1899_left := by decide +kernel

private def box17503_13_gram1899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1899_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1899_right : Option (Grid 11) := box17503_13_gram1899_rightRows.map Grid.ofRows
private theorem box17503_13_gram1899_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1899_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1899_right := by decide +kernel

private def box17503_13_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1899_left.bind (run row17503Orientation.signs 8 0x93a8a9413254918393a84251a941918393a854a1a94153a851a870a843989184918387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram1900_run0 : Option (Grid 11) := box17503_13_gram1900_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1900_run0_eq : (box17503_13_gram1899_left.bind (run row17503Orientation.signs 8 0x93a8a9413254918393a84251a941918393a854a1a94153a851a870a843989184918387a184a1a38193814381a0818031)) = box17503_13_gram1900_run0 := by decide +kernel

private def box17503_13_gram1900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1900_run0.bind (run row17503Orientation.signs 8 0x93a8a9413254918393a84251a941918393a854a1a94153a851a870a843989184))).map Grid.toRows)
private def box17503_13_gram1900_run8 : Option (Grid 11) := box17503_13_gram1900_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1900_run8_eq : (box17503_13_gram1900_run0.bind (run row17503Orientation.signs 8 0x93a8a9413254918393a84251a941918393a854a1a94153a851a870a843989184)) = box17503_13_gram1900_run8 := by decide +kernel

private def box17503_13_gram1900_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1900_run8.bind (run row17503Orientation.signs 8 0x93a8a9413254918393a84251a9419183))).map Grid.toRows)
private def box17503_13_gram1900_run16 : Option (Grid 11) := box17503_13_gram1900_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1900_run16_eq : (box17503_13_gram1900_run8.bind (run row17503Orientation.signs 8 0x93a8a9413254918393a84251a9419183)) = box17503_13_gram1900_run16 := by decide +kernel

private theorem box17503_13_gram1900_run : box17503_13_gram1899_left.bind (run row17503Orientation.signs 24 0x93a8a9413254918393a84251a941918393a854a1a94153a851a870a843989184918387a184a1a38193814381a0818031) = box17503_13_gram1900_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93a8a9413254918393a84251a941918393a854a1a94153a851a870a843989184918387a184a1a38193814381a0818031 box17503_13_gram1900_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93a8a9413254918393a84251a941918393a854a1a94153a851a870a843989184 box17503_13_gram1900_run8_eq (box17503_13_gram1900_run16_eq))

private def box17503_13_gram1900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1900_run16 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1900_left : Option (Grid 11) := box17503_13_gram1900_leftRows.map Grid.ofRows
private theorem box17503_13_gram1900_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1900_run16 0 0 1 10 (119780104881968) false = box17503_13_gram1900_left := by decide +kernel

private def box17503_13_gram1900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1900_run16 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1900_right : Option (Grid 11) := box17503_13_gram1900_rightRows.map Grid.ofRows
private theorem box17503_13_gram1900_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1900_run16 0 0 1 10 (119780104881968) true = box17503_13_gram1900_right := by decide +kernel

private def box17503_13_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1900_left.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a851a870a84398a08791843254918387a184a154a1a981a381a0814251a9412130))).map Grid.toRows)
private def box17503_13_gram1901_run0 : Option (Grid 11) := box17503_13_gram1901_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1901_run0_eq : (box17503_13_gram1900_left.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a851a870a84398a08791843254918387a184a154a1a981a381a0814251a9412130)) = box17503_13_gram1901_run0 := by decide +kernel

private def box17503_13_gram1901_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1901_run0.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a851a870a84398a08791843254918387a1))).map Grid.toRows)
private def box17503_13_gram1901_run8 : Option (Grid 11) := box17503_13_gram1901_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1901_run8_eq : (box17503_13_gram1901_run0.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a851a870a84398a08791843254918387a1)) = box17503_13_gram1901_run8 := by decide +kernel

private def box17503_13_gram1901_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1901_run8.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a8))).map Grid.toRows)
private def box17503_13_gram1901_run16 : Option (Grid 11) := box17503_13_gram1901_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1901_run16_eq : (box17503_13_gram1901_run8.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a8)) = box17503_13_gram1901_run16 := by decide +kernel

private def box17503_13_gram1901_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1901_run16.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a08732549183))).map Grid.toRows)
private def box17503_13_gram1901_run24 : Option (Grid 11) := box17503_13_gram1901_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1901_run24_eq : (box17503_13_gram1901_run16.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a08732549183)) = box17503_13_gram1901_run24 := by decide +kernel

private def box17503_13_gram1901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1901_run24.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a94192319031))).map Grid.toRows)
private def box17503_13_gram1901_run32 : Option (Grid 11) := box17503_13_gram1901_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1901_run32_eq : (box17503_13_gram1901_run24.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a94192319031)) = box17503_13_gram1901_run32 := by decide +kernel

private def box17503_13_gram1901_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1901_run32.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a8))).map Grid.toRows)
private def box17503_13_gram1901_run40 : Option (Grid 11) := box17503_13_gram1901_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1901_run40_eq : (box17503_13_gram1901_run32.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a8)) = box17503_13_gram1901_run40 := by decide +kernel

private def box17503_13_gram1901_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1901_run40.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a840987296))).map Grid.toRows)
private def box17503_13_gram1901_run48 : Option (Grid 11) := box17503_13_gram1901_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1901_run48_eq : (box17503_13_gram1901_run40.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a840987296)) = box17503_13_gram1901_run48 := by decide +kernel

private def box17503_13_gram1901_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1901_run48.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a041))).map Grid.toRows)
private def box17503_13_gram1901_run56 : Option (Grid 11) := box17503_13_gram1901_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1901_run56_eq : (box17503_13_gram1901_run48.bind (run row17503Orientation.signs 8 0x9084906292a180a140a1a271a251a941a041)) = box17503_13_gram1901_run56 := by decide +kernel

private def box17503_13_gram1901_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1901_run56.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_13_gram1901_run64 : Option (Grid 11) := box17503_13_gram1901_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1901_run64_eq : (box17503_13_gram1901_run56.bind (run row17503Orientation.signs 1 0x9084)) = box17503_13_gram1901_run64 := by decide +kernel

private theorem box17503_13_gram1901_run : box17503_13_gram1900_left.bind (run row17503Orientation.signs 65 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a851a870a84398a08791843254918387a184a154a1a981a381a0814251a9412130) = box17503_13_gram1901_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a851a870a84398a08791843254918387a184a154a1a981a381a0814251a9412130 box17503_13_gram1901_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a851a870a84398a08791843254918387a1 box17503_13_gram1901_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a8 box17503_13_gram1901_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a08732549183 box17503_13_gram1901_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a94192319031 box17503_13_gram1901_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a8 box17503_13_gram1901_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a840987296 box17503_13_gram1901_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x9084906292a180a140a1a271a251a941a041 box17503_13_gram1901_run56_eq (box17503_13_gram1901_run64_eq))))))))

def box17503_13_gram1901 : Tree 11 := .close 65 0x9084906292a180a140a1a271a251a941a0418490a9809180213091a890a84098729690766072a94192313240213097a891a87296918340a1a9814251a941923190313240213097a893a891a8a0873254918354a140a1a9814251a941213093a853a851a870a84398a08791843254918387a184a154a1a981a381a0814251a9412130
private theorem box17503_13_gram1901_checked : box17503_13_gram1901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1900_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1901_run (by decide +kernel)

private def box17503_13_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1900_right.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a83254918354a14251a941213093a853a851a8439891843254918384a154a1a381))).map Grid.toRows)
private def box17503_13_gram1902_run0 : Option (Grid 11) := box17503_13_gram1902_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1902_run0_eq : (box17503_13_gram1900_right.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a83254918354a14251a941213093a853a851a8439891843254918384a154a1a381)) = box17503_13_gram1902_run0 := by decide +kernel

private def box17503_13_gram1902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1902_run0.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a83254918354a14251a941213093a853a8))).map Grid.toRows)
private def box17503_13_gram1902_run8 : Option (Grid 11) := box17503_13_gram1902_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1902_run8_eq : (box17503_13_gram1902_run0.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a83254918354a14251a941213093a853a8)) = box17503_13_gram1902_run8 := by decide +kernel

private def box17503_13_gram1902_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1902_run8.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a8))).map Grid.toRows)
private def box17503_13_gram1902_run16 : Option (Grid 11) := box17503_13_gram1902_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1902_run16_eq : (box17503_13_gram1902_run8.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a8)) = box17503_13_gram1902_run16 := by decide +kernel

private def box17503_13_gram1902_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1902_run16.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8))).map Grid.toRows)
private def box17503_13_gram1902_run24 : Option (Grid 11) := box17503_13_gram1902_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1902_run24_eq : (box17503_13_gram1902_run16.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8)) = box17503_13_gram1902_run24 := by decide +kernel

private def box17503_13_gram1902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1902_run24.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183))).map Grid.toRows)
private def box17503_13_gram1902_run32 : Option (Grid 11) := box17503_13_gram1902_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1902_run32_eq : (box17503_13_gram1902_run24.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183)) = box17503_13_gram1902_run32 := by decide +kernel

private def box17503_13_gram1902_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1902_run32.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183))).map Grid.toRows)
private def box17503_13_gram1902_run40 : Option (Grid 11) := box17503_13_gram1902_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1902_run40_eq : (box17503_13_gram1902_run32.bind (run row17503Orientation.signs 8 0x97a893a891a89183a981a251a941213093a891a832549183)) = box17503_13_gram1902_run40 := by decide +kernel

private def box17503_13_gram1902_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1902_run40.bind (run row17503Orientation.signs 4 0x97a893a891a89183))).map Grid.toRows)
private def box17503_13_gram1902_run48 : Option (Grid 11) := box17503_13_gram1902_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1902_run48_eq : (box17503_13_gram1902_run40.bind (run row17503Orientation.signs 4 0x97a893a891a89183)) = box17503_13_gram1902_run48 := by decide +kernel

private theorem box17503_13_gram1902_run : box17503_13_gram1900_right.bind (run row17503Orientation.signs 52 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a83254918354a14251a941213093a853a851a8439891843254918384a154a1a381) = box17503_13_gram1902_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a83254918354a14251a941213093a853a851a8439891843254918384a154a1a381 box17503_13_gram1902_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a83254918354a14251a941213093a853a8 box17503_13_gram1902_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a8 box17503_13_gram1902_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8 box17503_13_gram1902_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183 box17503_13_gram1902_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x97a893a891a89183a981a251a941213093a891a832549183 box17503_13_gram1902_run40_eq (box17503_13_gram1902_run48_eq))))))

private def box17503_13_gram1902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1902_run48 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1902_left : Option (Grid 11) := box17503_13_gram1902_leftRows.map Grid.ofRows
private theorem box17503_13_gram1902_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1902_run48 0 0 8 10 (-20757655685272) false = box17503_13_gram1902_left := by decide +kernel

private def box17503_13_gram1902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1902_run48 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1902_right : Option (Grid 11) := box17503_13_gram1902_rightRows.map Grid.ofRows
private theorem box17503_13_gram1902_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1902_run48 0 0 8 10 (-20757655685272) true = box17503_13_gram1902_right := by decide +kernel

private def box17503_13_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1902_left.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251a94197a875a893a853a891a871a851a870a87296918384a192a1a981a381a941))).map Grid.toRows)
private def box17503_13_gram1903_run0 : Option (Grid 11) := box17503_13_gram1903_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1903_run0_eq : (box17503_13_gram1902_left.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251a94197a875a893a853a891a871a851a870a87296918384a192a1a981a381a941)) = box17503_13_gram1903_run0 := by decide +kernel

private def box17503_13_gram1903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1903_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251a94197a875a893a853a891a871a851a8))).map Grid.toRows)
private def box17503_13_gram1903_run8 : Option (Grid 11) := box17503_13_gram1903_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1903_run8_eq : (box17503_13_gram1903_run0.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251a94197a875a893a853a891a871a851a8)) = box17503_13_gram1903_run8 := by decide +kernel

private def box17503_13_gram1903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1903_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251))).map Grid.toRows)
private def box17503_13_gram1903_run16 : Option (Grid 11) := box17503_13_gram1903_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1903_run16_eq : (box17503_13_gram1903_run8.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251)) = box17503_13_gram1903_run16 := by decide +kernel

private def box17503_13_gram1903_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1903_run16.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a89276325491836072))).map Grid.toRows)
private def box17503_13_gram1903_run24 : Option (Grid 11) := box17503_13_gram1903_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1903_run24_eq : (box17503_13_gram1903_run16.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a89276325491836072)) = box17503_13_gram1903_run24 := by decide +kernel

private def box17503_13_gram1903_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1903_run24.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541))).map Grid.toRows)
private def box17503_13_gram1903_run32 : Option (Grid 11) := box17503_13_gram1903_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1903_run32_eq : (box17503_13_gram1903_run24.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541)) = box17503_13_gram1903_run32 := by decide +kernel

private def box17503_13_gram1903_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1903_run32.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098))).map Grid.toRows)
private def box17503_13_gram1903_run40 : Option (Grid 11) := box17503_13_gram1903_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1903_run40_eq : (box17503_13_gram1903_run32.bind (run row17503Orientation.signs 8 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098)) = box17503_13_gram1903_run40 := by decide +kernel

private def box17503_13_gram1903_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1903_run40.bind (run row17503Orientation.signs 7 0x905292a150a1a251a9419541a041))).map Grid.toRows)
private def box17503_13_gram1903_run48 : Option (Grid 11) := box17503_13_gram1903_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1903_run48_eq : (box17503_13_gram1903_run40.bind (run row17503Orientation.signs 7 0x905292a150a1a251a9419541a041)) = box17503_13_gram1903_run48 := by decide +kernel

private theorem box17503_13_gram1903_run : box17503_13_gram1902_left.bind (run row17503Orientation.signs 55 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251a94197a875a893a853a891a871a851a870a87296918384a192a1a981a381a941) = box17503_13_gram1903_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251a94197a875a893a853a891a871a851a870a87296918384a192a1a981a381a941 box17503_13_gram1903_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251a94197a875a893a853a891a871a851a8 box17503_13_gram1903_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251 box17503_13_gram1903_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a89276325491836072 box17503_13_gram1903_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541 box17503_13_gram1903_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098 box17503_13_gram1903_run40_eq (box17503_13_gram1903_run48_eq))))))

def box17503_13_gram1903 : Tree 11 := .close 55 0x905292a150a1a251a9419541a041a29095809180213090a850a8a0984098927632549062925172514251a9419541213097a895a891a8927632549183607275a154a192a1a9814381a25172514251a94197a875a893a853a891a871a851a870a87296918384a192a1a981a381a941
private theorem box17503_13_gram1903_checked : box17503_13_gram1903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1902_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1903_run (by decide +kernel)

private def box17503_13_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1902_right.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a891a871a851a870a850a843986198a087918487a184a1a981a381a081a9416120))).map Grid.toRows)
private def box17503_13_gram1904_run0 : Option (Grid 11) := box17503_13_gram1904_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1904_run0_eq : (box17503_13_gram1902_right.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a891a871a851a870a850a843986198a087918487a184a1a981a381a081a9416120)) = box17503_13_gram1904_run0 := by decide +kernel

private def box17503_13_gram1904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1904_run0.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a891a871a851a870a850a843986198a087))).map Grid.toRows)
private def box17503_13_gram1904_run8 : Option (Grid 11) := box17503_13_gram1904_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1904_run8_eq : (box17503_13_gram1904_run0.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a891a871a851a870a850a843986198a087)) = box17503_13_gram1904_run8 := by decide +kernel

private def box17503_13_gram1904_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1904_run8.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a8))).map Grid.toRows)
private def box17503_13_gram1904_run16 : Option (Grid 11) := box17503_13_gram1904_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1904_run16_eq : (box17503_13_gram1904_run8.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a8)) = box17503_13_gram1904_run16 := by decide +kernel

private def box17503_13_gram1904_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1904_run16.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a0984098907632546054))).map Grid.toRows)
private def box17503_13_gram1904_run24 : Option (Grid 11) := box17503_13_gram1904_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1904_run24_eq : (box17503_13_gram1904_run16.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a0984098907632546054)) = box17503_13_gram1904_run24 := by decide +kernel

private def box17503_13_gram1904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1904_run24.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180a940))).map Grid.toRows)
private def box17503_13_gram1904_run32 : Option (Grid 11) := box17503_13_gram1904_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1904_run32_eq : (box17503_13_gram1904_run24.bind (run row17503Orientation.signs 8 0x906292a190a1a251a941a041a290a9809180a940)) = box17503_13_gram1904_run32 := by decide +kernel

private def box17503_13_gram1904_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1904_run32.bind (run row17503Orientation.signs 2 0x906292a1))).map Grid.toRows)
private def box17503_13_gram1904_run40 : Option (Grid 11) := box17503_13_gram1904_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1904_run40_eq : (box17503_13_gram1904_run32.bind (run row17503Orientation.signs 2 0x906292a1)) = box17503_13_gram1904_run40 := by decide +kernel

private theorem box17503_13_gram1904_run : box17503_13_gram1902_right.bind (run row17503Orientation.signs 42 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a891a871a851a870a850a843986198a087918487a184a1a981a381a081a9416120) = box17503_13_gram1904_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a891a871a851a870a850a843986198a087918487a184a1a981a381a081a9416120 box17503_13_gram1904_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a891a871a851a870a850a843986198a087 box17503_13_gram1904_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a8 box17503_13_gram1904_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a0984098907632546054 box17503_13_gram1904_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x906292a190a1a251a941a041a290a9809180a940 box17503_13_gram1904_run32_eq (box17503_13_gram1904_run40_eq)))))

def box17503_13_gram1904 : Tree 11 := .close 42 0x906292a190a1a251a941a041a290a9809180a940213091a890a8a098409890763254605454a165714251a941403197a875a853a891a871a851a870a850a843986198a087918487a184a1a981a381a081a9416120
private theorem box17503_13_gram1904_checked : box17503_13_gram1904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1902_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1904_run (by decide +kernel)

def box17503_13_gram1902 : Tree 11 := .split 52 0x97a893a891a89183a981a251a941213093a891a832549183a9814251a941213093a891a832549183a9814251a94193a891a8a941213091a8325491834251a9419031213093a891a83254918354a14251a941213093a853a851a8439891843254918384a154a1a381 8 10 (-20757655685272) box17503_13_gram1903 box17503_13_gram1904
private theorem box17503_13_gram1902_checked : box17503_13_gram1902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1900_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1902_run box17503_13_gram1902_left_eq box17503_13_gram1902_right_eq box17503_13_gram1903_checked box17503_13_gram1904_checked

def box17503_13_gram1900 : Tree 11 := .split 24 0x93a8a9413254918393a84251a941918393a854a1a94153a851a870a843989184918387a184a1a38193814381a0818031 1 10 (119780104881968) box17503_13_gram1901 box17503_13_gram1902
private theorem box17503_13_gram1900_checked : box17503_13_gram1900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1899_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1900_run box17503_13_gram1900_left_eq box17503_13_gram1900_right_eq box17503_13_gram1901_checked box17503_13_gram1902_checked

private def box17503_13_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1899_right.bind (run row17503Orientation.signs 8 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a89184918384a1a38193818031))).map Grid.toRows)
private def box17503_13_gram1905_run0 : Option (Grid 11) := box17503_13_gram1905_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1905_run0_eq : (box17503_13_gram1899_right.bind (run row17503Orientation.signs 8 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a89184918384a1a38193818031)) = box17503_13_gram1905_run0 := by decide +kernel

private def box17503_13_gram1905_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1905_run0.bind (run row17503Orientation.signs 8 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381))).map Grid.toRows)
private def box17503_13_gram1905_run8 : Option (Grid 11) := box17503_13_gram1905_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1905_run8_eq : (box17503_13_gram1905_run0.bind (run row17503Orientation.signs 8 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381)) = box17503_13_gram1905_run8 := by decide +kernel

private def box17503_13_gram1905_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1905_run8.bind (run row17503Orientation.signs 8 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_13_gram1905_run16 : Option (Grid 11) := box17503_13_gram1905_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1905_run16_eq : (box17503_13_gram1905_run8.bind (run row17503Orientation.signs 8 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a8)) = box17503_13_gram1905_run16 := by decide +kernel

private def box17503_13_gram1905_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1905_run16.bind (run row17503Orientation.signs 5 0x91a8918393a8a94191a8))).map Grid.toRows)
private def box17503_13_gram1905_run24 : Option (Grid 11) := box17503_13_gram1905_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1905_run24_eq : (box17503_13_gram1905_run16.bind (run row17503Orientation.signs 5 0x91a8918393a8a94191a8)) = box17503_13_gram1905_run24 := by decide +kernel

private theorem box17503_13_gram1905_run : box17503_13_gram1899_right.bind (run row17503Orientation.signs 29 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a89184918384a1a38193818031) = box17503_13_gram1905_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a89184918384a1a38193818031 box17503_13_gram1905_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381 box17503_13_gram1905_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a8 box17503_13_gram1905_run16_eq (box17503_13_gram1905_run24_eq)))

private def box17503_13_gram1905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1905_run24 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1905_left : Option (Grid 11) := box17503_13_gram1905_leftRows.map Grid.ofRows
private theorem box17503_13_gram1905_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1905_run24 0 0 1 10 (119780104881968) false = box17503_13_gram1905_left := by decide +kernel

private def box17503_13_gram1905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1905_run24 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1905_right : Option (Grid 11) := box17503_13_gram1905_rightRows.map Grid.ofRows
private theorem box17503_13_gram1905_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1905_run24 0 0 1 10 (119780104881968) true = box17503_13_gram1905_right := by decide +kernel

private def box17503_13_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1905_left.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a832548493918354a14251a94193a853a891a851a870a8439887a184a154a1a3814381a081a941))).map Grid.toRows)
private def box17503_13_gram1906_run0 : Option (Grid 11) := box17503_13_gram1906_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run0_eq : (box17503_13_gram1905_left.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a832548493918354a14251a94193a853a891a851a870a8439887a184a154a1a3814381a081a941)) = box17503_13_gram1906_run0 := by decide +kernel

private def box17503_13_gram1906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run0.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a832548493918354a14251a94193a853a891a851a870a8))).map Grid.toRows)
private def box17503_13_gram1906_run8 : Option (Grid 11) := box17503_13_gram1906_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run8_eq : (box17503_13_gram1906_run0.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a832548493918354a14251a94193a853a891a851a870a8)) = box17503_13_gram1906_run8 := by decide +kernel

private def box17503_13_gram1906_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run8.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a8325484939183))).map Grid.toRows)
private def box17503_13_gram1906_run16 : Option (Grid 11) := box17503_13_gram1906_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run16_eq : (box17503_13_gram1906_run8.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a8325484939183)) = box17503_13_gram1906_run16 := by decide +kernel

private def box17503_13_gram1906_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run16.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a83254849391834381))).map Grid.toRows)
private def box17503_13_gram1906_run24 : Option (Grid 11) := box17503_13_gram1906_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run24_eq : (box17503_13_gram1906_run16.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a83254849391834381)) = box17503_13_gram1906_run24 := by decide +kernel

private def box17503_13_gram1906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run24.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a941))).map Grid.toRows)
private def box17503_13_gram1906_run32 : Option (Grid 11) := box17503_13_gram1906_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run32_eq : (box17503_13_gram1906_run24.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a941)) = box17503_13_gram1906_run32 := by decide +kernel

private def box17503_13_gram1906_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run32.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a9412130))).map Grid.toRows)
private def box17503_13_gram1906_run40 : Option (Grid 11) := box17503_13_gram1906_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run40_eq : (box17503_13_gram1906_run32.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a9412130)) = box17503_13_gram1906_run40 := by decide +kernel

private def box17503_13_gram1906_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run40.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a8))).map Grid.toRows)
private def box17503_13_gram1906_run48 : Option (Grid 11) := box17503_13_gram1906_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run48_eq : (box17503_13_gram1906_run40.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a8)) = box17503_13_gram1906_run48 := by decide +kernel

private def box17503_13_gram1906_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run48.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a391))).map Grid.toRows)
private def box17503_13_gram1906_run56 : Option (Grid 11) := box17503_13_gram1906_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run56_eq : (box17503_13_gram1906_run48.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a391)) = box17503_13_gram1906_run56 := by decide +kernel

private def box17503_13_gram1906_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run56.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a8))).map Grid.toRows)
private def box17503_13_gram1906_run64 : Option (Grid 11) := box17503_13_gram1906_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run64_eq : (box17503_13_gram1906_run56.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a8)) = box17503_13_gram1906_run64 := by decide +kernel

private def box17503_13_gram1906_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run64.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a391))).map Grid.toRows)
private def box17503_13_gram1906_run72 : Option (Grid 11) := box17503_13_gram1906_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run72_eq : (box17503_13_gram1906_run64.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a391)) = box17503_13_gram1906_run72 := by decide +kernel

private def box17503_13_gram1906_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run72.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a8))).map Grid.toRows)
private def box17503_13_gram1906_run80 : Option (Grid 11) := box17503_13_gram1906_run80Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run80_eq : (box17503_13_gram1906_run72.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a8)) = box17503_13_gram1906_run80 := by decide +kernel

private def box17503_13_gram1906_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run80.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a0989183))).map Grid.toRows)
private def box17503_13_gram1906_run88 : Option (Grid 11) := box17503_13_gram1906_run88Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run88_eq : (box17503_13_gram1906_run80.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a0989183)) = box17503_13_gram1906_run88 := by decide +kernel

private def box17503_13_gram1906_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run88.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941))).map Grid.toRows)
private def box17503_13_gram1906_run96 : Option (Grid 11) := box17503_13_gram1906_run96Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run96_eq : (box17503_13_gram1906_run88.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941)) = box17503_13_gram1906_run96 := by decide +kernel

private def box17503_13_gram1906_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run96.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7))).map Grid.toRows)
private def box17503_13_gram1906_run104 : Option (Grid 11) := box17503_13_gram1906_run104Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run104_eq : (box17503_13_gram1906_run96.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7)) = box17503_13_gram1906_run104 := by decide +kernel

private def box17503_13_gram1906_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1906_run104.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a9))).map Grid.toRows)
private def box17503_13_gram1906_run112 : Option (Grid 11) := box17503_13_gram1906_run112Rows.map Grid.ofRows
private theorem box17503_13_gram1906_run112_eq : (box17503_13_gram1906_run104.bind (run row17503Orientation.signs 8 0xa963a391a671a9809380613063a961a9)) = box17503_13_gram1906_run112 := by decide +kernel

private theorem box17503_13_gram1906_run : box17503_13_gram1905_left.bind (run row17503Orientation.signs 120 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a832548493918354a14251a94193a853a891a851a870a8439887a184a154a1a3814381a081a941) = box17503_13_gram1906_run112 :=
  run_from_eq row17503Orientation.signs 8 112 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a832548493918354a14251a94193a853a891a851a870a8439887a184a154a1a3814381a081a941 box17503_13_gram1906_run0_eq (run_from_eq row17503Orientation.signs 8 104 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a832548493918354a14251a94193a853a891a851a870a8 box17503_13_gram1906_run8_eq (run_from_eq row17503Orientation.signs 8 96 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a8325484939183 box17503_13_gram1906_run16_eq (run_from_eq row17503Orientation.signs 8 88 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a83254849391834381 box17503_13_gram1906_run24_eq (run_from_eq row17503Orientation.signs 8 80 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a941 box17503_13_gram1906_run32_eq (run_from_eq row17503Orientation.signs 8 72 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a9412130 box17503_13_gram1906_run40_eq (run_from_eq row17503Orientation.signs 8 64 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a8 box17503_13_gram1906_run48_eq (run_from_eq row17503Orientation.signs 8 56 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a391 box17503_13_gram1906_run56_eq (run_from_eq row17503Orientation.signs 8 48 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a8 box17503_13_gram1906_run64_eq (run_from_eq row17503Orientation.signs 8 40 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a391 box17503_13_gram1906_run72_eq (run_from_eq row17503Orientation.signs 8 32 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a8 box17503_13_gram1906_run80_eq (run_from_eq row17503Orientation.signs 8 24 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a0989183 box17503_13_gram1906_run88_eq (run_from_eq row17503Orientation.signs 8 16 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941 box17503_13_gram1906_run96_eq (run_from_eq row17503Orientation.signs 8 8 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7 box17503_13_gram1906_run104_eq (box17503_13_gram1906_run112_eq))))))))))))))

def box17503_13_gram1906 : Tree 11 := .close 120 0xa963a391a671a9809380613063a961a960a993a891a890a8a698619886a763a7a69797a6a976906292a1a391a251a941a690a290a980213091a890a8a09891836072906292a1a251a9413240213097a893a891a8a69772969183607292a1a3914381a2514251a94140313240213097a893a891a8729632548493918392a1a3914381a2514251a9414031213097a893a891a832548493918343814251a941213093a891a832548493918343814251a9419031213093a891a832548493918343814251a941213093a891a832548493918354a14251a94193a853a891a851a870a8439887a184a154a1a3814381a081a941
private theorem box17503_13_gram1906_checked : box17503_13_gram1906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1905_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1906_run (by decide +kernel)

private def box17503_13_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1905_right.bind (run row17503Orientation.signs 8 0x64a997a893a891a8a94191a89183a94193a891a89183a941903193a891a8a941918354a193a891a851a8439851a484a1a381a941))).map Grid.toRows)
private def box17503_13_gram1907_run0 : Option (Grid 11) := box17503_13_gram1907_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1907_run0_eq : (box17503_13_gram1905_right.bind (run row17503Orientation.signs 8 0x64a997a893a891a8a94191a89183a94193a891a89183a941903193a891a8a941918354a193a891a851a8439851a484a1a381a941)) = box17503_13_gram1907_run0 := by decide +kernel

private def box17503_13_gram1907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1907_run0.bind (run row17503Orientation.signs 8 0x64a997a893a891a8a94191a89183a94193a891a89183a941903193a891a8a941918354a1))).map Grid.toRows)
private def box17503_13_gram1907_run8 : Option (Grid 11) := box17503_13_gram1907_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1907_run8_eq : (box17503_13_gram1907_run0.bind (run row17503Orientation.signs 8 0x64a997a893a891a8a94191a89183a94193a891a89183a941903193a891a8a941918354a1)) = box17503_13_gram1907_run8 := by decide +kernel

private def box17503_13_gram1907_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1907_run8.bind (run row17503Orientation.signs 8 0x64a997a893a891a8a94191a89183a94193a891a8))).map Grid.toRows)
private def box17503_13_gram1907_run16 : Option (Grid 11) := box17503_13_gram1907_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1907_run16_eq : (box17503_13_gram1907_run8.bind (run row17503Orientation.signs 8 0x64a997a893a891a8a94191a89183a94193a891a8)) = box17503_13_gram1907_run16 := by decide +kernel

private def box17503_13_gram1907_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1907_run16.bind (run row17503Orientation.signs 2 0x64a997a8))).map Grid.toRows)
private def box17503_13_gram1907_run24 : Option (Grid 11) := box17503_13_gram1907_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1907_run24_eq : (box17503_13_gram1907_run16.bind (run row17503Orientation.signs 2 0x64a997a8)) = box17503_13_gram1907_run24 := by decide +kernel

private theorem box17503_13_gram1907_run : box17503_13_gram1905_right.bind (run row17503Orientation.signs 26 0x64a997a893a891a8a94191a89183a94193a891a89183a941903193a891a8a941918354a193a891a851a8439851a484a1a381a941) = box17503_13_gram1907_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x64a997a893a891a8a94191a89183a94193a891a89183a941903193a891a8a941918354a193a891a851a8439851a484a1a381a941 box17503_13_gram1907_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x64a997a893a891a8a94191a89183a94193a891a89183a941903193a891a8a941918354a1 box17503_13_gram1907_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x64a997a893a891a8a94191a89183a94193a891a8 box17503_13_gram1907_run16_eq (box17503_13_gram1907_run24_eq)))

private def box17503_13_gram1907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1907_run24 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1907_left : Option (Grid 11) := box17503_13_gram1907_leftRows.map Grid.ofRows
private theorem box17503_13_gram1907_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1907_run24 0 0 8 10 (-20757655685272) false = box17503_13_gram1907_left := by decide +kernel

private def box17503_13_gram1907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1907_run24 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1907_right : Option (Grid 11) := box17503_13_gram1907_rightRows.map Grid.ofRows
private theorem box17503_13_gram1907_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1907_run24 0 0 8 10 (-20757655685272) true = box17503_13_gram1907_right := by decide +kernel

private def box17503_13_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1907_left.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251a941215097a895a893a853a891a851a870a850a8918384a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1908_run0 : Option (Grid 11) := box17503_13_gram1908_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1908_run0_eq : (box17503_13_gram1907_left.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251a941215097a895a893a853a891a851a870a850a8918384a140a1a381a081a941)) = box17503_13_gram1908_run0 := by decide +kernel

private def box17503_13_gram1908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1908_run0.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251a941215097a895a893a853a891a851a8))).map Grid.toRows)
private def box17503_13_gram1908_run8 : Option (Grid 11) := box17503_13_gram1908_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1908_run8_eq : (box17503_13_gram1908_run0.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251a941215097a895a893a853a891a851a8)) = box17503_13_gram1908_run8 := by decide +kernel

private def box17503_13_gram1908_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1908_run8.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251))).map Grid.toRows)
private def box17503_13_gram1908_run16 : Option (Grid 11) := box17503_13_gram1908_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1908_run16_eq : (box17503_13_gram1908_run8.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251)) = box17503_13_gram1908_run16 := by decide +kernel

private def box17503_13_gram1908_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1908_run16.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a8))).map Grid.toRows)
private def box17503_13_gram1908_run24 : Option (Grid 11) := box17503_13_gram1908_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1908_run24_eq : (box17503_13_gram1908_run16.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a8)) = box17503_13_gram1908_run24 := by decide +kernel

private def box17503_13_gram1908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1908_run24.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a87296))).map Grid.toRows)
private def box17503_13_gram1908_run32 : Option (Grid 11) := box17503_13_gram1908_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1908_run32_eq : (box17503_13_gram1908_run24.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a87296)) = box17503_13_gram1908_run32 := by decide +kernel

private def box17503_13_gram1908_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1908_run32.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_13_gram1908_run40 : Option (Grid 11) := box17503_13_gram1908_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1908_run40_eq : (box17503_13_gram1908_run32.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_13_gram1908_run40 := by decide +kernel

private theorem box17503_13_gram1908_run : box17503_13_gram1907_left.bind (run row17503Orientation.signs 42 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251a941215097a895a893a853a891a851a870a850a8918384a140a1a381a081a941) = box17503_13_gram1908_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251a941215097a895a893a853a891a851a870a850a8918384a140a1a381a081a941 box17503_13_gram1908_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251a941215097a895a893a853a891a851a8 box17503_13_gram1908_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251 box17503_13_gram1908_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a8 box17503_13_gram1908_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x43104098906292a1a271a251a941213091a87296 box17503_13_gram1908_run32_eq (box17503_13_gram1908_run40_eq)))))

def box17503_13_gram1908 : Tree 11 := .close 42 0x43104098906292a1a271a251a941213091a8729660729251a94195413240213097a891a872963254918354a192a14381a2514251a941215097a895a893a853a891a851a870a850a8918384a140a1a381a081a941
private theorem box17503_13_gram1908_checked : box17503_13_gram1908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1907_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1908_run (by decide +kernel)

private def box17503_13_gram1909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1907_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a893a853a891a851a870a850a843987296619487a184a192a1a3814381a081a251))).map Grid.toRows)
private def box17503_13_gram1909_run0 : Option (Grid 11) := box17503_13_gram1909_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1909_run0_eq : (box17503_13_gram1907_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a893a853a891a851a870a850a843987296619487a184a192a1a3814381a081a251)) = box17503_13_gram1909_run0 := by decide +kernel

private def box17503_13_gram1909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1909_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a893a853a891a851a870a850a843987296))).map Grid.toRows)
private def box17503_13_gram1909_run8 : Option (Grid 11) := box17503_13_gram1909_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1909_run8_eq : (box17503_13_gram1909_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a893a853a891a851a870a850a843987296)) = box17503_13_gram1909_run8 := by decide +kernel

private def box17503_13_gram1909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1909_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a8))).map Grid.toRows)
private def box17503_13_gram1909_run16 : Option (Grid 11) := box17503_13_gram1909_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1909_run16_eq : (box17503_13_gram1909_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a8)) = box17503_13_gram1909_run16 := by decide +kernel

private def box17503_13_gram1909_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1909_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183))).map Grid.toRows)
private def box17503_13_gram1909_run24 : Option (Grid 11) := box17503_13_gram1909_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1909_run24_eq : (box17503_13_gram1909_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183)) = box17503_13_gram1909_run24 := by decide +kernel

private def box17503_13_gram1909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1909_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251))).map Grid.toRows)
private def box17503_13_gram1909_run32 : Option (Grid 11) := box17503_13_gram1909_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1909_run32_eq : (box17503_13_gram1909_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251)) = box17503_13_gram1909_run32 := by decide +kernel

private def box17503_13_gram1909_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1909_run32.bind (run row17503Orientation.signs 7 0x905295a192a1a251a94121a0a290))).map Grid.toRows)
private def box17503_13_gram1909_run40 : Option (Grid 11) := box17503_13_gram1909_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1909_run40_eq : (box17503_13_gram1909_run32.bind (run row17503Orientation.signs 7 0x905295a192a1a251a94121a0a290)) = box17503_13_gram1909_run40 := by decide +kernel

private theorem box17503_13_gram1909_run : box17503_13_gram1907_right.bind (run row17503Orientation.signs 47 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a893a853a891a851a870a850a843987296619487a184a192a1a3814381a081a251) = box17503_13_gram1909_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a893a853a891a851a870a850a843987296619487a184a192a1a3814381a081a251 box17503_13_gram1909_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a893a853a891a851a870a850a843987296 box17503_13_gram1909_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a8 box17503_13_gram1909_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183 box17503_13_gram1909_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251 box17503_13_gram1909_run32_eq (box17503_13_gram1909_run40_eq)))))

def box17503_13_gram1909 : Tree 11 := .close 47 0x905295a192a1a251a94121a0a29095809180a25090a850a8a09890629251a9419231213095a891a8325460549183607295a154a165714251a941403175a893a853a891a851a870a850a843987296619487a184a192a1a3814381a081a251
private theorem box17503_13_gram1909_checked : box17503_13_gram1909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1907_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1909_run (by decide +kernel)

def box17503_13_gram1907 : Tree 11 := .split 26 0x64a997a893a891a8a94191a89183a94193a891a89183a941903193a891a8a941918354a193a891a851a8439851a484a1a381a941 8 10 (-20757655685272) box17503_13_gram1908 box17503_13_gram1909
private theorem box17503_13_gram1907_checked : box17503_13_gram1907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1905_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1907_run box17503_13_gram1907_left_eq box17503_13_gram1907_right_eq box17503_13_gram1908_checked box17503_13_gram1909_checked

def box17503_13_gram1905 : Tree 11 := .split 29 0x91a8918393a8a94191a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891839381a94151a89184918384a1a38193818031 1 10 (119780104881968) box17503_13_gram1906 box17503_13_gram1907
private theorem box17503_13_gram1905_checked : box17503_13_gram1905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1899_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1905_run box17503_13_gram1905_left_eq box17503_13_gram1905_right_eq box17503_13_gram1906_checked box17503_13_gram1907_checked

def box17503_13_gram1899 : Tree 11 := .split 7 0x87a187a5918375a151a4918484a1 1 8 (188213684013902) box17503_13_gram1900 box17503_13_gram1905
theorem box17503_13_gram1899_checked : box17503_13_gram1899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1891_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1899_run box17503_13_gram1899_left_eq box17503_13_gram1899_right_eq box17503_13_gram1900_checked box17503_13_gram1905_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
