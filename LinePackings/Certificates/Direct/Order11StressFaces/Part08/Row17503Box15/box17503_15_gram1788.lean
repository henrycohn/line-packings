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
private def box17503_15_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1787_left.bind (run row17503Orientation.signs 6 0x90319381a94175a891a887a1))).map Grid.toRows)
private def box17503_15_gram1788_run0 : Option (Grid 11) := box17503_15_gram1788_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1788_run0_eq : (box17503_15_gram1787_left.bind (run row17503Orientation.signs 6 0x90319381a94175a891a887a1)) = box17503_15_gram1788_run0 := by decide +kernel

private theorem box17503_15_gram1788_run : box17503_15_gram1787_left.bind (run row17503Orientation.signs 6 0x90319381a94175a891a887a1) = box17503_15_gram1788_run0 :=
  box17503_15_gram1788_run0_eq

private def box17503_15_gram1788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1788_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1788_left : Option (Grid 11) := box17503_15_gram1788_leftRows.map Grid.ofRows
private theorem box17503_15_gram1788_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1788_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1788_left := by decide +kernel

private def box17503_15_gram1788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1788_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1788_right : Option (Grid 11) := box17503_15_gram1788_rightRows.map Grid.ofRows
private theorem box17503_15_gram1788_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1788_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1788_right := by decide +kernel

private def box17503_15_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1788_left.bind (run row17503Orientation.signs 8 0x7451954354a1438153a851a87183a38193818031))).map Grid.toRows)
private def box17503_15_gram1789_run0 : Option (Grid 11) := box17503_15_gram1789_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1789_run0_eq : (box17503_15_gram1788_left.bind (run row17503Orientation.signs 8 0x7451954354a1438153a851a87183a38193818031)) = box17503_15_gram1789_run0 := by decide +kernel

private def box17503_15_gram1789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1789_run0.bind (run row17503Orientation.signs 2 0x74519543))).map Grid.toRows)
private def box17503_15_gram1789_run8 : Option (Grid 11) := box17503_15_gram1789_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1789_run8_eq : (box17503_15_gram1789_run0.bind (run row17503Orientation.signs 2 0x74519543)) = box17503_15_gram1789_run8 := by decide +kernel

private theorem box17503_15_gram1789_run : box17503_15_gram1788_left.bind (run row17503Orientation.signs 10 0x7451954354a1438153a851a87183a38193818031) = box17503_15_gram1789_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x7451954354a1438153a851a87183a38193818031 box17503_15_gram1789_run0_eq (box17503_15_gram1789_run8_eq)

private def box17503_15_gram1789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1789_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1789_left : Option (Grid 11) := box17503_15_gram1789_leftRows.map Grid.ofRows
private theorem box17503_15_gram1789_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1789_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1789_left := by decide +kernel

private def box17503_15_gram1789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1789_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1789_right : Option (Grid 11) := box17503_15_gram1789_rightRows.map Grid.ofRows
private theorem box17503_15_gram1789_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1789_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1789_right := by decide +kernel

private def box17503_15_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1789_left.bind (run row17503Orientation.signs 8 0xa285438182a087a384a1a381a081a251))).map Grid.toRows)
private def box17503_15_gram1790_run0 : Option (Grid 11) := box17503_15_gram1790_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1790_run0_eq : (box17503_15_gram1789_left.bind (run row17503Orientation.signs 8 0xa285438182a087a384a1a381a081a251)) = box17503_15_gram1790_run0 := by decide +kernel

private theorem box17503_15_gram1790_run : box17503_15_gram1789_left.bind (run row17503Orientation.signs 8 0xa285438182a087a384a1a381a081a251) = box17503_15_gram1790_run0 :=
  box17503_15_gram1790_run0_eq

private def box17503_15_gram1790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1790_run0 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1790_left : Option (Grid 11) := box17503_15_gram1790_leftRows.map Grid.ofRows
private theorem box17503_15_gram1790_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1790_run0 0 0 8 10 (-96727131219248) false = box17503_15_gram1790_left := by decide +kernel

private def box17503_15_gram1790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1790_run0 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1790_right : Option (Grid 11) := box17503_15_gram1790_rightRows.map Grid.ofRows
private theorem box17503_15_gram1790_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1790_run0 0 0 8 10 (-96727131219248) true = box17503_15_gram1790_right := by decide +kernel

private def box17503_15_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1790_left.bind (run row17503Orientation.signs 8 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a193814381425182a021a095a853a891a851a850a87183a94387a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram1791_run0 : Option (Grid 11) := box17503_15_gram1791_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1791_run0_eq : (box17503_15_gram1790_left.bind (run row17503Orientation.signs 8 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a193814381425182a021a095a853a891a851a850a87183a94387a184a1a381a081)) = box17503_15_gram1791_run0 := by decide +kernel

private def box17503_15_gram1791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1791_run0.bind (run row17503Orientation.signs 8 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a193814381425182a021a095a853a891a8))).map Grid.toRows)
private def box17503_15_gram1791_run8 : Option (Grid 11) := box17503_15_gram1791_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1791_run8_eq : (box17503_15_gram1791_run0.bind (run row17503Orientation.signs 8 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a193814381425182a021a095a853a891a8)) = box17503_15_gram1791_run8 := by decide +kernel

private def box17503_15_gram1791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1791_run8.bind (run row17503Orientation.signs 8 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a1))).map Grid.toRows)
private def box17503_15_gram1791_run16 : Option (Grid 11) := box17503_15_gram1791_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1791_run16_eq : (box17503_15_gram1791_run8.bind (run row17503Orientation.signs 8 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a1)) = box17503_15_gram1791_run16 := by decide +kernel

private def box17503_15_gram1791_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1791_run16.bind (run row17503Orientation.signs 8 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a0))).map Grid.toRows)
private def box17503_15_gram1791_run24 : Option (Grid 11) := box17503_15_gram1791_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1791_run24_eq : (box17503_15_gram1791_run16.bind (run row17503Orientation.signs 8 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a0)) = box17503_15_gram1791_run24 := by decide +kernel

private def box17503_15_gram1791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1791_run24.bind (run row17503Orientation.signs 8 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943))).map Grid.toRows)
private def box17503_15_gram1791_run32 : Option (Grid 11) := box17503_15_gram1791_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1791_run32_eq : (box17503_15_gram1791_run24.bind (run row17503Orientation.signs 8 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943)) = box17503_15_gram1791_run32 := by decide +kernel

private def box17503_15_gram1791_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1791_run32.bind (run row17503Orientation.signs 8 0x4210409821766194645390a265926372917297629052))).map Grid.toRows)
private def box17503_15_gram1791_run40 : Option (Grid 11) := box17503_15_gram1791_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1791_run40_eq : (box17503_15_gram1791_run32.bind (run row17503Orientation.signs 8 0x4210409821766194645390a265926372917297629052)) = box17503_15_gram1791_run40 := by decide +kernel

private def box17503_15_gram1791_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1791_run40.bind (run row17503Orientation.signs 3 0x421040982176))).map Grid.toRows)
private def box17503_15_gram1791_run48 : Option (Grid 11) := box17503_15_gram1791_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1791_run48_eq : (box17503_15_gram1791_run40.bind (run row17503Orientation.signs 3 0x421040982176)) = box17503_15_gram1791_run48 := by decide +kernel

private theorem box17503_15_gram1791_run : box17503_15_gram1790_left.bind (run row17503Orientation.signs 51 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a193814381425182a021a095a853a891a851a850a87183a94387a184a1a381a081) = box17503_15_gram1791_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a193814381425182a021a095a853a891a851a850a87183a94387a184a1a381a081 box17503_15_gram1791_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a193814381425182a021a095a853a891a8 box17503_15_gram1791_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a1 box17503_15_gram1791_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a0 box17503_15_gram1791_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943 box17503_15_gram1791_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x4210409821766194645390a265926372917297629052 box17503_15_gram1791_run40_eq (box17503_15_gram1791_run48_eq))))))

def box17503_15_gram1791 : Tree 11 := .close 51 0x4210409821766194645390a26592637291729762905297a192a142a17251729692767183a943976297a187a175a192a17251325121a061203210a2857183605287a175a154a193814381425182a021a095a853a891a851a850a87183a94387a184a1a381a081
private theorem box17503_15_gram1791_checked : box17503_15_gram1791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1790_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1791_run (by decide +kernel)

private def box17503_15_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1790_right.bind (run row17503Orientation.signs 8 0x908490a2a941849091804098a28590a2905292a1a25182a021a095a851a850a8a28591849084a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram1792_run0 : Option (Grid 11) := box17503_15_gram1792_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1792_run0_eq : (box17503_15_gram1790_right.bind (run row17503Orientation.signs 8 0x908490a2a941849091804098a28590a2905292a1a25182a021a095a851a850a8a28591849084a94384a140a1a381a08182a0)) = box17503_15_gram1792_run0 := by decide +kernel

private def box17503_15_gram1792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1792_run0.bind (run row17503Orientation.signs 8 0x908490a2a941849091804098a28590a2905292a1a25182a021a095a851a850a8a285))).map Grid.toRows)
private def box17503_15_gram1792_run8 : Option (Grid 11) := box17503_15_gram1792_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1792_run8_eq : (box17503_15_gram1792_run0.bind (run row17503Orientation.signs 8 0x908490a2a941849091804098a28590a2905292a1a25182a021a095a851a850a8a285)) = box17503_15_gram1792_run8 := by decide +kernel

private def box17503_15_gram1792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1792_run8.bind (run row17503Orientation.signs 8 0x908490a2a941849091804098a28590a29052))).map Grid.toRows)
private def box17503_15_gram1792_run16 : Option (Grid 11) := box17503_15_gram1792_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1792_run16_eq : (box17503_15_gram1792_run8.bind (run row17503Orientation.signs 8 0x908490a2a941849091804098a28590a29052)) = box17503_15_gram1792_run16 := by decide +kernel

private def box17503_15_gram1792_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1792_run16.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_15_gram1792_run24 : Option (Grid 11) := box17503_15_gram1792_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1792_run24_eq : (box17503_15_gram1792_run16.bind (run row17503Orientation.signs 1 0x9084)) = box17503_15_gram1792_run24 := by decide +kernel

private theorem box17503_15_gram1792_run : box17503_15_gram1790_right.bind (run row17503Orientation.signs 25 0x908490a2a941849091804098a28590a2905292a1a25182a021a095a851a850a8a28591849084a94384a140a1a381a08182a0) = box17503_15_gram1792_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x908490a2a941849091804098a28590a2905292a1a25182a021a095a851a850a8a28591849084a94384a140a1a381a08182a0 box17503_15_gram1792_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x908490a2a941849091804098a28590a2905292a1a25182a021a095a851a850a8a285 box17503_15_gram1792_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x908490a2a941849091804098a28590a29052 box17503_15_gram1792_run16_eq (box17503_15_gram1792_run24_eq)))

def box17503_15_gram1792 : Tree 11 := .close 25 0x908490a2a941849091804098a28590a2905292a1a25182a021a095a851a850a8a28591849084a94384a140a1a381a08182a0
private theorem box17503_15_gram1792_checked : box17503_15_gram1792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1790_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1792_run (by decide +kernel)

def box17503_15_gram1790 : Tree 11 := .split 8 0xa285438182a087a384a1a381a081a251 8 10 (-96727131219248) box17503_15_gram1791 box17503_15_gram1792
private theorem box17503_15_gram1790_checked : box17503_15_gram1790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1789_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1790_run box17503_15_gram1790_left_eq box17503_15_gram1790_right_eq box17503_15_gram1791_checked box17503_15_gram1792_checked

private def box17503_15_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1789_right.bind (run row17503Orientation.signs 8 0x87a5605275a14381a25151a850a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_15_gram1793_run0 : Option (Grid 11) := box17503_15_gram1793_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1793_run0_eq : (box17503_15_gram1789_right.bind (run row17503Orientation.signs 8 0x87a5605275a14381a25151a850a891a4718387a184a1a081)) = box17503_15_gram1793_run0 := by decide +kernel

private def box17503_15_gram1793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1793_run0.bind (run row17503Orientation.signs 4 0x87a5605275a14381))).map Grid.toRows)
private def box17503_15_gram1793_run8 : Option (Grid 11) := box17503_15_gram1793_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1793_run8_eq : (box17503_15_gram1793_run0.bind (run row17503Orientation.signs 4 0x87a5605275a14381)) = box17503_15_gram1793_run8 := by decide +kernel

private theorem box17503_15_gram1793_run : box17503_15_gram1789_right.bind (run row17503Orientation.signs 12 0x87a5605275a14381a25151a850a891a4718387a184a1a081) = box17503_15_gram1793_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x87a5605275a14381a25151a850a891a4718387a184a1a081 box17503_15_gram1793_run0_eq (box17503_15_gram1793_run8_eq)

private def box17503_15_gram1793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1793_run8 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1793_left : Option (Grid 11) := box17503_15_gram1793_leftRows.map Grid.ofRows
private theorem box17503_15_gram1793_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1793_run8 0 0 8 10 (-96727131219248) false = box17503_15_gram1793_left := by decide +kernel

private def box17503_15_gram1793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1793_run8 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1793_right : Option (Grid 11) := box17503_15_gram1793_rightRows.map Grid.ofRows
private theorem box17503_15_gram1793_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1793_run8 0 0 8 10 (-96727131219248) true = box17503_15_gram1793_right := by decide +kernel

private def box17503_15_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1793_left.bind (run row17503Orientation.signs 8 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0648064a953a891a851a850a886a77183a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1794_run0 : Option (Grid 11) := box17503_15_gram1794_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1794_run0_eq : (box17503_15_gram1793_left.bind (run row17503Orientation.signs 8 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0648064a953a891a851a850a886a77183a94387a184a140a1a381a081a25121a0)) = box17503_15_gram1794_run0 := by decide +kernel

private def box17503_15_gram1794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1794_run0.bind (run row17503Orientation.signs 8 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0648064a953a891a851a850a886a77183))).map Grid.toRows)
private def box17503_15_gram1794_run8 : Option (Grid 11) := box17503_15_gram1794_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1794_run8_eq : (box17503_15_gram1794_run0.bind (run row17503Orientation.signs 8 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0648064a953a891a851a850a886a77183)) = box17503_15_gram1794_run8 := by decide +kernel

private def box17503_15_gram1794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1794_run8.bind (run row17503Orientation.signs 8 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0))).map Grid.toRows)
private def box17503_15_gram1794_run16 : Option (Grid 11) := box17503_15_gram1794_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1794_run16_eq : (box17503_15_gram1794_run8.bind (run row17503Orientation.signs 8 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0)) = box17503_15_gram1794_run16 := by decide +kernel

private def box17503_15_gram1794_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1794_run16.bind (run row17503Orientation.signs 8 0x5120217661947183615287a16571725164802130))).map Grid.toRows)
private def box17503_15_gram1794_run24 : Option (Grid 11) := box17503_15_gram1794_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1794_run24_eq : (box17503_15_gram1794_run16.bind (run row17503Orientation.signs 8 0x5120217661947183615287a16571725164802130)) = box17503_15_gram1794_run24 := by decide +kernel

private def box17503_15_gram1794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1794_run24.bind (run row17503Orientation.signs 2 0x51202176))).map Grid.toRows)
private def box17503_15_gram1794_run32 : Option (Grid 11) := box17503_15_gram1794_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1794_run32_eq : (box17503_15_gram1794_run24.bind (run row17503Orientation.signs 2 0x51202176)) = box17503_15_gram1794_run32 := by decide +kernel

private theorem box17503_15_gram1794_run : box17503_15_gram1793_left.bind (run row17503Orientation.signs 34 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0648064a953a891a851a850a886a77183a94387a184a140a1a381a081a25121a0) = box17503_15_gram1794_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0648064a953a891a851a850a886a77183a94387a184a140a1a381a081a25121a0 box17503_15_gram1794_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0648064a953a891a851a850a886a77183 box17503_15_gram1794_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0 box17503_15_gram1794_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x5120217661947183615287a16571725164802130 box17503_15_gram1794_run24_eq (box17503_15_gram1794_run32_eq))))

def box17503_15_gram1794 : Tree 11 := .close 34 0x5120217661947183615287a165717251648021306120321087a56194605275a1325121a0648064a953a891a851a850a886a77183a94387a184a140a1a381a081a25121a0
private theorem box17503_15_gram1794_checked : box17503_15_gram1794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1793_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1794_run (by decide +kernel)

private def box17503_15_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1793_right.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a14381908182a093a853a891a851a850a886a7a28587a3a94384a140a1a381a081425182a0))).map Grid.toRows)
private def box17503_15_gram1795_run0 : Option (Grid 11) := box17503_15_gram1795_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1795_run0_eq : (box17503_15_gram1793_right.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a14381908182a093a853a891a851a850a886a7a28587a3a94384a140a1a381a081425182a0)) = box17503_15_gram1795_run0 := by decide +kernel

private def box17503_15_gram1795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1795_run0.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a14381908182a093a853a891a851a850a886a7a285))).map Grid.toRows)
private def box17503_15_gram1795_run8 : Option (Grid 11) := box17503_15_gram1795_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1795_run8_eq : (box17503_15_gram1795_run0.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a14381908182a093a853a891a851a850a886a7a285)) = box17503_15_gram1795_run8 := by decide +kernel

private def box17503_15_gram1795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1795_run8.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a143819081))).map Grid.toRows)
private def box17503_15_gram1795_run16 : Option (Grid 11) := box17503_15_gram1795_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1795_run16_eq : (box17503_15_gram1795_run8.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a143819081)) = box17503_15_gram1795_run16 := by decide +kernel

private def box17503_15_gram1795_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1795_run16.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8))).map Grid.toRows)
private def box17503_15_gram1795_run24 : Option (Grid 11) := box17503_15_gram1795_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1795_run24_eq : (box17503_15_gram1795_run16.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8)) = box17503_15_gram1795_run24 := by decide +kernel

private def box17503_15_gram1795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1795_run24.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183))).map Grid.toRows)
private def box17503_15_gram1795_run32 : Option (Grid 11) := box17503_15_gram1795_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1795_run32_eq : (box17503_15_gram1795_run24.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183)) = box17503_15_gram1795_run32 := by decide +kernel

private def box17503_15_gram1795_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1795_run32.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a9439052))).map Grid.toRows)
private def box17503_15_gram1795_run40 : Option (Grid 11) := box17503_15_gram1795_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1795_run40_eq : (box17503_15_gram1795_run32.bind (run row17503Orientation.signs 8 0x31202176619432544293725164809180324064a94276a9439052)) = box17503_15_gram1795_run40 := by decide +kernel

private def box17503_15_gram1795_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1795_run40.bind (run row17503Orientation.signs 5 0x31202176619432544293))).map Grid.toRows)
private def box17503_15_gram1795_run48 : Option (Grid 11) := box17503_15_gram1795_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1795_run48_eq : (box17503_15_gram1795_run40.bind (run row17503Orientation.signs 5 0x31202176619432544293)) = box17503_15_gram1795_run48 := by decide +kernel

private theorem box17503_15_gram1795_run : box17503_15_gram1793_right.bind (run row17503Orientation.signs 53 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a14381908182a093a853a891a851a850a886a7a28587a3a94384a140a1a381a081425182a0) = box17503_15_gram1795_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a14381908182a093a853a891a851a850a886a7a28587a3a94384a140a1a381a081425182a0 box17503_15_gram1795_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a14381908182a093a853a891a851a850a886a7a285 box17503_15_gram1795_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a143819081 box17503_15_gram1795_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8 box17503_15_gram1795_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183 box17503_15_gram1795_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x31202176619432544293725164809180324064a94276a9439052 box17503_15_gram1795_run40_eq (box17503_15_gram1795_run48_eq))))))

def box17503_15_gram1795 : Tree 11 := .close 53 0x31202176619432544293725164809180324064a94276a943905275a17251612064a995a893a872967183a94387a175a174a192a1978121a093a8a2857183a943605287a154a14381908182a093a853a891a851a850a886a7a28587a3a94384a140a1a381a081425182a0
private theorem box17503_15_gram1795_checked : box17503_15_gram1795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1793_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1795_run (by decide +kernel)

def box17503_15_gram1793 : Tree 11 := .split 12 0x87a5605275a14381a25151a850a891a4718387a184a1a081 8 10 (-96727131219248) box17503_15_gram1794 box17503_15_gram1795
private theorem box17503_15_gram1793_checked : box17503_15_gram1793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1789_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1793_run box17503_15_gram1793_left_eq box17503_15_gram1793_right_eq box17503_15_gram1794_checked box17503_15_gram1795_checked

def box17503_15_gram1789 : Tree 11 := .split 10 0x7451954354a1438153a851a87183a38193818031 1 10 (133563052548788) box17503_15_gram1790 box17503_15_gram1793
private theorem box17503_15_gram1789_checked : box17503_15_gram1789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1788_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1789_run box17503_15_gram1789_left_eq box17503_15_gram1789_right_eq box17503_15_gram1790_checked box17503_15_gram1793_checked

private def box17503_15_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1788_right.bind (run row17503Orientation.signs 8 0x954354a1938153a891a851a887a1a3814381908184318031))).map Grid.toRows)
private def box17503_15_gram1796_run0 : Option (Grid 11) := box17503_15_gram1796_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1796_run0_eq : (box17503_15_gram1788_right.bind (run row17503Orientation.signs 8 0x954354a1938153a891a851a887a1a3814381908184318031)) = box17503_15_gram1796_run0 := by decide +kernel

private def box17503_15_gram1796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1796_run0.bind (run row17503Orientation.signs 4 0x954354a1938153a8))).map Grid.toRows)
private def box17503_15_gram1796_run8 : Option (Grid 11) := box17503_15_gram1796_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1796_run8_eq : (box17503_15_gram1796_run0.bind (run row17503Orientation.signs 4 0x954354a1938153a8)) = box17503_15_gram1796_run8 := by decide +kernel

private theorem box17503_15_gram1796_run : box17503_15_gram1788_right.bind (run row17503Orientation.signs 12 0x954354a1938153a891a851a887a1a3814381908184318031) = box17503_15_gram1796_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954354a1938153a891a851a887a1a3814381908184318031 box17503_15_gram1796_run0_eq (box17503_15_gram1796_run8_eq)

private def box17503_15_gram1796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1796_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1796_left : Option (Grid 11) := box17503_15_gram1796_leftRows.map Grid.ofRows
private theorem box17503_15_gram1796_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1796_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1796_left := by decide +kernel

private def box17503_15_gram1796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1796_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1796_right : Option (Grid 11) := box17503_15_gram1796_rightRows.map Grid.ofRows
private theorem box17503_15_gram1796_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1796_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1796_right := by decide +kernel

private def box17503_15_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1796_left.bind (run row17503Orientation.signs 5 0x4081a25151a884a1a031))).map Grid.toRows)
private def box17503_15_gram1797_run0 : Option (Grid 11) := box17503_15_gram1797_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1797_run0_eq : (box17503_15_gram1796_left.bind (run row17503Orientation.signs 5 0x4081a25151a884a1a031)) = box17503_15_gram1797_run0 := by decide +kernel

private theorem box17503_15_gram1797_run : box17503_15_gram1796_left.bind (run row17503Orientation.signs 5 0x4081a25151a884a1a031) = box17503_15_gram1797_run0 :=
  box17503_15_gram1797_run0_eq

private def box17503_15_gram1797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1797_run0 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1797_left : Option (Grid 11) := box17503_15_gram1797_leftRows.map Grid.ofRows
private theorem box17503_15_gram1797_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1797_run0 0 0 8 10 (-96727131219248) false = box17503_15_gram1797_left := by decide +kernel

private def box17503_15_gram1797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1797_run0 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1797_right : Option (Grid 11) := box17503_15_gram1797_rightRows.map Grid.ofRows
private theorem box17503_15_gram1797_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1797_run0 0 0 8 10 (-96727131219248) true = box17503_15_gram1797_right := by decide +kernel

private def box17503_15_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1797_left.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043435164a987a575a154a1a94153a891a861a851a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1798_run0 : Option (Grid 11) := box17503_15_gram1798_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1798_run0_eq : (box17503_15_gram1797_left.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043435164a987a575a154a1a94153a891a861a851a8718387a184a140a1a381a081)) = box17503_15_gram1798_run0 := by decide +kernel

private def box17503_15_gram1798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1798_run0.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043435164a987a575a154a1a94153a891a8))).map Grid.toRows)
private def box17503_15_gram1798_run8 : Option (Grid 11) := box17503_15_gram1798_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1798_run8_eq : (box17503_15_gram1798_run0.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043435164a987a575a154a1a94153a891a8)) = box17503_15_gram1798_run8 := by decide +kernel

private def box17503_15_gram1798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1798_run8.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043))).map Grid.toRows)
private def box17503_15_gram1798_run16 : Option (Grid 11) := box17503_15_gram1798_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1798_run16_eq : (box17503_15_gram1798_run8.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043)) = box17503_15_gram1798_run16 := by decide +kernel

private def box17503_15_gram1798_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1798_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480))).map Grid.toRows)
private def box17503_15_gram1798_run24 : Option (Grid 11) := box17503_15_gram1798_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1798_run24_eq : (box17503_15_gram1798_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480)) = box17503_15_gram1798_run24 := by decide +kernel

private def box17503_15_gram1798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1798_run24.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571869064808630612063106194608490626052))).map Grid.toRows)
private def box17503_15_gram1798_run32 : Option (Grid 11) := box17503_15_gram1798_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1798_run32_eq : (box17503_15_gram1798_run24.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571869064808630612063106194608490626052)) = box17503_15_gram1798_run32 := by decide +kernel

private def box17503_15_gram1798_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1798_run32.bind (run row17503Orientation.signs 8 0x86308610631061946084605265718690))).map Grid.toRows)
private def box17503_15_gram1798_run40 : Option (Grid 11) := box17503_15_gram1798_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1798_run40_eq : (box17503_15_gram1798_run32.bind (run row17503Orientation.signs 8 0x86308610631061946084605265718690)) = box17503_15_gram1798_run40 := by decide +kernel

private theorem box17503_15_gram1798_run : box17503_15_gram1797_left.bind (run row17503Orientation.signs 48 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043435164a987a575a154a1a94153a891a861a851a8718387a184a140a1a381a081) = box17503_15_gram1798_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043435164a987a575a154a1a94153a891a861a851a8718387a184a140a1a381a081 box17503_15_gram1798_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043435164a987a575a154a1a94153a891a8 box17503_15_gram1798_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043 box17503_15_gram1798_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480 box17503_15_gram1798_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x8630861063106194608460526571869064808630612063106194608490626052 box17503_15_gram1798_run32_eq (box17503_15_gram1798_run40_eq)))))

def box17503_15_gram1798 : Tree 11 := .close 48 0x863086106310619460846052657186906480863061206310619460849062605286716571648061206194605265716480605275a1867165712150619471835043435164a987a575a154a1a94153a891a861a851a8718387a184a140a1a381a081
private theorem box17503_15_gram1798_checked : box17503_15_gram1798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1797_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1798_run (by decide +kernel)

private def box17503_15_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1797_right.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a132512130321071836052325121a064a995a8504354a14381a251a94121a053a891a851a884a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1799_run0 : Option (Grid 11) := box17503_15_gram1799_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1799_run0_eq : (box17503_15_gram1797_right.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a132512130321071836052325121a064a995a8504354a14381a251a94121a053a891a851a884a140a1a381a081)) = box17503_15_gram1799_run0 := by decide +kernel

private def box17503_15_gram1799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1799_run0.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a132512130321071836052325121a064a995a8504354a14381a251a941))).map Grid.toRows)
private def box17503_15_gram1799_run8 : Option (Grid 11) := box17503_15_gram1799_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1799_run8_eq : (box17503_15_gram1799_run0.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a132512130321071836052325121a064a995a8504354a14381a251a941)) = box17503_15_gram1799_run8 := by decide +kernel

private def box17503_15_gram1799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1799_run8.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a1325121303210718360523251))).map Grid.toRows)
private def box17503_15_gram1799_run16 : Option (Grid 11) := box17503_15_gram1799_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1799_run16_eq : (box17503_15_gram1799_run8.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a1325121303210718360523251)) = box17503_15_gram1799_run16 := by decide +kernel

private def box17503_15_gram1799_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1799_run16.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a2513251502121303210))).map Grid.toRows)
private def box17503_15_gram1799_run24 : Option (Grid 11) := box17503_15_gram1799_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1799_run24_eq : (box17503_15_gram1799_run16.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a2513251502121303210)) = box17503_15_gram1799_run24 := by decide +kernel

private def box17503_15_gram1799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1799_run24.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a25132515021918021303210))).map Grid.toRows)
private def box17503_15_gram1799_run32 : Option (Grid 11) := box17503_15_gram1799_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1799_run32_eq : (box17503_15_gram1799_run24.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a25132515021918021303210)) = box17503_15_gram1799_run32 := by decide +kernel

private def box17503_15_gram1799_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1799_run32.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a5619465929052))).map Grid.toRows)
private def box17503_15_gram1799_run40 : Option (Grid 11) := box17503_15_gram1799_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1799_run40_eq : (box17503_15_gram1799_run32.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521918021306120321087a5619465929052)) = box17503_15_gram1799_run40 := by decide +kernel

private def box17503_15_gram1799_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1799_run40.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521))).map Grid.toRows)
private def box17503_15_gram1799_run48 : Option (Grid 11) := box17503_15_gram1799_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1799_run48_eq : (box17503_15_gram1799_run40.bind (run row17503Orientation.signs 8 0x31202176619471836451725132516521)) = box17503_15_gram1799_run48 := by decide +kernel

private theorem box17503_15_gram1799_run : box17503_15_gram1797_right.bind (run row17503Orientation.signs 56 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a132512130321071836052325121a064a995a8504354a14381a251a94121a053a891a851a884a140a1a381a081) = box17503_15_gram1799_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a132512130321071836052325121a064a995a8504354a14381a251a94121a053a891a851a884a140a1a381a081 box17503_15_gram1799_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a132512130321071836052325121a064a995a8504354a14381a251a941 box17503_15_gram1799_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a1325121303210718360523251 box17503_15_gram1799_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a2513251502121303210 box17503_15_gram1799_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a25132515021918021303210 box17503_15_gram1799_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x31202176619471836451725132516521918021306120321087a5619465929052 box17503_15_gram1799_run40_eq (box17503_15_gram1799_run48_eq))))))

def box17503_15_gram1799 : Tree 11 := .close 56 0x31202176619471836451725132516521918021306120321087a561946592905275a192a1a251325150219180213032107183905292a1a251325150212130321087a575a132512130321071836052325121a064a995a8504354a14381a251a94121a053a891a851a884a140a1a381a081
private theorem box17503_15_gram1799_checked : box17503_15_gram1799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1797_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1799_run (by decide +kernel)

def box17503_15_gram1797 : Tree 11 := .split 5 0x4081a25151a884a1a031 8 10 (-96727131219248) box17503_15_gram1798 box17503_15_gram1799
private theorem box17503_15_gram1797_checked : box17503_15_gram1797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1796_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1797_run box17503_15_gram1797_left_eq box17503_15_gram1797_right_eq box17503_15_gram1798_checked box17503_15_gram1799_checked

private def box17503_15_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1796_right.bind (run row17503Orientation.signs 8 0x619475a154a164a95198a94195a891a891a4718387a1a941a031))).map Grid.toRows)
private def box17503_15_gram1800_run0 : Option (Grid 11) := box17503_15_gram1800_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1800_run0_eq : (box17503_15_gram1796_right.bind (run row17503Orientation.signs 8 0x619475a154a164a95198a94195a891a891a4718387a1a941a031)) = box17503_15_gram1800_run0 := by decide +kernel

private def box17503_15_gram1800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1800_run0.bind (run row17503Orientation.signs 5 0x619475a154a164a95198))).map Grid.toRows)
private def box17503_15_gram1800_run8 : Option (Grid 11) := box17503_15_gram1800_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1800_run8_eq : (box17503_15_gram1800_run0.bind (run row17503Orientation.signs 5 0x619475a154a164a95198)) = box17503_15_gram1800_run8 := by decide +kernel

private theorem box17503_15_gram1800_run : box17503_15_gram1796_right.bind (run row17503Orientation.signs 13 0x619475a154a164a95198a94195a891a891a4718387a1a941a031) = box17503_15_gram1800_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x619475a154a164a95198a94195a891a891a4718387a1a941a031 box17503_15_gram1800_run0_eq (box17503_15_gram1800_run8_eq)

private def box17503_15_gram1800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1800_run8 0 0 8 10 (-96727131219248) false).map Grid.toRows)
private def box17503_15_gram1800_left : Option (Grid 11) := box17503_15_gram1800_leftRows.map Grid.ofRows
private theorem box17503_15_gram1800_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1800_run8 0 0 8 10 (-96727131219248) false = box17503_15_gram1800_left := by decide +kernel

private def box17503_15_gram1800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1800_run8 0 0 8 10 (-96727131219248) true).map Grid.toRows)
private def box17503_15_gram1800_right : Option (Grid 11) := box17503_15_gram1800_rightRows.map Grid.ofRows
private theorem box17503_15_gram1800_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1800_run8 0 0 8 10 (-96727131219248) true = box17503_15_gram1800_right := by decide +kernel

private def box17503_15_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1800_left.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1938165714351a941503195a853a891a861a851a886a787a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1801_run0 : Option (Grid 11) := box17503_15_gram1801_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1801_run0_eq : (box17503_15_gram1800_left.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1938165714351a941503195a853a891a861a851a886a787a184a140a1a381a081)) = box17503_15_gram1801_run0 := by decide +kernel

private def box17503_15_gram1801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1801_run0.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1938165714351a941503195a853a891a8))).map Grid.toRows)
private def box17503_15_gram1801_run8 : Option (Grid 11) := box17503_15_gram1801_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1801_run8_eq : (box17503_15_gram1801_run0.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1938165714351a941503195a853a891a8)) = box17503_15_gram1801_run8 := by decide +kernel

private def box17503_15_gram1801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1801_run8.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1))).map Grid.toRows)
private def box17503_15_gram1801_run16 : Option (Grid 11) := box17503_15_gram1801_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1801_run16_eq : (box17503_15_gram1801_run8.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1)) = box17503_15_gram1801_run16 := by decide +kernel

private def box17503_15_gram1801_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1801_run16.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480))).map Grid.toRows)
private def box17503_15_gram1801_run24 : Option (Grid 11) := box17503_15_gram1801_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1801_run24_eq : (box17503_15_gram1801_run16.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480)) = box17503_15_gram1801_run24 := by decide +kernel

private def box17503_15_gram1801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1801_run24.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a25164802130829532956194608450436052))).map Grid.toRows)
private def box17503_15_gram1801_run32 : Option (Grid 11) := box17503_15_gram1801_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1801_run32_eq : (box17503_15_gram1801_run24.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a25164802130829532956194608450436052)) = box17503_15_gram1801_run32 := by decide +kernel

private def box17503_15_gram1801_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1801_run32.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a251))).map Grid.toRows)
private def box17503_15_gram1801_run40 : Option (Grid 11) := box17503_15_gram1801_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1801_run40_eq : (box17503_15_gram1801_run32.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a251)) = box17503_15_gram1801_run40 := by decide +kernel

private def box17503_15_gram1801_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1801_run40.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285))).map Grid.toRows)
private def box17503_15_gram1801_run48 : Option (Grid 11) := box17503_15_gram1801_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1801_run48_eq : (box17503_15_gram1801_run40.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690824021306120321032a842968295a285)) = box17503_15_gram1801_run48 := by decide +kernel

private def box17503_15_gram1801_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1801_run48.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690))).map Grid.toRows)
private def box17503_15_gram1801_run56 : Option (Grid 11) := box17503_15_gram1801_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1801_run56_eq : (box17503_15_gram1801_run48.bind (run row17503Orientation.signs 8 0x60525042608165715061862165218690)) = box17503_15_gram1801_run56 := by decide +kernel

private theorem box17503_15_gram1801_run : box17503_15_gram1800_left.bind (run row17503Orientation.signs 64 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1938165714351a941503195a853a891a861a851a886a787a184a140a1a381a081) = box17503_15_gram1801_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1938165714351a941503195a853a891a861a851a886a787a184a140a1a381a081 box17503_15_gram1801_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1938165714351a941503195a853a891a8 box17503_15_gram1801_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1 box17503_15_gram1801_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480 box17503_15_gram1801_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a25164802130829532956194608450436052 box17503_15_gram1801_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a251 box17503_15_gram1801_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x60525042608165715061862165218690824021306120321032a842968295a285 box17503_15_gram1801_run48_eq (box17503_15_gram1801_run56_eq)))))))

def box17503_15_gram1801 : Tree 11 := .close 64 0x60525042608165715061862165218690824021306120321032a842968295a285619460849062605292a186716571a2516480213082953295619460845043605275a154a192a165714351a25142516480215095a893a8519861945043605254a1938165714351a941503195a853a891a861a851a886a787a184a140a1a381a081
private theorem box17503_15_gram1801_checked : box17503_15_gram1801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1800_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1801_run (by decide +kernel)

private def box17503_15_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1800_right.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a85198829592a1a251a941215095a853a891a851a850a886a7504340a1a381a081))).map Grid.toRows)
private def box17503_15_gram1802_run0 : Option (Grid 11) := box17503_15_gram1802_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1802_run0_eq : (box17503_15_gram1800_right.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a85198829592a1a251a941215095a853a891a851a850a886a7504340a1a381a081)) = box17503_15_gram1802_run0 := by decide +kernel

private def box17503_15_gram1802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1802_run0.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a85198829592a1a251a941215095a853a8))).map Grid.toRows)
private def box17503_15_gram1802_run8 : Option (Grid 11) := box17503_15_gram1802_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1802_run8_eq : (box17503_15_gram1802_run0.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a85198829592a1a251a941215095a853a8)) = box17503_15_gram1802_run8 := by decide +kernel

private def box17503_15_gram1802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1802_run8.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a8))).map Grid.toRows)
private def box17503_15_gram1802_run16 : Option (Grid 11) := box17503_15_gram1802_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1802_run16_eq : (box17503_15_gram1802_run8.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a8)) = box17503_15_gram1802_run16 := by decide +kernel

private def box17503_15_gram1802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1802_run16.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285))).map Grid.toRows)
private def box17503_15_gram1802_run24 : Option (Grid 11) := box17503_15_gram1802_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1802_run24_eq : (box17503_15_gram1802_run16.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285)) = box17503_15_gram1802_run24 := by decide +kernel

private def box17503_15_gram1802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1802_run24.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295))).map Grid.toRows)
private def box17503_15_gram1802_run32 : Option (Grid 11) := box17503_15_gram1802_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1802_run32_eq : (box17503_15_gram1802_run24.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295)) = box17503_15_gram1802_run32 := by decide +kernel

private def box17503_15_gram1802_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1802_run32.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5))).map Grid.toRows)
private def box17503_15_gram1802_run40 : Option (Grid 11) := box17503_15_gram1802_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1802_run40_eq : (box17503_15_gram1802_run32.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5)) = box17503_15_gram1802_run40 := by decide +kernel

private def box17503_15_gram1802_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1802_run40.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120))).map Grid.toRows)
private def box17503_15_gram1802_run48 : Option (Grid 11) := box17503_15_gram1802_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1802_run48_eq : (box17503_15_gram1802_run40.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a2717261a251725132518231652121306120)) = box17503_15_gram1802_run48 := by decide +kernel

private def box17503_15_gram1802_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1802_run48.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a271))).map Grid.toRows)
private def box17503_15_gram1802_run56 : Option (Grid 11) := box17503_15_gram1802_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1802_run56_eq : (box17503_15_gram1802_run48.bind (run row17503Orientation.signs 8 0x321032a8217661946453637261526571a271)) = box17503_15_gram1802_run56 := by decide +kernel

private def box17503_15_gram1802_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1802_run56.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_15_gram1802_run64 : Option (Grid 11) := box17503_15_gram1802_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1802_run64_eq : (box17503_15_gram1802_run56.bind (run row17503Orientation.signs 1 0x3210)) = box17503_15_gram1802_run64 := by decide +kernel

private theorem box17503_15_gram1802_run : box17503_15_gram1800_right.bind (run row17503Orientation.signs 65 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a85198829592a1a251a941215095a853a891a851a850a886a7504340a1a381a081) = box17503_15_gram1802_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a85198829592a1a251a941215095a853a891a851a850a886a7504340a1a381a081 box17503_15_gram1802_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a85198829592a1a251a941215095a853a8 box17503_15_gram1802_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a8 box17503_15_gram1802_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285 box17503_15_gram1802_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295 box17503_15_gram1802_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5 box17503_15_gram1802_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a8217661946453637261526571a2717261a251725132518231652121306120 box17503_15_gram1802_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a8217661946453637261526571a271 box17503_15_gram1802_run56_eq (box17503_15_gram1802_run64_eq))))))))

def box17503_15_gram1802 : Tree 11 := .close 65 0x321032a8217661946453637261526571a2717261a251725132518231652121306120321032a882a5a2512130321032a882a5a2856052a2512130321032a882a58295a28592a14351a25121a065988295a285619475a154a192a1a25121a064a995a85198829592a1a251a941215095a853a891a851a850a886a7504340a1a381a081
private theorem box17503_15_gram1802_checked : box17503_15_gram1802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1800_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1802_run (by decide +kernel)

def box17503_15_gram1800 : Tree 11 := .split 13 0x619475a154a164a95198a94195a891a891a4718387a1a941a031 8 10 (-96727131219248) box17503_15_gram1801 box17503_15_gram1802
private theorem box17503_15_gram1800_checked : box17503_15_gram1800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1796_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1800_run box17503_15_gram1800_left_eq box17503_15_gram1800_right_eq box17503_15_gram1801_checked box17503_15_gram1802_checked

def box17503_15_gram1796 : Tree 11 := .split 12 0x954354a1938153a891a851a887a1a3814381908184318031 1 10 (133563052548788) box17503_15_gram1797 box17503_15_gram1800
private theorem box17503_15_gram1796_checked : box17503_15_gram1796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1788_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1796_run box17503_15_gram1796_left_eq box17503_15_gram1796_right_eq box17503_15_gram1797_checked box17503_15_gram1800_checked

def box17503_15_gram1788 : Tree 11 := .split 6 0x90319381a94175a891a887a1 1 8 (165292165390749) box17503_15_gram1789 box17503_15_gram1796
theorem box17503_15_gram1788_checked : box17503_15_gram1788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1787_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1788_run box17503_15_gram1788_left_eq box17503_15_gram1788_right_eq box17503_15_gram1789_checked box17503_15_gram1796_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
