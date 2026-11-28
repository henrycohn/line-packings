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
private def box17503_10_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1761_right.bind (run row17503Orientation.signs 2 0x53a8a081))).map Grid.toRows)
private def box17503_10_gram1785_run0 : Option (Grid 11) := box17503_10_gram1785_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1785_run0_eq : (box17503_10_gram1761_right.bind (run row17503Orientation.signs 2 0x53a8a081)) = box17503_10_gram1785_run0 := by decide +kernel

private theorem box17503_10_gram1785_run : box17503_10_gram1761_right.bind (run row17503Orientation.signs 2 0x53a8a081) = box17503_10_gram1785_run0 :=
  box17503_10_gram1785_run0_eq

private def box17503_10_gram1785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1785_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1785_left : Option (Grid 11) := box17503_10_gram1785_leftRows.map Grid.ofRows
private theorem box17503_10_gram1785_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1785_run0 0 0 1 8 (126034387028458) false = box17503_10_gram1785_left := by decide +kernel

private def box17503_10_gram1785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1785_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1785_right : Option (Grid 11) := box17503_10_gram1785_rightRows.map Grid.ofRows
private theorem box17503_10_gram1785_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1785_run0 0 0 1 8 (126034387028458) true = box17503_10_gram1785_right := by decide +kernel

private def box17503_10_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1785_left.bind (run row17503Orientation.signs 8 0x4381403184a04310a941403143109184938143814081904184a0918484a1a08140818031))).map Grid.toRows)
private def box17503_10_gram1786_run0 : Option (Grid 11) := box17503_10_gram1786_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1786_run0_eq : (box17503_10_gram1785_left.bind (run row17503Orientation.signs 8 0x4381403184a04310a941403143109184938143814081904184a0918484a1a08140818031)) = box17503_10_gram1786_run0 := by decide +kernel

private def box17503_10_gram1786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1786_run0.bind (run row17503Orientation.signs 8 0x4381403184a04310a94140314310918493814381))).map Grid.toRows)
private def box17503_10_gram1786_run8 : Option (Grid 11) := box17503_10_gram1786_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1786_run8_eq : (box17503_10_gram1786_run0.bind (run row17503Orientation.signs 8 0x4381403184a04310a94140314310918493814381)) = box17503_10_gram1786_run8 := by decide +kernel

private def box17503_10_gram1786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1786_run8.bind (run row17503Orientation.signs 2 0x43814031))).map Grid.toRows)
private def box17503_10_gram1786_run16 : Option (Grid 11) := box17503_10_gram1786_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1786_run16_eq : (box17503_10_gram1786_run8.bind (run row17503Orientation.signs 2 0x43814031)) = box17503_10_gram1786_run16 := by decide +kernel

private theorem box17503_10_gram1786_run : box17503_10_gram1785_left.bind (run row17503Orientation.signs 18 0x4381403184a04310a941403143109184938143814081904184a0918484a1a08140818031) = box17503_10_gram1786_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4381403184a04310a941403143109184938143814081904184a0918484a1a08140818031 box17503_10_gram1786_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4381403184a04310a94140314310918493814381 box17503_10_gram1786_run8_eq (box17503_10_gram1786_run16_eq))

private def box17503_10_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1786_run16 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1786_left : Option (Grid 11) := box17503_10_gram1786_leftRows.map Grid.ofRows
private theorem box17503_10_gram1786_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1786_run16 0 0 1 10 (186420925855643) false = box17503_10_gram1786_left := by decide +kernel

private def box17503_10_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1786_run16 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1786_right : Option (Grid 11) := box17503_10_gram1786_rightRows.map Grid.ofRows
private theorem box17503_10_gram1786_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1786_run16 0 0 1 10 (186420925855643) true = box17503_10_gram1786_right := by decide +kernel

private def box17503_10_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1786_left.bind (run row17503Orientation.signs 8 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0431093a850a4a9434381403184a054a0a310431095a850a8a981a08140314310))).map Grid.toRows)
private def box17503_10_gram1787_run0 : Option (Grid 11) := box17503_10_gram1787_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1787_run0_eq : (box17503_10_gram1786_left.bind (run row17503Orientation.signs 8 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0431093a850a4a9434381403184a054a0a310431095a850a8a981a08140314310)) = box17503_10_gram1787_run0 := by decide +kernel

private def box17503_10_gram1787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1787_run0.bind (run row17503Orientation.signs 8 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0431093a850a4a9434381403184a054a0))).map Grid.toRows)
private def box17503_10_gram1787_run8 : Option (Grid 11) := box17503_10_gram1787_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1787_run8_eq : (box17503_10_gram1787_run0.bind (run row17503Orientation.signs 8 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0431093a850a4a9434381403184a054a0)) = box17503_10_gram1787_run8 := by decide +kernel

private def box17503_10_gram1787_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1787_run8.bind (run row17503Orientation.signs 8 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0))).map Grid.toRows)
private def box17503_10_gram1787_run16 : Option (Grid 11) := box17503_10_gram1787_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1787_run16_eq : (box17503_10_gram1787_run8.bind (run row17503Orientation.signs 8 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0)) = box17503_10_gram1787_run16 := by decide +kernel

private def box17503_10_gram1787_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1787_run16.bind (run row17503Orientation.signs 8 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a341))).map Grid.toRows)
private def box17503_10_gram1787_run24 : Option (Grid 11) := box17503_10_gram1787_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1787_run24_eq : (box17503_10_gram1787_run16.bind (run row17503Orientation.signs 8 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a341)) = box17503_10_gram1787_run24 := by decide +kernel

private def box17503_10_gram1787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1787_run24.bind (run row17503Orientation.signs 8 0x40988094905284319231403184a032a09580))).map Grid.toRows)
private def box17503_10_gram1787_run32 : Option (Grid 11) := box17503_10_gram1787_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1787_run32_eq : (box17503_10_gram1787_run24.bind (run row17503Orientation.signs 8 0x40988094905284319231403184a032a09580)) = box17503_10_gram1787_run32 := by decide +kernel

private def box17503_10_gram1787_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1787_run32.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_10_gram1787_run40 : Option (Grid 11) := box17503_10_gram1787_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1787_run40_eq : (box17503_10_gram1787_run32.bind (run row17503Orientation.signs 1 0x4098)) = box17503_10_gram1787_run40 := by decide +kernel

private theorem box17503_10_gram1787_run : box17503_10_gram1786_left.bind (run row17503Orientation.signs 41 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0431093a850a4a9434381403184a054a0a310431095a850a8a981a08140314310) = box17503_10_gram1787_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0431093a850a4a9434381403184a054a0a310431095a850a8a981a08140314310 box17503_10_gram1787_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0431093a850a4a9434381403184a054a0 box17503_10_gram1787_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0 box17503_10_gram1787_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a341 box17503_10_gram1787_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x40988094905284319231403184a032a09580 box17503_10_gram1787_run32_eq (box17503_10_gram1787_run40_eq)))))

def box17503_10_gram1787 : Tree 11 := .close 41 0x40988094905284319231403184a032a09580a250431090a850a49184a9434381a3418431403184a054a0431050a4403154a0431093a850a4a9434381403184a054a0a310431095a850a8a981a08140314310
private theorem box17503_10_gram1787_checked : box17503_10_gram1787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1786_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1787_run (by decide +kernel)

private def box17503_10_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1786_right.bind (run row17503Orientation.signs 8 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a9434381403184a054a082a0a310431093a850a850a4a943a341a041403154a04310))).map Grid.toRows)
private def box17503_10_gram1788_run0 : Option (Grid 11) := box17503_10_gram1788_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1788_run0_eq : (box17503_10_gram1786_right.bind (run row17503Orientation.signs 8 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a9434381403184a054a082a0a310431093a850a850a4a943a341a041403154a04310)) = box17503_10_gram1788_run0 := by decide +kernel

private def box17503_10_gram1788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1788_run0.bind (run row17503Orientation.signs 8 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a9434381403184a054a082a0a310431093a8))).map Grid.toRows)
private def box17503_10_gram1788_run8 : Option (Grid 11) := box17503_10_gram1788_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1788_run8_eq : (box17503_10_gram1788_run0.bind (run row17503Orientation.signs 8 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a9434381403184a054a082a0a310431093a8)) = box17503_10_gram1788_run8 := by decide +kernel

private def box17503_10_gram1788_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1788_run8.bind (run row17503Orientation.signs 8 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a943))).map Grid.toRows)
private def box17503_10_gram1788_run16 : Option (Grid 11) := box17503_10_gram1788_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1788_run16_eq : (box17503_10_gram1788_run8.bind (run row17503Orientation.signs 8 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a943)) = box17503_10_gram1788_run16 := by decide +kernel

private def box17503_10_gram1788_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1788_run16.bind (run row17503Orientation.signs 8 0x9052923195402130321050a4219390529231403154a032a0))).map Grid.toRows)
private def box17503_10_gram1788_run24 : Option (Grid 11) := box17503_10_gram1788_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1788_run24_eq : (box17503_10_gram1788_run16.bind (run row17503Orientation.signs 8 0x9052923195402130321050a4219390529231403154a032a0)) = box17503_10_gram1788_run24 := by decide +kernel

private def box17503_10_gram1788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1788_run24.bind (run row17503Orientation.signs 4 0x9052923195402130))).map Grid.toRows)
private def box17503_10_gram1788_run32 : Option (Grid 11) := box17503_10_gram1788_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1788_run32_eq : (box17503_10_gram1788_run24.bind (run row17503Orientation.signs 4 0x9052923195402130)) = box17503_10_gram1788_run32 := by decide +kernel

private theorem box17503_10_gram1788_run : box17503_10_gram1786_right.bind (run row17503Orientation.signs 36 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a9434381403184a054a082a0a310431093a850a850a4a943a341a041403154a04310) = box17503_10_gram1788_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a9434381403184a054a082a0a310431093a850a850a4a943a341a041403154a04310 box17503_10_gram1788_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a9434381403184a054a082a0a310431093a8 box17503_10_gram1788_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a943 box17503_10_gram1788_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9052923195402130321050a4219390529231403154a032a0 box17503_10_gram1788_run24_eq (box17503_10_gram1788_run32_eq))))

def box17503_10_gram1788 : Tree 11 := .close 36 0x9052923195402130321050a4219390529231403154a032a095803280431091a890a850a4a293a9434381403184a054a082a0a310431093a850a850a4a943a341a041403154a04310
private theorem box17503_10_gram1788_checked : box17503_10_gram1788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1786_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1788_run (by decide +kernel)

def box17503_10_gram1786 : Tree 11 := .split 18 0x4381403184a04310a941403143109184938143814081904184a0918484a1a08140818031 1 10 (186420925855643) box17503_10_gram1787 box17503_10_gram1788
private theorem box17503_10_gram1786_checked : box17503_10_gram1786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1785_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1786_run box17503_10_gram1786_left_eq box17503_10_gram1786_right_eq box17503_10_gram1787_checked box17503_10_gram1788_checked

private def box17503_10_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1785_right.bind (run row17503Orientation.signs 2 0x51838031))).map Grid.toRows)
private def box17503_10_gram1789_run0 : Option (Grid 11) := box17503_10_gram1789_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1789_run0_eq : (box17503_10_gram1785_right.bind (run row17503Orientation.signs 2 0x51838031)) = box17503_10_gram1789_run0 := by decide +kernel

private theorem box17503_10_gram1789_run : box17503_10_gram1785_right.bind (run row17503Orientation.signs 2 0x51838031) = box17503_10_gram1789_run0 :=
  box17503_10_gram1789_run0_eq

private def box17503_10_gram1789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1789_run0 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1789_left : Option (Grid 11) := box17503_10_gram1789_leftRows.map Grid.ofRows
private theorem box17503_10_gram1789_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1789_run0 0 0 1 10 (186420925855643) false = box17503_10_gram1789_left := by decide +kernel

private def box17503_10_gram1789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1789_run0 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1789_right : Option (Grid 11) := box17503_10_gram1789_rightRows.map Grid.ofRows
private theorem box17503_10_gram1789_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1789_run0 0 0 1 10 (186420925855643) true = box17503_10_gram1789_right := by decide +kernel

private def box17503_10_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1789_left.bind (run row17503Orientation.signs 8 0x82a0a25151a454a151a454a1904151a4918484a140a1a081))).map Grid.toRows)
private def box17503_10_gram1790_run0 : Option (Grid 11) := box17503_10_gram1790_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1790_run0_eq : (box17503_10_gram1789_left.bind (run row17503Orientation.signs 8 0x82a0a25151a454a151a454a1904151a4918484a140a1a081)) = box17503_10_gram1790_run0 := by decide +kernel

private def box17503_10_gram1790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1790_run0.bind (run row17503Orientation.signs 4 0x82a0a25151a454a1))).map Grid.toRows)
private def box17503_10_gram1790_run8 : Option (Grid 11) := box17503_10_gram1790_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1790_run8_eq : (box17503_10_gram1790_run0.bind (run row17503Orientation.signs 4 0x82a0a25151a454a1)) = box17503_10_gram1790_run8 := by decide +kernel

private theorem box17503_10_gram1790_run : box17503_10_gram1789_left.bind (run row17503Orientation.signs 12 0x82a0a25151a454a151a454a1904151a4918484a140a1a081) = box17503_10_gram1790_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a0a25151a454a151a454a1904151a4918484a140a1a081 box17503_10_gram1790_run0_eq (box17503_10_gram1790_run8_eq)

private def box17503_10_gram1790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1790_run8 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1790_left : Option (Grid 11) := box17503_10_gram1790_leftRows.map Grid.ofRows
private theorem box17503_10_gram1790_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1790_run8 0 0 8 10 (-11066392646451) false = box17503_10_gram1790_left := by decide +kernel

private def box17503_10_gram1790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1790_run8 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1790_right : Option (Grid 11) := box17503_10_gram1790_rightRows.map Grid.ofRows
private theorem box17503_10_gram1790_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1790_run8 0 0 8 10 (-11066392646451) true = box17503_10_gram1790_right := by decide +kernel

private def box17503_10_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1790_left.bind (run row17503Orientation.signs 8 0xa28582a042a032a8a28582a0a28582a0a28582a0a28582a095a8a285))).map Grid.toRows)
private def box17503_10_gram1791_run0 : Option (Grid 11) := box17503_10_gram1791_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1791_run0_eq : (box17503_10_gram1790_left.bind (run row17503Orientation.signs 8 0xa28582a042a032a8a28582a0a28582a0a28582a0a28582a095a8a285)) = box17503_10_gram1791_run0 := by decide +kernel

private def box17503_10_gram1791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1791_run0.bind (run row17503Orientation.signs 6 0xa28582a042a032a8a28582a0))).map Grid.toRows)
private def box17503_10_gram1791_run8 : Option (Grid 11) := box17503_10_gram1791_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1791_run8_eq : (box17503_10_gram1791_run0.bind (run row17503Orientation.signs 6 0xa28582a042a032a8a28582a0)) = box17503_10_gram1791_run8 := by decide +kernel

private theorem box17503_10_gram1791_run : box17503_10_gram1790_left.bind (run row17503Orientation.signs 14 0xa28582a042a032a8a28582a0a28582a0a28582a0a28582a095a8a285) = box17503_10_gram1791_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a042a032a8a28582a0a28582a0a28582a0a28582a095a8a285 box17503_10_gram1791_run0_eq (box17503_10_gram1791_run8_eq)

private def box17503_10_gram1791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1791_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1791_left : Option (Grid 11) := box17503_10_gram1791_leftRows.map Grid.ofRows
private theorem box17503_10_gram1791_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1791_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1791_left := by decide +kernel

private def box17503_10_gram1791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1791_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1791_right : Option (Grid 11) := box17503_10_gram1791_rightRows.map Grid.ofRows
private theorem box17503_10_gram1791_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1791_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1791_right := by decide +kernel

private def box17503_10_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1791_left.bind (run row17503Orientation.signs 8 0x84308410431040989052923184a032a021a0958050a850a49184908484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1792_run0 : Option (Grid 11) := box17503_10_gram1792_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1792_run0_eq : (box17503_10_gram1791_left.bind (run row17503Orientation.signs 8 0x84308410431040989052923184a032a021a0958050a850a49184908484a140a1a3819381a0818031)) = box17503_10_gram1792_run0 := by decide +kernel

private def box17503_10_gram1792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1792_run0.bind (run row17503Orientation.signs 8 0x84308410431040989052923184a032a021a0958050a850a4))).map Grid.toRows)
private def box17503_10_gram1792_run8 : Option (Grid 11) := box17503_10_gram1792_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1792_run8_eq : (box17503_10_gram1792_run0.bind (run row17503Orientation.signs 8 0x84308410431040989052923184a032a021a0958050a850a4)) = box17503_10_gram1792_run8 := by decide +kernel

private def box17503_10_gram1792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1792_run8.bind (run row17503Orientation.signs 4 0x8430841043104098))).map Grid.toRows)
private def box17503_10_gram1792_run16 : Option (Grid 11) := box17503_10_gram1792_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1792_run16_eq : (box17503_10_gram1792_run8.bind (run row17503Orientation.signs 4 0x8430841043104098)) = box17503_10_gram1792_run16 := by decide +kernel

private theorem box17503_10_gram1792_run : box17503_10_gram1791_left.bind (run row17503Orientation.signs 20 0x84308410431040989052923184a032a021a0958050a850a49184908484a140a1a3819381a0818031) = box17503_10_gram1792_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x84308410431040989052923184a032a021a0958050a850a49184908484a140a1a3819381a0818031 box17503_10_gram1792_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x84308410431040989052923184a032a021a0958050a850a4 box17503_10_gram1792_run8_eq (box17503_10_gram1792_run16_eq))

def box17503_10_gram1792 : Tree 11 := .close 20 0x84308410431040989052923184a032a021a0958050a850a49184908484a140a1a3819381a0818031
private theorem box17503_10_gram1792_checked : box17503_10_gram1792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1791_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1792_run (by decide +kernel)

private def box17503_10_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1791_right.bind (run row17503Orientation.signs 8 0x321032a993a8a28521a4a2934293a94382a042a021a0324093a892a8a298429892a3a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1793_run0 : Option (Grid 11) := box17503_10_gram1793_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1793_run0_eq : (box17503_10_gram1791_right.bind (run row17503Orientation.signs 8 0x321032a993a8a28521a4a2934293a94382a042a021a0324093a892a8a298429892a3a94384a140a1a981a38193814381a0818031)) = box17503_10_gram1793_run0 := by decide +kernel

private def box17503_10_gram1793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1793_run0.bind (run row17503Orientation.signs 8 0x321032a993a8a28521a4a2934293a94382a042a021a0324093a892a8a298429892a3a943))).map Grid.toRows)
private def box17503_10_gram1793_run8 : Option (Grid 11) := box17503_10_gram1793_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1793_run8_eq : (box17503_10_gram1793_run0.bind (run row17503Orientation.signs 8 0x321032a993a8a28521a4a2934293a94382a042a021a0324093a892a8a298429892a3a943)) = box17503_10_gram1793_run8 := by decide +kernel

private def box17503_10_gram1793_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1793_run8.bind (run row17503Orientation.signs 8 0x321032a993a8a28521a4a2934293a94382a042a0))).map Grid.toRows)
private def box17503_10_gram1793_run16 : Option (Grid 11) := box17503_10_gram1793_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1793_run16_eq : (box17503_10_gram1793_run8.bind (run row17503Orientation.signs 8 0x321032a993a8a28521a4a2934293a94382a042a0)) = box17503_10_gram1793_run16 := by decide +kernel

private def box17503_10_gram1793_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1793_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_10_gram1793_run24 : Option (Grid 11) := box17503_10_gram1793_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1793_run24_eq : (box17503_10_gram1793_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_10_gram1793_run24 := by decide +kernel

private theorem box17503_10_gram1793_run : box17503_10_gram1791_right.bind (run row17503Orientation.signs 26 0x321032a993a8a28521a4a2934293a94382a042a021a0324093a892a8a298429892a3a94384a140a1a981a38193814381a0818031) = box17503_10_gram1793_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a993a8a28521a4a2934293a94382a042a021a0324093a892a8a298429892a3a94384a140a1a981a38193814381a0818031 box17503_10_gram1793_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a993a8a28521a4a2934293a94382a042a021a0324093a892a8a298429892a3a943 box17503_10_gram1793_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a993a8a28521a4a2934293a94382a042a0 box17503_10_gram1793_run16_eq (box17503_10_gram1793_run24_eq)))

def box17503_10_gram1793 : Tree 11 := .close 26 0x321032a993a8a28521a4a2934293a94382a042a021a0324093a892a8a298429892a3a94384a140a1a981a38193814381a0818031
private theorem box17503_10_gram1793_checked : box17503_10_gram1793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1791_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1793_run (by decide +kernel)

def box17503_10_gram1791 : Tree 11 := .split 14 0xa28582a042a032a8a28582a0a28582a0a28582a0a28582a095a8a285 1 8 (138186364133098) box17503_10_gram1792 box17503_10_gram1793
private theorem box17503_10_gram1791_checked : box17503_10_gram1791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1790_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1791_run box17503_10_gram1791_left_eq box17503_10_gram1791_right_eq box17503_10_gram1792_checked box17503_10_gram1793_checked

private def box17503_10_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1790_right.bind (run row17503Orientation.signs 8 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a25182a021303285a25182a053a851a4918454a19381a25184a0a38051a8a285a081))).map Grid.toRows)
private def box17503_10_gram1794_run0 : Option (Grid 11) := box17503_10_gram1794_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1794_run0_eq : (box17503_10_gram1790_right.bind (run row17503Orientation.signs 8 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a25182a021303285a25182a053a851a4918454a19381a25184a0a38051a8a285a081)) = box17503_10_gram1794_run0 := by decide +kernel

private def box17503_10_gram1794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1794_run0.bind (run row17503Orientation.signs 8 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a25182a021303285a25182a053a851a49184))).map Grid.toRows)
private def box17503_10_gram1794_run8 : Option (Grid 11) := box17503_10_gram1794_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1794_run8_eq : (box17503_10_gram1794_run0.bind (run row17503Orientation.signs 8 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a25182a021303285a25182a053a851a49184)) = box17503_10_gram1794_run8 := by decide +kernel

private def box17503_10_gram1794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1794_run8.bind (run row17503Orientation.signs 8 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a251))).map Grid.toRows)
private def box17503_10_gram1794_run16 : Option (Grid 11) := box17503_10_gram1794_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1794_run16_eq : (box17503_10_gram1794_run8.bind (run row17503Orientation.signs 8 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a251)) = box17503_10_gram1794_run16 := by decide +kernel

private def box17503_10_gram1794_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1794_run16.bind (run row17503Orientation.signs 7 0xa251213032a0a251213051a454a1))).map Grid.toRows)
private def box17503_10_gram1794_run24 : Option (Grid 11) := box17503_10_gram1794_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1794_run24_eq : (box17503_10_gram1794_run16.bind (run row17503Orientation.signs 7 0xa251213032a0a251213051a454a1)) = box17503_10_gram1794_run24 := by decide +kernel

private theorem box17503_10_gram1794_run : box17503_10_gram1790_right.bind (run row17503Orientation.signs 31 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a25182a021303285a25182a053a851a4918454a19381a25184a0a38051a8a285a081) = box17503_10_gram1794_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a25182a021303285a25182a053a851a4918454a19381a25184a0a38051a8a285a081 box17503_10_gram1794_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a25182a021303285a25182a053a851a49184 box17503_10_gram1794_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a251 box17503_10_gram1794_run16_eq (box17503_10_gram1794_run24_eq)))

private def box17503_10_gram1794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1794_run24 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1794_left : Option (Grid 11) := box17503_10_gram1794_leftRows.map Grid.ofRows
private theorem box17503_10_gram1794_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1794_run24 0 0 1 8 (138186364133098) false = box17503_10_gram1794_left := by decide +kernel

private def box17503_10_gram1794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1794_run24 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1794_right : Option (Grid 11) := box17503_10_gram1794_rightRows.map Grid.ofRows
private theorem box17503_10_gram1794_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1794_run24 0 0 1 8 (138186364133098) true = box17503_10_gram1794_right := by decide +kernel

private def box17503_10_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1794_left.bind (run row17503Orientation.signs 8 0x3120215442934251923154a032a0a3802130431093a850a842989184a94384a140a1a981a38193814381a0819231803182a032a0))).map Grid.toRows)
private def box17503_10_gram1795_run0 : Option (Grid 11) := box17503_10_gram1795_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1795_run0_eq : (box17503_10_gram1794_left.bind (run row17503Orientation.signs 8 0x3120215442934251923154a032a0a3802130431093a850a842989184a94384a140a1a981a38193814381a0819231803182a032a0)) = box17503_10_gram1795_run0 := by decide +kernel

private def box17503_10_gram1795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1795_run0.bind (run row17503Orientation.signs 8 0x3120215442934251923154a032a0a3802130431093a850a842989184a94384a140a1a981))).map Grid.toRows)
private def box17503_10_gram1795_run8 : Option (Grid 11) := box17503_10_gram1795_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1795_run8_eq : (box17503_10_gram1795_run0.bind (run row17503Orientation.signs 8 0x3120215442934251923154a032a0a3802130431093a850a842989184a94384a140a1a981)) = box17503_10_gram1795_run8 := by decide +kernel

private def box17503_10_gram1795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1795_run8.bind (run row17503Orientation.signs 8 0x3120215442934251923154a032a0a38021304310))).map Grid.toRows)
private def box17503_10_gram1795_run16 : Option (Grid 11) := box17503_10_gram1795_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1795_run16_eq : (box17503_10_gram1795_run8.bind (run row17503Orientation.signs 8 0x3120215442934251923154a032a0a38021304310)) = box17503_10_gram1795_run16 := by decide +kernel

private def box17503_10_gram1795_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1795_run16.bind (run row17503Orientation.signs 2 0x31202154))).map Grid.toRows)
private def box17503_10_gram1795_run24 : Option (Grid 11) := box17503_10_gram1795_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1795_run24_eq : (box17503_10_gram1795_run16.bind (run row17503Orientation.signs 2 0x31202154)) = box17503_10_gram1795_run24 := by decide +kernel

private theorem box17503_10_gram1795_run : box17503_10_gram1794_left.bind (run row17503Orientation.signs 26 0x3120215442934251923154a032a0a3802130431093a850a842989184a94384a140a1a981a38193814381a0819231803182a032a0) = box17503_10_gram1795_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x3120215442934251923154a032a0a3802130431093a850a842989184a94384a140a1a981a38193814381a0819231803182a032a0 box17503_10_gram1795_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x3120215442934251923154a032a0a3802130431093a850a842989184a94384a140a1a981 box17503_10_gram1795_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x3120215442934251923154a032a0a38021304310 box17503_10_gram1795_run16_eq (box17503_10_gram1795_run24_eq)))

def box17503_10_gram1795 : Tree 11 := .close 26 0x3120215442934251923154a032a0a3802130431093a850a842989184a94384a140a1a981a38193814381a0819231803182a032a0
private theorem box17503_10_gram1795_checked : box17503_10_gram1795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1794_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1795_run (by decide +kernel)

private def box17503_10_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1794_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a891842193a94384a032a0a38093a89184a94384a1a9814381a0818031))).map Grid.toRows)
private def box17503_10_gram1796_run0 : Option (Grid 11) := box17503_10_gram1796_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1796_run0_eq : (box17503_10_gram1794_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a891842193a94384a032a0a38093a89184a94384a1a9814381a0818031)) = box17503_10_gram1796_run0 := by decide +kernel

private def box17503_10_gram1796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1796_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a891842193a94384a032a0a380))).map Grid.toRows)
private def box17503_10_gram1796_run8 : Option (Grid 11) := box17503_10_gram1796_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1796_run8_eq : (box17503_10_gram1796_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a891842193a94384a032a0a380)) = box17503_10_gram1796_run8 := by decide +kernel

private def box17503_10_gram1796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1796_run8.bind (run row17503Orientation.signs 4 0x9062603292312130))).map Grid.toRows)
private def box17503_10_gram1796_run16 : Option (Grid 11) := box17503_10_gram1796_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1796_run16_eq : (box17503_10_gram1796_run8.bind (run row17503Orientation.signs 4 0x9062603292312130)) = box17503_10_gram1796_run16 := by decide +kernel

private theorem box17503_10_gram1796_run : box17503_10_gram1794_right.bind (run row17503Orientation.signs 20 0x9062603292312130321090a891842193a94384a032a0a38093a89184a94384a1a9814381a0818031) = box17503_10_gram1796_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9062603292312130321090a891842193a94384a032a0a38093a89184a94384a1a9814381a0818031 box17503_10_gram1796_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9062603292312130321090a891842193a94384a032a0a380 box17503_10_gram1796_run8_eq (box17503_10_gram1796_run16_eq))

def box17503_10_gram1796 : Tree 11 := .close 20 0x9062603292312130321090a891842193a94384a032a0a38093a89184a94384a1a9814381a0818031
private theorem box17503_10_gram1796_checked : box17503_10_gram1796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1794_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1796_run (by decide +kernel)

def box17503_10_gram1794 : Tree 11 := .split 31 0xa251213032a0a251213051a454a132a051a454a1a251213032a03285a25182a021303285a25182a053a851a4918454a19381a25184a0a38051a8a285a081 1 8 (138186364133098) box17503_10_gram1795 box17503_10_gram1796
private theorem box17503_10_gram1794_checked : box17503_10_gram1794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1790_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1794_run box17503_10_gram1794_left_eq box17503_10_gram1794_right_eq box17503_10_gram1795_checked box17503_10_gram1796_checked

def box17503_10_gram1790 : Tree 11 := .split 12 0x82a0a25151a454a151a454a1904151a4918484a140a1a081 8 10 (-11066392646451) box17503_10_gram1791 box17503_10_gram1794
private theorem box17503_10_gram1790_checked : box17503_10_gram1790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1789_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1790_run box17503_10_gram1790_left_eq box17503_10_gram1790_right_eq box17503_10_gram1791_checked box17503_10_gram1794_checked

private def box17503_10_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1789_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a1904151a4918484a1a041))).map Grid.toRows)
private def box17503_10_gram1797_run0 : Option (Grid 11) := box17503_10_gram1797_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1797_run0_eq : (box17503_10_gram1789_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a1904151a4918484a1a041)) = box17503_10_gram1797_run0 := by decide +kernel

private def box17503_10_gram1797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1797_run0.bind (run row17503Orientation.signs 2 0xa25151a4))).map Grid.toRows)
private def box17503_10_gram1797_run8 : Option (Grid 11) := box17503_10_gram1797_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1797_run8_eq : (box17503_10_gram1797_run0.bind (run row17503Orientation.signs 2 0xa25151a4)) = box17503_10_gram1797_run8 := by decide +kernel

private theorem box17503_10_gram1797_run : box17503_10_gram1789_right.bind (run row17503Orientation.signs 10 0xa25151a454a151a454a1904151a4918484a1a041) = box17503_10_gram1797_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25151a454a151a454a1904151a4918484a1a041 box17503_10_gram1797_run0_eq (box17503_10_gram1797_run8_eq)

private def box17503_10_gram1797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1797_run8 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1797_left : Option (Grid 11) := box17503_10_gram1797_leftRows.map Grid.ofRows
private theorem box17503_10_gram1797_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1797_run8 0 0 8 10 (-11066392646451) false = box17503_10_gram1797_left := by decide +kernel

private def box17503_10_gram1797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1797_run8 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1797_right : Option (Grid 11) := box17503_10_gram1797_rightRows.map Grid.ofRows
private theorem box17503_10_gram1797_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1797_run8 0 0 8 10 (-11066392646451) true = box17503_10_gram1797_right := by decide +kernel

private def box17503_10_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1797_left.bind (run row17503Orientation.signs 8 0x32a8a28551a482a0a28582a0a28582a0a28554a182a095a8a28582a0))).map Grid.toRows)
private def box17503_10_gram1798_run0 : Option (Grid 11) := box17503_10_gram1798_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1798_run0_eq : (box17503_10_gram1797_left.bind (run row17503Orientation.signs 8 0x32a8a28551a482a0a28582a0a28582a0a28554a182a095a8a28582a0)) = box17503_10_gram1798_run0 := by decide +kernel

private def box17503_10_gram1798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1798_run0.bind (run row17503Orientation.signs 6 0x32a8a28551a482a0a28582a0))).map Grid.toRows)
private def box17503_10_gram1798_run8 : Option (Grid 11) := box17503_10_gram1798_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1798_run8_eq : (box17503_10_gram1798_run0.bind (run row17503Orientation.signs 6 0x32a8a28551a482a0a28582a0)) = box17503_10_gram1798_run8 := by decide +kernel

private theorem box17503_10_gram1798_run : box17503_10_gram1797_left.bind (run row17503Orientation.signs 14 0x32a8a28551a482a0a28582a0a28582a0a28554a182a095a8a28582a0) = box17503_10_gram1798_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x32a8a28551a482a0a28582a0a28582a0a28554a182a095a8a28582a0 box17503_10_gram1798_run0_eq (box17503_10_gram1798_run8_eq)

private def box17503_10_gram1798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1798_run8 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1798_left : Option (Grid 11) := box17503_10_gram1798_leftRows.map Grid.ofRows
private theorem box17503_10_gram1798_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1798_run8 0 0 1 8 (138186364133098) false = box17503_10_gram1798_left := by decide +kernel

private def box17503_10_gram1798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1798_run8 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1798_right : Option (Grid 11) := box17503_10_gram1798_rightRows.map Grid.ofRows
private theorem box17503_10_gram1798_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1798_run8 0 0 1 8 (138186364133098) true = box17503_10_gram1798_right := by decide +kernel

private def box17503_10_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1798_left.bind (run row17503Orientation.signs 8 0x932132402130432032a993a832a84298a28592a3a943a98182a042a0918484a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1799_run0 : Option (Grid 11) := box17503_10_gram1799_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1799_run0_eq : (box17503_10_gram1798_left.bind (run row17503Orientation.signs 8 0x932132402130432032a993a832a84298a28592a3a943a98182a042a0918484a140a1a38193814381a0818031)) = box17503_10_gram1799_run0 := by decide +kernel

private def box17503_10_gram1799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1799_run0.bind (run row17503Orientation.signs 8 0x932132402130432032a993a832a84298a28592a3a943a98182a042a0))).map Grid.toRows)
private def box17503_10_gram1799_run8 : Option (Grid 11) := box17503_10_gram1799_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1799_run8_eq : (box17503_10_gram1799_run0.bind (run row17503Orientation.signs 8 0x932132402130432032a993a832a84298a28592a3a943a98182a042a0)) = box17503_10_gram1799_run8 := by decide +kernel

private def box17503_10_gram1799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1799_run8.bind (run row17503Orientation.signs 6 0x932132402130432032a993a8))).map Grid.toRows)
private def box17503_10_gram1799_run16 : Option (Grid 11) := box17503_10_gram1799_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1799_run16_eq : (box17503_10_gram1799_run8.bind (run row17503Orientation.signs 6 0x932132402130432032a993a8)) = box17503_10_gram1799_run16 := by decide +kernel

private theorem box17503_10_gram1799_run : box17503_10_gram1798_left.bind (run row17503Orientation.signs 22 0x932132402130432032a993a832a84298a28592a3a943a98182a042a0918484a140a1a38193814381a0818031) = box17503_10_gram1799_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x932132402130432032a993a832a84298a28592a3a943a98182a042a0918484a140a1a38193814381a0818031 box17503_10_gram1799_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x932132402130432032a993a832a84298a28592a3a943a98182a042a0 box17503_10_gram1799_run8_eq (box17503_10_gram1799_run16_eq))

def box17503_10_gram1799 : Tree 11 := .close 22 0x932132402130432032a993a832a84298a28592a3a943a98182a042a0918484a140a1a38193814381a0818031
private theorem box17503_10_gram1799_checked : box17503_10_gram1799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1798_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1799_run (by decide +kernel)

private def box17503_10_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1798_right.bind (run row17503Orientation.signs 8 0x4310409890524081958092a890a850a892a3a083a94384a1a981a3819381438150818031))).map Grid.toRows)
private def box17503_10_gram1800_run0 : Option (Grid 11) := box17503_10_gram1800_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1800_run0_eq : (box17503_10_gram1798_right.bind (run row17503Orientation.signs 8 0x4310409890524081958092a890a850a892a3a083a94384a1a981a3819381438150818031)) = box17503_10_gram1800_run0 := by decide +kernel

private def box17503_10_gram1800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1800_run0.bind (run row17503Orientation.signs 8 0x4310409890524081958092a890a850a892a3a083))).map Grid.toRows)
private def box17503_10_gram1800_run8 : Option (Grid 11) := box17503_10_gram1800_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1800_run8_eq : (box17503_10_gram1800_run0.bind (run row17503Orientation.signs 8 0x4310409890524081958092a890a850a892a3a083)) = box17503_10_gram1800_run8 := by decide +kernel

private def box17503_10_gram1800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1800_run8.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_10_gram1800_run16 : Option (Grid 11) := box17503_10_gram1800_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1800_run16_eq : (box17503_10_gram1800_run8.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_10_gram1800_run16 := by decide +kernel

private theorem box17503_10_gram1800_run : box17503_10_gram1798_right.bind (run row17503Orientation.signs 18 0x4310409890524081958092a890a850a892a3a083a94384a1a981a3819381438150818031) = box17503_10_gram1800_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4310409890524081958092a890a850a892a3a083a94384a1a981a3819381438150818031 box17503_10_gram1800_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4310409890524081958092a890a850a892a3a083 box17503_10_gram1800_run8_eq (box17503_10_gram1800_run16_eq))

def box17503_10_gram1800 : Tree 11 := .close 18 0x4310409890524081958092a890a850a892a3a083a94384a1a981a3819381438150818031
private theorem box17503_10_gram1800_checked : box17503_10_gram1800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1798_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1800_run (by decide +kernel)

def box17503_10_gram1798 : Tree 11 := .split 14 0x32a8a28551a482a0a28582a0a28582a0a28554a182a095a8a28582a0 1 8 (138186364133098) box17503_10_gram1799 box17503_10_gram1800
private theorem box17503_10_gram1798_checked : box17503_10_gram1798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1797_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1798_run box17503_10_gram1798_left_eq box17503_10_gram1798_right_eq box17503_10_gram1799_checked box17503_10_gram1800_checked

private def box17503_10_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1797_right.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a454a1a25193a851a4518354a1a981938195a853a851a8a285918484a1a081a380))).map Grid.toRows)
private def box17503_10_gram1801_run0 : Option (Grid 11) := box17503_10_gram1801_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1801_run0_eq : (box17503_10_gram1797_right.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a454a1a25193a851a4518354a1a981938195a853a851a8a285918484a1a081a380)) = box17503_10_gram1801_run0 := by decide +kernel

private def box17503_10_gram1801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1801_run0.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a454a1a25193a851a4518354a1a9819381))).map Grid.toRows)
private def box17503_10_gram1801_run8 : Option (Grid 11) := box17503_10_gram1801_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1801_run8_eq : (box17503_10_gram1801_run0.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a454a1a25193a851a4518354a1a9819381)) = box17503_10_gram1801_run8 := by decide +kernel

private def box17503_10_gram1801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1801_run8.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a4))).map Grid.toRows)
private def box17503_10_gram1801_run16 : Option (Grid 11) := box17503_10_gram1801_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1801_run16_eq : (box17503_10_gram1801_run8.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a4)) = box17503_10_gram1801_run16 := by decide +kernel

private def box17503_10_gram1801_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1801_run16.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4))).map Grid.toRows)
private def box17503_10_gram1801_run24 : Option (Grid 11) := box17503_10_gram1801_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1801_run24_eq : (box17503_10_gram1801_run16.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4)) = box17503_10_gram1801_run24 := by decide +kernel

private def box17503_10_gram1801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1801_run24.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a02130))).map Grid.toRows)
private def box17503_10_gram1801_run32 : Option (Grid 11) := box17503_10_gram1801_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1801_run32_eq : (box17503_10_gram1801_run24.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a02130)) = box17503_10_gram1801_run32 := by decide +kernel

private def box17503_10_gram1801_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1801_run32.bind (run row17503Orientation.signs 2 0x3285a251))).map Grid.toRows)
private def box17503_10_gram1801_run40 : Option (Grid 11) := box17503_10_gram1801_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1801_run40_eq : (box17503_10_gram1801_run32.bind (run row17503Orientation.signs 2 0x3285a251)) = box17503_10_gram1801_run40 := by decide +kernel

private theorem box17503_10_gram1801_run : box17503_10_gram1797_right.bind (run row17503Orientation.signs 42 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a454a1a25193a851a4518354a1a981938195a853a851a8a285918484a1a081a380) = box17503_10_gram1801_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a454a1a25193a851a4518354a1a981938195a853a851a8a285918484a1a081a380 box17503_10_gram1801_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a454a1a25193a851a4518354a1a9819381 box17503_10_gram1801_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a4 box17503_10_gram1801_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a4 box17503_10_gram1801_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x3285a25182a02130328551a454a1a25182a02130 box17503_10_gram1801_run32_eq (box17503_10_gram1801_run40_eq)))))

private def box17503_10_gram1801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1801_run40 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram1801_left : Option (Grid 11) := box17503_10_gram1801_leftRows.map Grid.ofRows
private theorem box17503_10_gram1801_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1801_run40 0 0 1 8 (138186364133098) false = box17503_10_gram1801_left := by decide +kernel

private def box17503_10_gram1801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1801_run40 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram1801_right : Option (Grid 11) := box17503_10_gram1801_rightRows.map Grid.ofRows
private theorem box17503_10_gram1801_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1801_run40 0 0 1 8 (138186364133098) true = box17503_10_gram1801_right := by decide +kernel

private def box17503_10_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1801_left.bind (run row17503Orientation.signs 8 0x4210409821a5a293a94390524251923184a032a09580a3802130431093a890a850a49184a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram1802_run0 : Option (Grid 11) := box17503_10_gram1802_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1802_run0_eq : (box17503_10_gram1801_left.bind (run row17503Orientation.signs 8 0x4210409821a5a293a94390524251923184a032a09580a3802130431093a890a850a49184a94384a140a1a3814381a0818031)) = box17503_10_gram1802_run0 := by decide +kernel

private def box17503_10_gram1802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1802_run0.bind (run row17503Orientation.signs 8 0x4210409821a5a293a94390524251923184a032a09580a3802130431093a890a850a4))).map Grid.toRows)
private def box17503_10_gram1802_run8 : Option (Grid 11) := box17503_10_gram1802_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1802_run8_eq : (box17503_10_gram1802_run0.bind (run row17503Orientation.signs 8 0x4210409821a5a293a94390524251923184a032a09580a3802130431093a890a850a4)) = box17503_10_gram1802_run8 := by decide +kernel

private def box17503_10_gram1802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1802_run8.bind (run row17503Orientation.signs 8 0x4210409821a5a293a94390524251923184a0))).map Grid.toRows)
private def box17503_10_gram1802_run16 : Option (Grid 11) := box17503_10_gram1802_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1802_run16_eq : (box17503_10_gram1802_run8.bind (run row17503Orientation.signs 8 0x4210409821a5a293a94390524251923184a0)) = box17503_10_gram1802_run16 := by decide +kernel

private def box17503_10_gram1802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1802_run16.bind (run row17503Orientation.signs 1 0x4210))).map Grid.toRows)
private def box17503_10_gram1802_run24 : Option (Grid 11) := box17503_10_gram1802_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1802_run24_eq : (box17503_10_gram1802_run16.bind (run row17503Orientation.signs 1 0x4210)) = box17503_10_gram1802_run24 := by decide +kernel

private theorem box17503_10_gram1802_run : box17503_10_gram1801_left.bind (run row17503Orientation.signs 25 0x4210409821a5a293a94390524251923184a032a09580a3802130431093a890a850a49184a94384a140a1a3814381a0818031) = box17503_10_gram1802_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4210409821a5a293a94390524251923184a032a09580a3802130431093a890a850a49184a94384a140a1a3814381a0818031 box17503_10_gram1802_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4210409821a5a293a94390524251923184a032a09580a3802130431093a890a850a4 box17503_10_gram1802_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4210409821a5a293a94390524251923184a0 box17503_10_gram1802_run16_eq (box17503_10_gram1802_run24_eq)))

def box17503_10_gram1802 : Tree 11 := .close 25 0x4210409821a5a293a94390524251923184a032a09580a3802130431093a890a850a49184a94384a140a1a3814381a0818031
private theorem box17503_10_gram1802_checked : box17503_10_gram1802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1801_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1802_run (by decide +kernel)

private def box17503_10_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1801_right.bind (run row17503Orientation.signs 8 0x5410409851a45092905254a1958192a891a890a850a892855183a943954384a1a381538143815081a251803182a02130))).map Grid.toRows)
private def box17503_10_gram1803_run0 : Option (Grid 11) := box17503_10_gram1803_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1803_run0_eq : (box17503_10_gram1801_right.bind (run row17503Orientation.signs 8 0x5410409851a45092905254a1958192a891a890a850a892855183a943954384a1a381538143815081a251803182a02130)) = box17503_10_gram1803_run0 := by decide +kernel

private def box17503_10_gram1803_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1803_run0.bind (run row17503Orientation.signs 8 0x5410409851a45092905254a1958192a891a890a850a892855183a943954384a1))).map Grid.toRows)
private def box17503_10_gram1803_run8 : Option (Grid 11) := box17503_10_gram1803_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1803_run8_eq : (box17503_10_gram1803_run0.bind (run row17503Orientation.signs 8 0x5410409851a45092905254a1958192a891a890a850a892855183a943954384a1)) = box17503_10_gram1803_run8 := by decide +kernel

private def box17503_10_gram1803_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1803_run8.bind (run row17503Orientation.signs 8 0x5410409851a45092905254a1958192a8))).map Grid.toRows)
private def box17503_10_gram1803_run16 : Option (Grid 11) := box17503_10_gram1803_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1803_run16_eq : (box17503_10_gram1803_run8.bind (run row17503Orientation.signs 8 0x5410409851a45092905254a1958192a8)) = box17503_10_gram1803_run16 := by decide +kernel

private theorem box17503_10_gram1803_run : box17503_10_gram1801_right.bind (run row17503Orientation.signs 24 0x5410409851a45092905254a1958192a891a890a850a892855183a943954384a1a381538143815081a251803182a02130) = box17503_10_gram1803_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x5410409851a45092905254a1958192a891a890a850a892855183a943954384a1a381538143815081a251803182a02130 box17503_10_gram1803_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x5410409851a45092905254a1958192a891a890a850a892855183a943954384a1 box17503_10_gram1803_run8_eq (box17503_10_gram1803_run16_eq))

def box17503_10_gram1803 : Tree 11 := .close 24 0x5410409851a45092905254a1958192a891a890a850a892855183a943954384a1a381538143815081a251803182a02130
private theorem box17503_10_gram1803_checked : box17503_10_gram1803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1801_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1803_run (by decide +kernel)

def box17503_10_gram1801 : Tree 11 := .split 42 0x3285a25182a02130328551a454a1a25182a02130328551a454a1a25182a02130328551a454a1a25182a021303285a25182a051a454a1a25193a851a4518354a1a981938195a853a851a8a285918484a1a081a380 1 8 (138186364133098) box17503_10_gram1802 box17503_10_gram1803
private theorem box17503_10_gram1801_checked : box17503_10_gram1801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1797_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1801_run box17503_10_gram1801_left_eq box17503_10_gram1801_right_eq box17503_10_gram1802_checked box17503_10_gram1803_checked

def box17503_10_gram1797 : Tree 11 := .split 10 0xa25151a454a151a454a1904151a4918484a1a041 8 10 (-11066392646451) box17503_10_gram1798 box17503_10_gram1801
private theorem box17503_10_gram1797_checked : box17503_10_gram1797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1789_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1797_run box17503_10_gram1797_left_eq box17503_10_gram1797_right_eq box17503_10_gram1798_checked box17503_10_gram1801_checked

def box17503_10_gram1789 : Tree 11 := .split 2 0x51838031 1 10 (186420925855643) box17503_10_gram1790 box17503_10_gram1797
private theorem box17503_10_gram1789_checked : box17503_10_gram1789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1785_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1789_run box17503_10_gram1789_left_eq box17503_10_gram1789_right_eq box17503_10_gram1790_checked box17503_10_gram1797_checked

def box17503_10_gram1785 : Tree 11 := .split 2 0x53a8a081 1 8 (126034387028458) box17503_10_gram1786 box17503_10_gram1789
theorem box17503_10_gram1785_checked : box17503_10_gram1785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1761_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1785_run box17503_10_gram1785_left_eq box17503_10_gram1785_right_eq box17503_10_gram1786_checked box17503_10_gram1789_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
