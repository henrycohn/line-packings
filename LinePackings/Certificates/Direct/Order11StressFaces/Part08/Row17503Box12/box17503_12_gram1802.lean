module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1801_left.bind (run row17503Orientation.signs 2 0x903195a8))).map Grid.toRows)
private def box17503_12_gram1802_run0 : Option (Grid 11) := box17503_12_gram1802_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1802_run0_eq : (box17503_12_gram1801_left.bind (run row17503Orientation.signs 2 0x903195a8)) = box17503_12_gram1802_run0 := by decide +kernel

private theorem box17503_12_gram1802_run : box17503_12_gram1801_left.bind (run row17503Orientation.signs 2 0x903195a8) = box17503_12_gram1802_run0 :=
  box17503_12_gram1802_run0_eq

private def box17503_12_gram1802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1802_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1802_left : Option (Grid 11) := box17503_12_gram1802_leftRows.map Grid.ofRows
private theorem box17503_12_gram1802_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1802_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1802_left := by decide +kernel

private def box17503_12_gram1802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1802_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1802_right : Option (Grid 11) := box17503_12_gram1802_rightRows.map Grid.ofRows
private theorem box17503_12_gram1802_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1802_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1802_right := by decide +kernel

private def box17503_12_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1802_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_12_gram1803_run0 : Option (Grid 11) := box17503_12_gram1803_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1803_run0_eq : (box17503_12_gram1802_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_12_gram1803_run0 := by decide +kernel

private theorem box17503_12_gram1803_run : box17503_12_gram1802_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_12_gram1803_run0 :=
  box17503_12_gram1803_run0_eq

private def box17503_12_gram1803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1803_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1803_left : Option (Grid 11) := box17503_12_gram1803_leftRows.map Grid.ofRows
private theorem box17503_12_gram1803_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1803_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1803_left := by decide +kernel

private def box17503_12_gram1803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1803_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1803_right : Option (Grid 11) := box17503_12_gram1803_rightRows.map Grid.ofRows
private theorem box17503_12_gram1803_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1803_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1803_right := by decide +kernel

private def box17503_12_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1803_left.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a891a8a941918393a8a941918393a854a1a94151a8918487a3918384a1a381938143818031))).map Grid.toRows)
private def box17503_12_gram1804_run0 : Option (Grid 11) := box17503_12_gram1804_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1804_run0_eq : (box17503_12_gram1803_left.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a891a8a941918393a8a941918393a854a1a94151a8918487a3918384a1a381938143818031)) = box17503_12_gram1804_run0 := by decide +kernel

private def box17503_12_gram1804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1804_run0.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a891a8a941918393a8a941918393a854a1a94151a8))).map Grid.toRows)
private def box17503_12_gram1804_run8 : Option (Grid 11) := box17503_12_gram1804_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1804_run8_eq : (box17503_12_gram1804_run0.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a891a8a941918393a8a941918393a854a1a94151a8)) = box17503_12_gram1804_run8 := by decide +kernel

private def box17503_12_gram1804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1804_run8.bind (run row17503Orientation.signs 7 0x93a891a8a941918393a891a8a941))).map Grid.toRows)
private def box17503_12_gram1804_run16 : Option (Grid 11) := box17503_12_gram1804_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1804_run16_eq : (box17503_12_gram1804_run8.bind (run row17503Orientation.signs 7 0x93a891a8a941918393a891a8a941)) = box17503_12_gram1804_run16 := by decide +kernel

private theorem box17503_12_gram1804_run : box17503_12_gram1803_left.bind (run row17503Orientation.signs 23 0x93a891a8a941918393a891a8a941918393a8a941918393a854a1a94151a8918487a3918384a1a381938143818031) = box17503_12_gram1804_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x93a891a8a941918393a891a8a941918393a8a941918393a854a1a94151a8918487a3918384a1a381938143818031 box17503_12_gram1804_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x93a891a8a941918393a891a8a941918393a8a941918393a854a1a94151a8 box17503_12_gram1804_run8_eq (box17503_12_gram1804_run16_eq))

private def box17503_12_gram1804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1804_run16 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram1804_left : Option (Grid 11) := box17503_12_gram1804_leftRows.map Grid.ofRows
private theorem box17503_12_gram1804_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1804_run16 0 0 8 10 (-19612408882595) false = box17503_12_gram1804_left := by decide +kernel

private def box17503_12_gram1804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1804_run16 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram1804_right : Option (Grid 11) := box17503_12_gram1804_rightRows.map Grid.ofRows
private theorem box17503_12_gram1804_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1804_run16 0 0 8 10 (-19612408882595) true = box17503_12_gram1804_right := by decide +kernel

private def box17503_12_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1804_left.bind (run row17503Orientation.signs 8 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a851a8a2859183a381))).map Grid.toRows)
private def box17503_12_gram1805_run0 : Option (Grid 11) := box17503_12_gram1805_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1805_run0_eq : (box17503_12_gram1804_left.bind (run row17503Orientation.signs 8 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a851a8a2859183a381)) = box17503_12_gram1805_run0 := by decide +kernel

private def box17503_12_gram1805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1805_run0.bind (run row17503Orientation.signs 8 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a1))).map Grid.toRows)
private def box17503_12_gram1805_run8 : Option (Grid 11) := box17503_12_gram1805_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1805_run8_eq : (box17503_12_gram1805_run0.bind (run row17503Orientation.signs 8 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a1)) = box17503_12_gram1805_run8 := by decide +kernel

private def box17503_12_gram1805_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1805_run8.bind (run row17503Orientation.signs 8 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832549183))).map Grid.toRows)
private def box17503_12_gram1805_run16 : Option (Grid 11) := box17503_12_gram1805_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1805_run16_eq : (box17503_12_gram1805_run8.bind (run row17503Orientation.signs 8 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832549183)) = box17503_12_gram1805_run16 := by decide +kernel

private def box17503_12_gram1805_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1805_run16.bind (run row17503Orientation.signs 8 0x91a89183a251a941213093a891a8325491834251a941213093a891a83254))).map Grid.toRows)
private def box17503_12_gram1805_run24 : Option (Grid 11) := box17503_12_gram1805_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1805_run24_eq : (box17503_12_gram1805_run16.bind (run row17503Orientation.signs 8 0x91a89183a251a941213093a891a8325491834251a941213093a891a83254)) = box17503_12_gram1805_run24 := by decide +kernel

private def box17503_12_gram1805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1805_run24.bind (run row17503Orientation.signs 7 0x91a89183a251a941213093a891a8))).map Grid.toRows)
private def box17503_12_gram1805_run32 : Option (Grid 11) := box17503_12_gram1805_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1805_run32_eq : (box17503_12_gram1805_run24.bind (run row17503Orientation.signs 7 0x91a89183a251a941213093a891a8)) = box17503_12_gram1805_run32 := by decide +kernel

private theorem box17503_12_gram1805_run : box17503_12_gram1804_left.bind (run row17503Orientation.signs 39 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a851a8a2859183a381) = box17503_12_gram1805_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a851a8a2859183a381 box17503_12_gram1805_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a1 box17503_12_gram1805_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832549183 box17503_12_gram1805_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x91a89183a251a941213093a891a8325491834251a941213093a891a83254 box17503_12_gram1805_run24_eq (box17503_12_gram1805_run32_eq))))

private def box17503_12_gram1805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1805_run32 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1805_left : Option (Grid 11) := box17503_12_gram1805_leftRows.map Grid.ofRows
private theorem box17503_12_gram1805_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1805_run32 0 0 1 10 (131456694272336) false = box17503_12_gram1805_left := by decide +kernel

private def box17503_12_gram1805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1805_run32 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1805_right : Option (Grid 11) := box17503_12_gram1805_rightRows.map Grid.ofRows
private theorem box17503_12_gram1805_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1805_run32 0 0 1 10 (131456694272336) true = box17503_12_gram1805_right := by decide +kernel

private def box17503_12_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1805_left.bind (run row17503Orientation.signs 8 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a14381a2514251a94182a097a853a891a851a870a887a184a154a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram1806_run0 : Option (Grid 11) := box17503_12_gram1806_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1806_run0_eq : (box17503_12_gram1805_left.bind (run row17503Orientation.signs 8 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a14381a2514251a94182a097a853a891a851a870a887a184a154a1a381a081a251)) = box17503_12_gram1806_run0 := by decide +kernel

private def box17503_12_gram1806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1806_run0.bind (run row17503Orientation.signs 8 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a14381a2514251a94182a097a853a891a8))).map Grid.toRows)
private def box17503_12_gram1806_run8 : Option (Grid 11) := box17503_12_gram1806_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1806_run8_eq : (box17503_12_gram1806_run0.bind (run row17503Orientation.signs 8 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a14381a2514251a94182a097a853a891a8)) = box17503_12_gram1806_run8 := by decide +kernel

private def box17503_12_gram1806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1806_run8.bind (run row17503Orientation.signs 8 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a1))).map Grid.toRows)
private def box17503_12_gram1806_run16 : Option (Grid 11) := box17503_12_gram1806_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1806_run16_eq : (box17503_12_gram1806_run8.bind (run row17503Orientation.signs 8 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a1)) = box17503_12_gram1806_run16 := by decide +kernel

private def box17503_12_gram1806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1806_run16.bind (run row17503Orientation.signs 8 0x906290a89276928560727251a941954182a02130))).map Grid.toRows)
private def box17503_12_gram1806_run24 : Option (Grid 11) := box17503_12_gram1806_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1806_run24_eq : (box17503_12_gram1806_run16.bind (run row17503Orientation.signs 8 0x906290a89276928560727251a941954182a02130)) = box17503_12_gram1806_run24 := by decide +kernel

private def box17503_12_gram1806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1806_run24.bind (run row17503Orientation.signs 2 0x906290a8))).map Grid.toRows)
private def box17503_12_gram1806_run32 : Option (Grid 11) := box17503_12_gram1806_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1806_run32_eq : (box17503_12_gram1806_run24.bind (run row17503Orientation.signs 2 0x906290a8)) = box17503_12_gram1806_run32 := by decide +kernel

private theorem box17503_12_gram1806_run : box17503_12_gram1805_left.bind (run row17503Orientation.signs 34 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a14381a2514251a94182a097a853a891a851a870a887a184a154a1a381a081a251) = box17503_12_gram1806_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a14381a2514251a94182a097a853a891a851a870a887a184a154a1a381a081a251 box17503_12_gram1806_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a14381a2514251a94182a097a853a891a8 box17503_12_gram1806_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a1 box17503_12_gram1806_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x906290a89276928560727251a941954182a02130 box17503_12_gram1806_run24_eq (box17503_12_gram1806_run32_eq))))

def box17503_12_gram1806 : Tree 11 := .close 34 0x906290a89276928560727251a941954182a0213097a891a8729692853254954375a154a14381a2514251a94182a097a853a891a851a870a887a184a154a1a381a081a251
private theorem box17503_12_gram1806_checked : box17503_12_gram1806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1805_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1806_run (by decide +kernel)

private def box17503_12_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1805_right.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a8729692859183954354a14381a251a94182a0215097a893a853a851a870a850a84398918487a384a140a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1807_run0 : Option (Grid 11) := box17503_12_gram1807_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1807_run0_eq : (box17503_12_gram1805_right.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a8729692859183954354a14381a251a94182a0215097a893a853a851a870a850a84398918487a384a140a1a381a081a941)) = box17503_12_gram1807_run0 := by decide +kernel

private def box17503_12_gram1807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1807_run0.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a8729692859183954354a14381a251a94182a0215097a893a853a851a870a850a8))).map Grid.toRows)
private def box17503_12_gram1807_run8 : Option (Grid 11) := box17503_12_gram1807_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1807_run8_eq : (box17503_12_gram1807_run0.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a8729692859183954354a14381a251a94182a0215097a893a853a851a870a850a8)) = box17503_12_gram1807_run8 := by decide +kernel

private def box17503_12_gram1807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1807_run8.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a8729692859183954354a14381a251a941))).map Grid.toRows)
private def box17503_12_gram1807_run16 : Option (Grid 11) := box17503_12_gram1807_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1807_run16_eq : (box17503_12_gram1807_run8.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a8729692859183954354a14381a251a941)) = box17503_12_gram1807_run16 := by decide +kernel

private def box17503_12_gram1807_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1807_run16.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a8))).map Grid.toRows)
private def box17503_12_gram1807_run24 : Option (Grid 11) := box17503_12_gram1807_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1807_run24_eq : (box17503_12_gram1807_run16.bind (run row17503Orientation.signs 8 0x84104098906292856072954182a091a8)) = box17503_12_gram1807_run24 := by decide +kernel

private theorem box17503_12_gram1807_run : box17503_12_gram1805_right.bind (run row17503Orientation.signs 32 0x84104098906292856072954182a091a8729692859183954354a14381a251a94182a0215097a893a853a851a870a850a84398918487a384a140a1a381a081a941) = box17503_12_gram1807_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x84104098906292856072954182a091a8729692859183954354a14381a251a94182a0215097a893a853a851a870a850a84398918487a384a140a1a381a081a941 box17503_12_gram1807_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x84104098906292856072954182a091a8729692859183954354a14381a251a94182a0215097a893a853a851a870a850a8 box17503_12_gram1807_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x84104098906292856072954182a091a8729692859183954354a14381a251a941 box17503_12_gram1807_run16_eq (box17503_12_gram1807_run24_eq)))

def box17503_12_gram1807 : Tree 11 := .close 32 0x84104098906292856072954182a091a8729692859183954354a14381a251a94182a0215097a893a853a851a870a850a84398918487a384a140a1a381a081a941
private theorem box17503_12_gram1807_checked : box17503_12_gram1807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1805_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1807_run (by decide +kernel)

def box17503_12_gram1805 : Tree 11 := .split 39 0x91a89183a251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a851a8a2859183a381 1 10 (131456694272336) box17503_12_gram1806 box17503_12_gram1807
private theorem box17503_12_gram1805_checked : box17503_12_gram1805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1804_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1805_run box17503_12_gram1805_left_eq box17503_12_gram1805_right_eq box17503_12_gram1806_checked box17503_12_gram1807_checked

private def box17503_12_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1804_right.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a891a851a870a850a84398918387a184a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1808_run0 : Option (Grid 11) := box17503_12_gram1808_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run0_eq : (box17503_12_gram1804_right.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a891a851a870a850a84398918387a184a1a381a081a941)) = box17503_12_gram1808_run0 := by decide +kernel

private def box17503_12_gram1808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run0.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a891a851a870a8))).map Grid.toRows)
private def box17503_12_gram1808_run8 : Option (Grid 11) := box17503_12_gram1808_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run8_eq : (box17503_12_gram1808_run0.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a891a851a870a8)) = box17503_12_gram1808_run8 := by decide +kernel

private def box17503_12_gram1808_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run8.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832549183))).map Grid.toRows)
private def box17503_12_gram1808_run16 : Option (Grid 11) := box17503_12_gram1808_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run16_eq : (box17503_12_gram1808_run8.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832549183)) = box17503_12_gram1808_run16 := by decide +kernel

private def box17503_12_gram1808_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run16.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a83254))).map Grid.toRows)
private def box17503_12_gram1808_run24 : Option (Grid 11) := box17503_12_gram1808_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run24_eq : (box17503_12_gram1808_run16.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a83254)) = box17503_12_gram1808_run24 := by decide +kernel

private def box17503_12_gram1808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run24.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8))).map Grid.toRows)
private def box17503_12_gram1808_run32 : Option (Grid 11) := box17503_12_gram1808_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run32_eq : (box17503_12_gram1808_run24.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8)) = box17503_12_gram1808_run32 := by decide +kernel

private def box17503_12_gram1808_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run32.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a8))).map Grid.toRows)
private def box17503_12_gram1808_run40 : Option (Grid 11) := box17503_12_gram1808_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run40_eq : (box17503_12_gram1808_run32.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a8)) = box17503_12_gram1808_run40 := by decide +kernel

private def box17503_12_gram1808_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run40.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183))).map Grid.toRows)
private def box17503_12_gram1808_run48 : Option (Grid 11) := box17503_12_gram1808_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run48_eq : (box17503_12_gram1808_run40.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183)) = box17503_12_gram1808_run48 := by decide +kernel

private def box17503_12_gram1808_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run48.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251))).map Grid.toRows)
private def box17503_12_gram1808_run56 : Option (Grid 11) := box17503_12_gram1808_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run56_eq : (box17503_12_gram1808_run48.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251)) = box17503_12_gram1808_run56 := by decide +kernel

private def box17503_12_gram1808_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run56.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a9809580918060729062925195412130))).map Grid.toRows)
private def box17503_12_gram1808_run64 : Option (Grid 11) := box17503_12_gram1808_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run64_eq : (box17503_12_gram1808_run56.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a9809580918060729062925195412130)) = box17503_12_gram1808_run64 := by decide +kernel

private def box17503_12_gram1808_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run64.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541))).map Grid.toRows)
private def box17503_12_gram1808_run72 : Option (Grid 11) := box17503_12_gram1808_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run72_eq : (box17503_12_gram1808_run64.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541)) = box17503_12_gram1808_run72 := by decide +kernel

private def box17503_12_gram1808_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run72.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a8))).map Grid.toRows)
private def box17503_12_gram1808_run80 : Option (Grid 11) := box17503_12_gram1808_run80Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run80_eq : (box17503_12_gram1808_run72.bind (run row17503Orientation.signs 8 0x905295a1a9419231903132909180215095a893a8)) = box17503_12_gram1808_run80 := by decide +kernel

private def box17503_12_gram1808_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1808_run80.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_12_gram1808_run88 : Option (Grid 11) := box17503_12_gram1808_run88Rows.map Grid.ofRows
private theorem box17503_12_gram1808_run88_eq : (box17503_12_gram1808_run80.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_12_gram1808_run88 := by decide +kernel

private theorem box17503_12_gram1808_run : box17503_12_gram1804_right.bind (run row17503Orientation.signs 90 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a891a851a870a850a84398918387a184a1a381a081a941) = box17503_12_gram1808_run88 :=
  run_from_eq row17503Orientation.signs 8 82 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a891a851a870a850a84398918387a184a1a381a081a941 box17503_12_gram1808_run0_eq (run_from_eq row17503Orientation.signs 8 74 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a891a851a870a8 box17503_12_gram1808_run8_eq (run_from_eq row17503Orientation.signs 8 66 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a832549183 box17503_12_gram1808_run16_eq (run_from_eq row17503Orientation.signs 8 58 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a83254 box17503_12_gram1808_run24_eq (run_from_eq row17503Orientation.signs 8 50 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8 box17503_12_gram1808_run32_eq (run_from_eq row17503Orientation.signs 8 42 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a8 box17503_12_gram1808_run40_eq (run_from_eq row17503Orientation.signs 8 34 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183 box17503_12_gram1808_run48_eq (run_from_eq row17503Orientation.signs 8 26 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251 box17503_12_gram1808_run56_eq (run_from_eq row17503Orientation.signs 8 18 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a9809580918060729062925195412130 box17503_12_gram1808_run64_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541 box17503_12_gram1808_run72_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a1a9419231903132909180215095a893a8 box17503_12_gram1808_run80_eq (box17503_12_gram1808_run88_eq)))))))))))

def box17503_12_gram1808 : Tree 11 := .close 90 0x905295a1a9419231903132909180215095a893a890a850a8a09891a490629251a9419541a980958091806072906292519541213095a891a890a8729632546072a9814251a9419231213097a891a8729632549183a9814251a9419231213097a893a891a832549183a9814251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a14251a94193a853a891a851a870a850a84398918387a184a1a381a081a941
private theorem box17503_12_gram1808_checked : box17503_12_gram1808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1804_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1808_run (by decide +kernel)

def box17503_12_gram1804 : Tree 11 := .split 23 0x93a891a8a941918393a891a8a941918393a8a941918393a854a1a94151a8918487a3918384a1a381938143818031 8 10 (-19612408882595) box17503_12_gram1805 box17503_12_gram1808
private theorem box17503_12_gram1804_checked : box17503_12_gram1804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1803_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1804_run box17503_12_gram1804_left_eq box17503_12_gram1804_right_eq box17503_12_gram1805_checked box17503_12_gram1808_checked

private def box17503_12_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1803_right.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94154a1938151a89184918384a1a3818031))).map Grid.toRows)
private def box17503_12_gram1809_run0 : Option (Grid 11) := box17503_12_gram1809_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1809_run0_eq : (box17503_12_gram1803_right.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94154a1938151a89184918384a1a3818031)) = box17503_12_gram1809_run0 := by decide +kernel

private def box17503_12_gram1809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1809_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a941))).map Grid.toRows)
private def box17503_12_gram1809_run8 : Option (Grid 11) := box17503_12_gram1809_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1809_run8_eq : (box17503_12_gram1809_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a941)) = box17503_12_gram1809_run8 := by decide +kernel

private def box17503_12_gram1809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1809_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_12_gram1809_run16 : Option (Grid 11) := box17503_12_gram1809_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1809_run16_eq : (box17503_12_gram1809_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a8)) = box17503_12_gram1809_run16 := by decide +kernel

private def box17503_12_gram1809_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1809_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8))).map Grid.toRows)
private def box17503_12_gram1809_run24 : Option (Grid 11) := box17503_12_gram1809_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1809_run24_eq : (box17503_12_gram1809_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8)) = box17503_12_gram1809_run24 := by decide +kernel

private theorem box17503_12_gram1809_run : box17503_12_gram1803_right.bind (run row17503Orientation.signs 32 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94154a1938151a89184918384a1a3818031) = box17503_12_gram1809_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94154a1938151a89184918384a1a3818031 box17503_12_gram1809_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a941 box17503_12_gram1809_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a8 box17503_12_gram1809_run16_eq (box17503_12_gram1809_run24_eq)))

private def box17503_12_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1809_run24 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram1809_left : Option (Grid 11) := box17503_12_gram1809_leftRows.map Grid.ofRows
private theorem box17503_12_gram1809_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1809_run24 0 0 8 10 (-19612408882595) false = box17503_12_gram1809_left := by decide +kernel

private def box17503_12_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1809_run24 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram1809_right : Option (Grid 11) := box17503_12_gram1809_rightRows.map Grid.ofRows
private theorem box17503_12_gram1809_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1809_run24 0 0 8 10 (-19612408882595) true = box17503_12_gram1809_right := by decide +kernel

private def box17503_12_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1809_left.bind (run row17503Orientation.signs 8 0x93a8a94195a891a851a89183a381a941))).map Grid.toRows)
private def box17503_12_gram1810_run0 : Option (Grid 11) := box17503_12_gram1810_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1810_run0_eq : (box17503_12_gram1809_left.bind (run row17503Orientation.signs 8 0x93a8a94195a891a851a89183a381a941)) = box17503_12_gram1810_run0 := by decide +kernel

private theorem box17503_12_gram1810_run : box17503_12_gram1809_left.bind (run row17503Orientation.signs 8 0x93a8a94195a891a851a89183a381a941) = box17503_12_gram1810_run0 :=
  box17503_12_gram1810_run0_eq

private def box17503_12_gram1810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1810_run0 0 0 1 10 (131456694272336) false).map Grid.toRows)
private def box17503_12_gram1810_left : Option (Grid 11) := box17503_12_gram1810_leftRows.map Grid.ofRows
private theorem box17503_12_gram1810_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1810_run0 0 0 1 10 (131456694272336) false = box17503_12_gram1810_left := by decide +kernel

private def box17503_12_gram1810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1810_run0 0 0 1 10 (131456694272336) true).map Grid.toRows)
private def box17503_12_gram1810_right : Option (Grid 11) := box17503_12_gram1810_rightRows.map Grid.ofRows
private theorem box17503_12_gram1810_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1810_run0 0 0 1 10 (131456694272336) true = box17503_12_gram1810_right := by decide +kernel

private def box17503_12_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1810_left.bind (run row17503Orientation.signs 8 0x9052923195a890a8a941954191a8918354a1a941215093a891a851a850a8a081a941))).map Grid.toRows)
private def box17503_12_gram1811_run0 : Option (Grid 11) := box17503_12_gram1811_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1811_run0_eq : (box17503_12_gram1810_left.bind (run row17503Orientation.signs 8 0x9052923195a890a8a941954191a8918354a1a941215093a891a851a850a8a081a941)) = box17503_12_gram1811_run0 := by decide +kernel

private def box17503_12_gram1811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1811_run0.bind (run row17503Orientation.signs 8 0x9052923195a890a8a941954191a8918354a1))).map Grid.toRows)
private def box17503_12_gram1811_run8 : Option (Grid 11) := box17503_12_gram1811_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1811_run8_eq : (box17503_12_gram1811_run0.bind (run row17503Orientation.signs 8 0x9052923195a890a8a941954191a8918354a1)) = box17503_12_gram1811_run8 := by decide +kernel

private def box17503_12_gram1811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1811_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_12_gram1811_run16 : Option (Grid 11) := box17503_12_gram1811_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1811_run16_eq : (box17503_12_gram1811_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_12_gram1811_run16 := by decide +kernel

private theorem box17503_12_gram1811_run : box17503_12_gram1810_left.bind (run row17503Orientation.signs 17 0x9052923195a890a8a941954191a8918354a1a941215093a891a851a850a8a081a941) = box17503_12_gram1811_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9052923195a890a8a941954191a8918354a1a941215093a891a851a850a8a081a941 box17503_12_gram1811_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9052923195a890a8a941954191a8918354a1 box17503_12_gram1811_run8_eq (box17503_12_gram1811_run16_eq))

def box17503_12_gram1811 : Tree 11 := .close 17 0x9052923195a890a8a941954191a8918354a1a941215093a891a851a850a8a081a941
private theorem box17503_12_gram1811_checked : box17503_12_gram1811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1810_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1811_run (by decide +kernel)

private def box17503_12_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1810_right.bind (run row17503Orientation.signs 8 0x90529251215095a891a890a850a8a0985092905292a1a251a9419541215091a851a890a850a851a4918354a1a081a941))).map Grid.toRows)
private def box17503_12_gram1812_run0 : Option (Grid 11) := box17503_12_gram1812_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1812_run0_eq : (box17503_12_gram1810_right.bind (run row17503Orientation.signs 8 0x90529251215095a891a890a850a8a0985092905292a1a251a9419541215091a851a890a850a851a4918354a1a081a941)) = box17503_12_gram1812_run0 := by decide +kernel

private def box17503_12_gram1812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1812_run0.bind (run row17503Orientation.signs 8 0x90529251215095a891a890a850a8a0985092905292a1a251a9419541215091a8))).map Grid.toRows)
private def box17503_12_gram1812_run8 : Option (Grid 11) := box17503_12_gram1812_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1812_run8_eq : (box17503_12_gram1812_run0.bind (run row17503Orientation.signs 8 0x90529251215095a891a890a850a8a0985092905292a1a251a9419541215091a8)) = box17503_12_gram1812_run8 := by decide +kernel

private def box17503_12_gram1812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1812_run8.bind (run row17503Orientation.signs 8 0x90529251215095a891a890a850a8a098))).map Grid.toRows)
private def box17503_12_gram1812_run16 : Option (Grid 11) := box17503_12_gram1812_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1812_run16_eq : (box17503_12_gram1812_run8.bind (run row17503Orientation.signs 8 0x90529251215095a891a890a850a8a098)) = box17503_12_gram1812_run16 := by decide +kernel

private theorem box17503_12_gram1812_run : box17503_12_gram1810_right.bind (run row17503Orientation.signs 24 0x90529251215095a891a890a850a8a0985092905292a1a251a9419541215091a851a890a850a851a4918354a1a081a941) = box17503_12_gram1812_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90529251215095a891a890a850a8a0985092905292a1a251a9419541215091a851a890a850a851a4918354a1a081a941 box17503_12_gram1812_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90529251215095a891a890a850a8a0985092905292a1a251a9419541215091a8 box17503_12_gram1812_run8_eq (box17503_12_gram1812_run16_eq))

def box17503_12_gram1812 : Tree 11 := .close 24 0x90529251215095a891a890a850a8a0985092905292a1a251a9419541215091a851a890a850a851a4918354a1a081a941
private theorem box17503_12_gram1812_checked : box17503_12_gram1812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1810_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1812_run (by decide +kernel)

def box17503_12_gram1810 : Tree 11 := .split 8 0x93a8a94195a891a851a89183a381a941 1 10 (131456694272336) box17503_12_gram1811 box17503_12_gram1812
private theorem box17503_12_gram1810_checked : box17503_12_gram1810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1809_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1810_run box17503_12_gram1810_left_eq box17503_12_gram1810_right_eq box17503_12_gram1811_checked box17503_12_gram1812_checked

private def box17503_12_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1809_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941215095a893a853a891a851a850a8439887a38493918384a1a3814381a081a941))).map Grid.toRows)
private def box17503_12_gram1813_run0 : Option (Grid 11) := box17503_12_gram1813_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run0_eq : (box17503_12_gram1809_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941215095a893a853a891a851a850a8439887a38493918384a1a3814381a081a941)) = box17503_12_gram1813_run0 := by decide +kernel

private def box17503_12_gram1813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941215095a893a853a891a851a850a84398))).map Grid.toRows)
private def box17503_12_gram1813_run8 : Option (Grid 11) := box17503_12_gram1813_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run8_eq : (box17503_12_gram1813_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941215095a893a853a891a851a850a84398)) = box17503_12_gram1813_run8 := by decide +kernel

private def box17503_12_gram1813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941))).map Grid.toRows)
private def box17503_12_gram1813_run16 : Option (Grid 11) := box17503_12_gram1813_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run16_eq : (box17503_12_gram1813_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941)) = box17503_12_gram1813_run16 := by decide +kernel

private def box17503_12_gram1813_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a8))).map Grid.toRows)
private def box17503_12_gram1813_run24 : Option (Grid 11) := box17503_12_gram1813_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run24_eq : (box17503_12_gram1813_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a8)) = box17503_12_gram1813_run24 := by decide +kernel

private def box17503_12_gram1813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493))).map Grid.toRows)
private def box17503_12_gram1813_run32 : Option (Grid 11) := box17503_12_gram1813_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run32_eq : (box17503_12_gram1813_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493)) = box17503_12_gram1813_run32 := by decide +kernel

private def box17503_12_gram1813_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run32.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381))).map Grid.toRows)
private def box17503_12_gram1813_run40 : Option (Grid 11) := box17503_12_gram1813_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run40_eq : (box17503_12_gram1813_run32.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381)) = box17503_12_gram1813_run40 := by decide +kernel

private def box17503_12_gram1813_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run40.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a94195412130))).map Grid.toRows)
private def box17503_12_gram1813_run48 : Option (Grid 11) := box17503_12_gram1813_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run48_eq : (box17503_12_gram1813_run40.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a94195412130)) = box17503_12_gram1813_run48 := by decide +kernel

private def box17503_12_gram1813_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run48.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a9419541))).map Grid.toRows)
private def box17503_12_gram1813_run56 : Option (Grid 11) := box17503_12_gram1813_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run56_eq : (box17503_12_gram1813_run48.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a9419541)) = box17503_12_gram1813_run56 := by decide +kernel

private def box17503_12_gram1813_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run56.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a8))).map Grid.toRows)
private def box17503_12_gram1813_run64 : Option (Grid 11) := box17503_12_gram1813_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run64_eq : (box17503_12_gram1813_run56.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a8)) = box17503_12_gram1813_run64 := by decide +kernel

private def box17503_12_gram1813_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run64.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8))).map Grid.toRows)
private def box17503_12_gram1813_run72 : Option (Grid 11) := box17503_12_gram1813_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run72_eq : (box17503_12_gram1813_run64.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8)) = box17503_12_gram1813_run72 := by decide +kernel

private def box17503_12_gram1813_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run72.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a0989062))).map Grid.toRows)
private def box17503_12_gram1813_run80 : Option (Grid 11) := box17503_12_gram1813_run80Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run80_eq : (box17503_12_gram1813_run72.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a0989062)) = box17503_12_gram1813_run80 := by decide +kernel

private def box17503_12_gram1813_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1813_run80.bind (run row17503Orientation.signs 7 0x905295a192a1a251a941a290a980))).map Grid.toRows)
private def box17503_12_gram1813_run88 : Option (Grid 11) := box17503_12_gram1813_run88Rows.map Grid.ofRows
private theorem box17503_12_gram1813_run88_eq : (box17503_12_gram1813_run80.bind (run row17503Orientation.signs 7 0x905295a192a1a251a941a290a980)) = box17503_12_gram1813_run88 := by decide +kernel

private theorem box17503_12_gram1813_run : box17503_12_gram1809_right.bind (run row17503Orientation.signs 95 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941215095a893a853a891a851a850a8439887a38493918384a1a3814381a081a941) = box17503_12_gram1813_run88 :=
  run_from_eq row17503Orientation.signs 8 87 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941215095a893a853a891a851a850a8439887a38493918384a1a3814381a081a941 box17503_12_gram1813_run0_eq (run_from_eq row17503Orientation.signs 8 79 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941215095a893a853a891a851a850a84398 box17503_12_gram1813_run8_eq (run_from_eq row17503Orientation.signs 8 71 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941 box17503_12_gram1813_run16_eq (run_from_eq row17503Orientation.signs 8 63 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a8 box17503_12_gram1813_run24_eq (run_from_eq row17503Orientation.signs 8 55 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493 box17503_12_gram1813_run32_eq (run_from_eq row17503Orientation.signs 8 47 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381 box17503_12_gram1813_run40_eq (run_from_eq row17503Orientation.signs 8 39 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a94195412130 box17503_12_gram1813_run48_eq (run_from_eq row17503Orientation.signs 8 31 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a9419541 box17503_12_gram1813_run56_eq (run_from_eq row17503Orientation.signs 8 23 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a8 box17503_12_gram1813_run64_eq (run_from_eq row17503Orientation.signs 8 15 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8 box17503_12_gram1813_run72_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a0989062 box17503_12_gram1813_run80_eq (box17503_12_gram1813_run88_eq)))))))))))

def box17503_12_gram1813 : Tree 11 := .close 95 0x905295a192a1a251a941a290a9809180215095a891a890a850a8a098906292a1a251a941a290a980215090a850a8a0989183607290629251a941213093a891a872963254607292514251a941954191a872969183a3919251a9419541213097a893a891a83254918392a1a3914381a2514251a941213093a891a832548493918343814251a941213093a891a870a832548493918387a154a143814251a941215095a893a853a891a851a850a8439887a38493918384a1a3814381a081a941
private theorem box17503_12_gram1813_checked : box17503_12_gram1813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1809_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1813_run (by decide +kernel)

def box17503_12_gram1809 : Tree 11 := .split 32 0x93a891a8849391834381a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a89183a94154a1938151a89184918384a1a3818031 8 10 (-19612408882595) box17503_12_gram1810 box17503_12_gram1813
private theorem box17503_12_gram1809_checked : box17503_12_gram1809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1803_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1809_run box17503_12_gram1809_left_eq box17503_12_gram1809_right_eq box17503_12_gram1810_checked box17503_12_gram1813_checked

def box17503_12_gram1803 : Tree 11 := .split 1 0x84a1 1 8 (187740317091245) box17503_12_gram1804 box17503_12_gram1809
private theorem box17503_12_gram1803_checked : box17503_12_gram1803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1802_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1803_run box17503_12_gram1803_left_eq box17503_12_gram1803_right_eq box17503_12_gram1804_checked box17503_12_gram1809_checked

private def box17503_12_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1802_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_12_gram1814_run0 : Option (Grid 11) := box17503_12_gram1814_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1814_run0_eq : (box17503_12_gram1802_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_12_gram1814_run0 := by decide +kernel

private theorem box17503_12_gram1814_run : box17503_12_gram1802_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_12_gram1814_run0 :=
  box17503_12_gram1814_run0_eq

private def box17503_12_gram1814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1814_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1814_left : Option (Grid 11) := box17503_12_gram1814_leftRows.map Grid.ofRows
private theorem box17503_12_gram1814_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1814_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1814_left := by decide +kernel

private def box17503_12_gram1814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1814_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1814_right : Option (Grid 11) := box17503_12_gram1814_rightRows.map Grid.ofRows
private theorem box17503_12_gram1814_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1814_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1814_right := by decide +kernel

private def box17503_12_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1814_left.bind (run row17503Orientation.signs 3 0x438184a18031))).map Grid.toRows)
private def box17503_12_gram1815_run0 : Option (Grid 11) := box17503_12_gram1815_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1815_run0_eq : (box17503_12_gram1814_left.bind (run row17503Orientation.signs 3 0x438184a18031)) = box17503_12_gram1815_run0 := by decide +kernel

private theorem box17503_12_gram1815_run : box17503_12_gram1814_left.bind (run row17503Orientation.signs 3 0x438184a18031) = box17503_12_gram1815_run0 :=
  box17503_12_gram1815_run0_eq

private def box17503_12_gram1815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1815_run0 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1815_left : Option (Grid 11) := box17503_12_gram1815_leftRows.map Grid.ofRows
private theorem box17503_12_gram1815_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1815_run0 0 0 1 10 (143883837093418) false = box17503_12_gram1815_left := by decide +kernel

private def box17503_12_gram1815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1815_run0 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1815_right : Option (Grid 11) := box17503_12_gram1815_rightRows.map Grid.ofRows
private theorem box17503_12_gram1815_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1815_run0 0 0 1 10 (143883837093418) true = box17503_12_gram1815_right := by decide +kernel

private def box17503_12_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1815_left.bind (run row17503Orientation.signs 8 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254918393a84251a941918393a854a1a94153a851a843989184918384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1816_run0 : Option (Grid 11) := box17503_12_gram1816_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1816_run0_eq : (box17503_12_gram1815_left.bind (run row17503Orientation.signs 8 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254918393a84251a941918393a854a1a94153a851a843989184918384a1a381a081)) = box17503_12_gram1816_run0 := by decide +kernel

private def box17503_12_gram1816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1816_run0.bind (run row17503Orientation.signs 8 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254918393a84251a941918393a854a1a941))).map Grid.toRows)
private def box17503_12_gram1816_run8 : Option (Grid 11) := box17503_12_gram1816_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1816_run8_eq : (box17503_12_gram1816_run0.bind (run row17503Orientation.signs 8 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254918393a84251a941918393a854a1a941)) = box17503_12_gram1816_run8 := by decide +kernel

private def box17503_12_gram1816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1816_run8.bind (run row17503Orientation.signs 8 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254))).map Grid.toRows)
private def box17503_12_gram1816_run16 : Option (Grid 11) := box17503_12_gram1816_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1816_run16_eq : (box17503_12_gram1816_run8.bind (run row17503Orientation.signs 8 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254)) = box17503_12_gram1816_run16 := by decide +kernel

private def box17503_12_gram1816_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1816_run16.bind (run row17503Orientation.signs 8 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a83254))).map Grid.toRows)
private def box17503_12_gram1816_run24 : Option (Grid 11) := box17503_12_gram1816_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1816_run24_eq : (box17503_12_gram1816_run16.bind (run row17503Orientation.signs 8 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a83254)) = box17503_12_gram1816_run24 := by decide +kernel

private def box17503_12_gram1816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1816_run24.bind (run row17503Orientation.signs 8 0x91a89183a94182a093a891a89183a251a9412130))).map Grid.toRows)
private def box17503_12_gram1816_run32 : Option (Grid 11) := box17503_12_gram1816_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1816_run32_eq : (box17503_12_gram1816_run24.bind (run row17503Orientation.signs 8 0x91a89183a94182a093a891a89183a251a9412130)) = box17503_12_gram1816_run32 := by decide +kernel

private def box17503_12_gram1816_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1816_run32.bind (run row17503Orientation.signs 2 0x91a89183))).map Grid.toRows)
private def box17503_12_gram1816_run40 : Option (Grid 11) := box17503_12_gram1816_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1816_run40_eq : (box17503_12_gram1816_run32.bind (run row17503Orientation.signs 2 0x91a89183)) = box17503_12_gram1816_run40 := by decide +kernel

private theorem box17503_12_gram1816_run : box17503_12_gram1815_left.bind (run row17503Orientation.signs 42 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254918393a84251a941918393a854a1a94153a851a843989184918384a1a381a081) = box17503_12_gram1816_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254918393a84251a941918393a854a1a94153a851a843989184918384a1a381a081 box17503_12_gram1816_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254918393a84251a941918393a854a1a941 box17503_12_gram1816_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254 box17503_12_gram1816_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a83254 box17503_12_gram1816_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x91a89183a94182a093a891a89183a251a9412130 box17503_12_gram1816_run32_eq (box17503_12_gram1816_run40_eq)))))

private def box17503_12_gram1816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1816_run40 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram1816_left : Option (Grid 11) := box17503_12_gram1816_leftRows.map Grid.ofRows
private theorem box17503_12_gram1816_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1816_run40 0 0 8 10 (-19612408882595) false = box17503_12_gram1816_left := by decide +kernel

private def box17503_12_gram1816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1816_run40 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram1816_right : Option (Grid 11) := box17503_12_gram1816_rightRows.map Grid.ofRows
private theorem box17503_12_gram1816_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1816_run40 0 0 8 10 (-19612408882595) true = box17503_12_gram1816_right := by decide +kernel

private def box17503_12_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1816_left.bind (run row17503Orientation.signs 8 0x8410409890629285607282a0729695434381a25192519541215097a895a853a891a851a870a850a8928587a384a140a1a381a081a9419541))).map Grid.toRows)
private def box17503_12_gram1817_run0 : Option (Grid 11) := box17503_12_gram1817_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1817_run0_eq : (box17503_12_gram1816_left.bind (run row17503Orientation.signs 8 0x8410409890629285607282a0729695434381a25192519541215097a895a853a891a851a870a850a8928587a384a140a1a381a081a9419541)) = box17503_12_gram1817_run0 := by decide +kernel

private def box17503_12_gram1817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1817_run0.bind (run row17503Orientation.signs 8 0x8410409890629285607282a0729695434381a25192519541215097a895a853a891a851a870a850a8))).map Grid.toRows)
private def box17503_12_gram1817_run8 : Option (Grid 11) := box17503_12_gram1817_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1817_run8_eq : (box17503_12_gram1817_run0.bind (run row17503Orientation.signs 8 0x8410409890629285607282a0729695434381a25192519541215097a895a853a891a851a870a850a8)) = box17503_12_gram1817_run8 := by decide +kernel

private def box17503_12_gram1817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1817_run8.bind (run row17503Orientation.signs 8 0x8410409890629285607282a0729695434381a25192519541))).map Grid.toRows)
private def box17503_12_gram1817_run16 : Option (Grid 11) := box17503_12_gram1817_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1817_run16_eq : (box17503_12_gram1817_run8.bind (run row17503Orientation.signs 8 0x8410409890629285607282a0729695434381a25192519541)) = box17503_12_gram1817_run16 := by decide +kernel

private def box17503_12_gram1817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1817_run16.bind (run row17503Orientation.signs 4 0x8410409890629285))).map Grid.toRows)
private def box17503_12_gram1817_run24 : Option (Grid 11) := box17503_12_gram1817_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1817_run24_eq : (box17503_12_gram1817_run16.bind (run row17503Orientation.signs 4 0x8410409890629285)) = box17503_12_gram1817_run24 := by decide +kernel

private theorem box17503_12_gram1817_run : box17503_12_gram1816_left.bind (run row17503Orientation.signs 28 0x8410409890629285607282a0729695434381a25192519541215097a895a853a891a851a870a850a8928587a384a140a1a381a081a9419541) = box17503_12_gram1817_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8410409890629285607282a0729695434381a25192519541215097a895a853a891a851a870a850a8928587a384a140a1a381a081a9419541 box17503_12_gram1817_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8410409890629285607282a0729695434381a25192519541215097a895a853a891a851a870a850a8 box17503_12_gram1817_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8410409890629285607282a0729695434381a25192519541 box17503_12_gram1817_run16_eq (box17503_12_gram1817_run24_eq)))

def box17503_12_gram1817 : Tree 11 := .close 28 0x8410409890629285607282a0729695434381a25192519541215097a895a853a891a851a870a850a8928587a384a140a1a381a081a9419541
private theorem box17503_12_gram1817_checked : box17503_12_gram1817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1816_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1817_run (by decide +kernel)

private def box17503_12_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1816_right.bind (run row17503Orientation.signs 8 0x4098809440939062925140519541213093a891a890a832546054918354a16571a94195a875a893a853a891a851a850a8928587a340a1a381a0819541))).map Grid.toRows)
private def box17503_12_gram1818_run0 : Option (Grid 11) := box17503_12_gram1818_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1818_run0_eq : (box17503_12_gram1816_right.bind (run row17503Orientation.signs 8 0x4098809440939062925140519541213093a891a890a832546054918354a16571a94195a875a893a853a891a851a850a8928587a340a1a381a0819541)) = box17503_12_gram1818_run0 := by decide +kernel

private def box17503_12_gram1818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1818_run0.bind (run row17503Orientation.signs 8 0x4098809440939062925140519541213093a891a890a832546054918354a16571a94195a875a893a853a891a8))).map Grid.toRows)
private def box17503_12_gram1818_run8 : Option (Grid 11) := box17503_12_gram1818_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1818_run8_eq : (box17503_12_gram1818_run0.bind (run row17503Orientation.signs 8 0x4098809440939062925140519541213093a891a890a832546054918354a16571a94195a875a893a853a891a8)) = box17503_12_gram1818_run8 := by decide +kernel

private def box17503_12_gram1818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1818_run8.bind (run row17503Orientation.signs 8 0x4098809440939062925140519541213093a891a890a8325460549183))).map Grid.toRows)
private def box17503_12_gram1818_run16 : Option (Grid 11) := box17503_12_gram1818_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1818_run16_eq : (box17503_12_gram1818_run8.bind (run row17503Orientation.signs 8 0x4098809440939062925140519541213093a891a890a8325460549183)) = box17503_12_gram1818_run16 := by decide +kernel

private def box17503_12_gram1818_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1818_run16.bind (run row17503Orientation.signs 6 0x409880944093906292514051))).map Grid.toRows)
private def box17503_12_gram1818_run24 : Option (Grid 11) := box17503_12_gram1818_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1818_run24_eq : (box17503_12_gram1818_run16.bind (run row17503Orientation.signs 6 0x409880944093906292514051)) = box17503_12_gram1818_run24 := by decide +kernel

private theorem box17503_12_gram1818_run : box17503_12_gram1816_right.bind (run row17503Orientation.signs 30 0x4098809440939062925140519541213093a891a890a832546054918354a16571a94195a875a893a853a891a851a850a8928587a340a1a381a0819541) = box17503_12_gram1818_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4098809440939062925140519541213093a891a890a832546054918354a16571a94195a875a893a853a891a851a850a8928587a340a1a381a0819541 box17503_12_gram1818_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4098809440939062925140519541213093a891a890a832546054918354a16571a94195a875a893a853a891a8 box17503_12_gram1818_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4098809440939062925140519541213093a891a890a8325460549183 box17503_12_gram1818_run16_eq (box17503_12_gram1818_run24_eq)))

def box17503_12_gram1818 : Tree 11 := .close 30 0x4098809440939062925140519541213093a891a890a832546054918354a16571a94195a875a893a853a891a851a850a8928587a340a1a381a0819541
private theorem box17503_12_gram1818_checked : box17503_12_gram1818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1816_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1818_run (by decide +kernel)

def box17503_12_gram1816 : Tree 11 := .split 42 0x91a89183a94182a093a891a89183a251a941213091a832544251a941213093a891a8325491834251a941213093a891a8a9413254918393a84251a941918393a854a1a94153a851a843989184918384a1a381a081 8 10 (-19612408882595) box17503_12_gram1817 box17503_12_gram1818
private theorem box17503_12_gram1816_checked : box17503_12_gram1816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1815_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1816_run box17503_12_gram1816_left_eq box17503_12_gram1816_right_eq box17503_12_gram1817_checked box17503_12_gram1818_checked

private def box17503_12_gram1819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1815_right.bind (run row17503Orientation.signs 8 0x93a851a454a143815081a251a94151a851a49184918384a154a1a381))).map Grid.toRows)
private def box17503_12_gram1819_run0 : Option (Grid 11) := box17503_12_gram1819_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1819_run0_eq : (box17503_12_gram1815_right.bind (run row17503Orientation.signs 8 0x93a851a454a143815081a251a94151a851a49184918384a154a1a381)) = box17503_12_gram1819_run0 := by decide +kernel

private def box17503_12_gram1819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1819_run0.bind (run row17503Orientation.signs 6 0x93a851a454a143815081a251))).map Grid.toRows)
private def box17503_12_gram1819_run8 : Option (Grid 11) := box17503_12_gram1819_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1819_run8_eq : (box17503_12_gram1819_run0.bind (run row17503Orientation.signs 6 0x93a851a454a143815081a251)) = box17503_12_gram1819_run8 := by decide +kernel

private theorem box17503_12_gram1819_run : box17503_12_gram1815_right.bind (run row17503Orientation.signs 14 0x93a851a454a143815081a251a94151a851a49184918384a154a1a381) = box17503_12_gram1819_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a851a454a143815081a251a94151a851a49184918384a154a1a381 box17503_12_gram1819_run0_eq (box17503_12_gram1819_run8_eq)

private def box17503_12_gram1819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1819_run8 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram1819_left : Option (Grid 11) := box17503_12_gram1819_leftRows.map Grid.ofRows
private theorem box17503_12_gram1819_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1819_run8 0 0 8 10 (-19612408882595) false = box17503_12_gram1819_left := by decide +kernel

private def box17503_12_gram1819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1819_run8 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram1819_right : Option (Grid 11) := box17503_12_gram1819_rightRows.map Grid.ofRows
private theorem box17503_12_gram1819_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1819_run8 0 0 8 10 (-19612408882595) true = box17503_12_gram1819_right := by decide +kernel

private def box17503_12_gram1820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1819_left.bind (run row17503Orientation.signs 8 0x905250a19541a0419180409892859183905282a093a890a89285954354a14381a251a94182a0215095a893a853a851a850a8a2859184918384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1820_run0 : Option (Grid 11) := box17503_12_gram1820_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1820_run0_eq : (box17503_12_gram1819_left.bind (run row17503Orientation.signs 8 0x905250a19541a0419180409892859183905282a093a890a89285954354a14381a251a94182a0215095a893a853a851a850a8a2859184918384a1a381a081)) = box17503_12_gram1820_run0 := by decide +kernel

private def box17503_12_gram1820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1820_run0.bind (run row17503Orientation.signs 8 0x905250a19541a0419180409892859183905282a093a890a89285954354a14381a251a94182a0215095a893a853a8))).map Grid.toRows)
private def box17503_12_gram1820_run8 : Option (Grid 11) := box17503_12_gram1820_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1820_run8_eq : (box17503_12_gram1820_run0.bind (run row17503Orientation.signs 8 0x905250a19541a0419180409892859183905282a093a890a89285954354a14381a251a94182a0215095a893a853a8)) = box17503_12_gram1820_run8 := by decide +kernel

private def box17503_12_gram1820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1820_run8.bind (run row17503Orientation.signs 8 0x905250a19541a0419180409892859183905282a093a890a89285954354a1))).map Grid.toRows)
private def box17503_12_gram1820_run16 : Option (Grid 11) := box17503_12_gram1820_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1820_run16_eq : (box17503_12_gram1820_run8.bind (run row17503Orientation.signs 8 0x905250a19541a0419180409892859183905282a093a890a89285954354a1)) = box17503_12_gram1820_run16 := by decide +kernel

private def box17503_12_gram1820_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1820_run16.bind (run row17503Orientation.signs 7 0x905250a19541a041918040989285))).map Grid.toRows)
private def box17503_12_gram1820_run24 : Option (Grid 11) := box17503_12_gram1820_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1820_run24_eq : (box17503_12_gram1820_run16.bind (run row17503Orientation.signs 7 0x905250a19541a041918040989285)) = box17503_12_gram1820_run24 := by decide +kernel

private theorem box17503_12_gram1820_run : box17503_12_gram1819_left.bind (run row17503Orientation.signs 31 0x905250a19541a0419180409892859183905282a093a890a89285954354a14381a251a94182a0215095a893a853a851a850a8a2859184918384a1a381a081) = box17503_12_gram1820_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905250a19541a0419180409892859183905282a093a890a89285954354a14381a251a94182a0215095a893a853a851a850a8a2859184918384a1a381a081 box17503_12_gram1820_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905250a19541a0419180409892859183905282a093a890a89285954354a14381a251a94182a0215095a893a853a8 box17503_12_gram1820_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905250a19541a0419180409892859183905282a093a890a89285954354a1 box17503_12_gram1820_run16_eq (box17503_12_gram1820_run24_eq)))

def box17503_12_gram1820 : Tree 11 := .close 31 0x905250a19541a0419180409892859183905282a093a890a89285954354a14381a251a94182a0215095a893a853a851a850a8a2859184918384a1a381a081
private theorem box17503_12_gram1820_checked : box17503_12_gram1820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1819_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1820_run (by decide +kernel)

private def box17503_12_gram1821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1819_right.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a4605454a165714051a941954182a075a851a850a84398a285918487a3918384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1821_run0 : Option (Grid 11) := box17503_12_gram1821_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1821_run0_eq : (box17503_12_gram1819_right.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a4605454a165714051a941954182a075a851a850a84398a285918487a3918384a1a381a081)) = box17503_12_gram1821_run0 := by decide +kernel

private def box17503_12_gram1821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1821_run0.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a4605454a165714051a941954182a075a851a850a8))).map Grid.toRows)
private def box17503_12_gram1821_run8 : Option (Grid 11) := box17503_12_gram1821_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1821_run8_eq : (box17503_12_gram1821_run0.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a4605454a165714051a941954182a075a851a850a8)) = box17503_12_gram1821_run8 := by decide +kernel

private def box17503_12_gram1821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1821_run8.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a4605454a1))).map Grid.toRows)
private def box17503_12_gram1821_run16 : Option (Grid 11) := box17503_12_gram1821_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1821_run16_eq : (box17503_12_gram1821_run8.bind (run row17503Orientation.signs 8 0x809440939062405193a890a8928551a4605454a1)) = box17503_12_gram1821_run16 := by decide +kernel

private def box17503_12_gram1821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1821_run16.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_12_gram1821_run24 : Option (Grid 11) := box17503_12_gram1821_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1821_run24_eq : (box17503_12_gram1821_run16.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_12_gram1821_run24 := by decide +kernel

private theorem box17503_12_gram1821_run : box17503_12_gram1819_right.bind (run row17503Orientation.signs 26 0x809440939062405193a890a8928551a4605454a165714051a941954182a075a851a850a84398a285918487a3918384a1a381a081) = box17503_12_gram1821_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809440939062405193a890a8928551a4605454a165714051a941954182a075a851a850a84398a285918487a3918384a1a381a081 box17503_12_gram1821_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809440939062405193a890a8928551a4605454a165714051a941954182a075a851a850a8 box17503_12_gram1821_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809440939062405193a890a8928551a4605454a1 box17503_12_gram1821_run16_eq (box17503_12_gram1821_run24_eq)))

def box17503_12_gram1821 : Tree 11 := .close 26 0x809440939062405193a890a8928551a4605454a165714051a941954182a075a851a850a84398a285918487a3918384a1a381a081
private theorem box17503_12_gram1821_checked : box17503_12_gram1821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1819_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1821_run (by decide +kernel)

def box17503_12_gram1819 : Tree 11 := .split 14 0x93a851a454a143815081a251a94151a851a49184918384a154a1a381 8 10 (-19612408882595) box17503_12_gram1820 box17503_12_gram1821
private theorem box17503_12_gram1819_checked : box17503_12_gram1819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1815_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1819_run box17503_12_gram1819_left_eq box17503_12_gram1819_right_eq box17503_12_gram1820_checked box17503_12_gram1821_checked

def box17503_12_gram1815 : Tree 11 := .split 3 0x438184a18031 1 10 (143883837093418) box17503_12_gram1816 box17503_12_gram1819
private theorem box17503_12_gram1815_checked : box17503_12_gram1815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1814_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1815_run box17503_12_gram1815_left_eq box17503_12_gram1815_right_eq box17503_12_gram1816_checked box17503_12_gram1819_checked

private def box17503_12_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1814_right.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8a941918393a8a941918393a8a94191a882a554a1a25151a884a1a38150818031))).map Grid.toRows)
private def box17503_12_gram1822_run0 : Option (Grid 11) := box17503_12_gram1822_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1822_run0_eq : (box17503_12_gram1814_right.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8a941918393a8a941918393a8a94191a882a554a1a25151a884a1a38150818031)) = box17503_12_gram1822_run0 := by decide +kernel

private def box17503_12_gram1822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1822_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8a941918393a8a941918393a8a94191a8))).map Grid.toRows)
private def box17503_12_gram1822_run8 : Option (Grid 11) := box17503_12_gram1822_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1822_run8_eq : (box17503_12_gram1822_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8a941918393a8a941918393a8a94191a8)) = box17503_12_gram1822_run8 := by decide +kernel

private def box17503_12_gram1822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1822_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8))).map Grid.toRows)
private def box17503_12_gram1822_run16 : Option (Grid 11) := box17503_12_gram1822_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1822_run16_eq : (box17503_12_gram1822_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8)) = box17503_12_gram1822_run16 := by decide +kernel

private def box17503_12_gram1822_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1822_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8))).map Grid.toRows)
private def box17503_12_gram1822_run24 : Option (Grid 11) := box17503_12_gram1822_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1822_run24_eq : (box17503_12_gram1822_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8)) = box17503_12_gram1822_run24 := by decide +kernel

private def box17503_12_gram1822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1822_run24.bind (run row17503Orientation.signs 6 0x93a891a8849391834381a941))).map Grid.toRows)
private def box17503_12_gram1822_run32 : Option (Grid 11) := box17503_12_gram1822_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1822_run32_eq : (box17503_12_gram1822_run24.bind (run row17503Orientation.signs 6 0x93a891a8849391834381a941)) = box17503_12_gram1822_run32 := by decide +kernel

private theorem box17503_12_gram1822_run : box17503_12_gram1814_right.bind (run row17503Orientation.signs 38 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8a941918393a8a941918393a8a94191a882a554a1a25151a884a1a38150818031) = box17503_12_gram1822_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8a941918393a8a941918393a8a94191a882a554a1a25151a884a1a38150818031 box17503_12_gram1822_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8a941918393a8a941918393a8a94191a8 box17503_12_gram1822_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8 box17503_12_gram1822_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8 box17503_12_gram1822_run24_eq (box17503_12_gram1822_run32_eq))))

private def box17503_12_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1822_run32 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1822_left : Option (Grid 11) := box17503_12_gram1822_leftRows.map Grid.ofRows
private theorem box17503_12_gram1822_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1822_run32 0 0 1 10 (143883837093418) false = box17503_12_gram1822_left := by decide +kernel

private def box17503_12_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1822_run32 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1822_right : Option (Grid 11) := box17503_12_gram1822_rightRows.map Grid.ofRows
private theorem box17503_12_gram1822_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1822_run32 0 0 1 10 (143883837093418) true = box17503_12_gram1822_right := by decide +kernel

private def box17503_12_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1822_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a853a891a851a890a8439892858493918384a154a140a1a3814381a081a9419541))).map Grid.toRows)
private def box17503_12_gram1823_run0 : Option (Grid 11) := box17503_12_gram1823_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1823_run0_eq : (box17503_12_gram1822_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a853a891a851a890a8439892858493918384a154a140a1a3814381a081a9419541)) = box17503_12_gram1823_run0 := by decide +kernel

private def box17503_12_gram1823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1823_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a853a891a851a890a84398928584939183))).map Grid.toRows)
private def box17503_12_gram1823_run8 : Option (Grid 11) := box17503_12_gram1823_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1823_run8_eq : (box17503_12_gram1823_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a853a891a851a890a84398928584939183)) = box17503_12_gram1823_run8 := by decide +kernel

private def box17503_12_gram1823_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1823_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a8))).map Grid.toRows)
private def box17503_12_gram1823_run16 : Option (Grid 11) := box17503_12_gram1823_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1823_run16_eq : (box17503_12_gram1823_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a8)) = box17503_12_gram1823_run16 := by decide +kernel

private def box17503_12_gram1823_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1823_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918093a891a890a84098))).map Grid.toRows)
private def box17503_12_gram1823_run24 : Option (Grid 11) := box17503_12_gram1823_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1823_run24_eq : (box17503_12_gram1823_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918093a891a890a84098)) = box17503_12_gram1823_run24 := by decide +kernel

private def box17503_12_gram1823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1823_run24.bind (run row17503Orientation.signs 6 0x90844093905250a140a14381))).map Grid.toRows)
private def box17503_12_gram1823_run32 : Option (Grid 11) := box17503_12_gram1823_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1823_run32_eq : (box17503_12_gram1823_run24.bind (run row17503Orientation.signs 6 0x90844093905250a140a14381)) = box17503_12_gram1823_run32 := by decide +kernel

private theorem box17503_12_gram1823_run : box17503_12_gram1822_left.bind (run row17503Orientation.signs 38 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a853a891a851a890a8439892858493918384a154a140a1a3814381a081a9419541) = box17503_12_gram1823_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a853a891a851a890a8439892858493918384a154a140a1a3814381a081a9419541 box17503_12_gram1823_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a853a891a851a890a84398928584939183 box17503_12_gram1823_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a8 box17503_12_gram1823_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x90844093905250a140a143819541a0418490918093a891a890a84098 box17503_12_gram1823_run24_eq (box17503_12_gram1823_run32_eq))))

def box17503_12_gram1823 : Tree 11 := .close 38 0x90844093905250a140a143819541a0418490918093a891a890a840988493905254a14381a9419541503193a853a891a851a890a8439892858493918384a154a140a1a3814381a081a9419541
private theorem box17503_12_gram1823_checked : box17503_12_gram1823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1822_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1823_run (by decide +kernel)

private def box17503_12_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1822_right.bind (run row17503Orientation.signs 8 0x843043104098905250819541503153a851a8928551a484a154a140a1a0819541))).map Grid.toRows)
private def box17503_12_gram1824_run0 : Option (Grid 11) := box17503_12_gram1824_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1824_run0_eq : (box17503_12_gram1822_right.bind (run row17503Orientation.signs 8 0x843043104098905250819541503153a851a8928551a484a154a140a1a0819541)) = box17503_12_gram1824_run0 := by decide +kernel

private def box17503_12_gram1824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1824_run0.bind (run row17503Orientation.signs 8 0x843043104098905250819541503153a8))).map Grid.toRows)
private def box17503_12_gram1824_run8 : Option (Grid 11) := box17503_12_gram1824_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1824_run8_eq : (box17503_12_gram1824_run0.bind (run row17503Orientation.signs 8 0x843043104098905250819541503153a8)) = box17503_12_gram1824_run8 := by decide +kernel

private theorem box17503_12_gram1824_run : box17503_12_gram1822_right.bind (run row17503Orientation.signs 16 0x843043104098905250819541503153a851a8928551a484a154a140a1a0819541) = box17503_12_gram1824_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x843043104098905250819541503153a851a8928551a484a154a140a1a0819541 box17503_12_gram1824_run0_eq (box17503_12_gram1824_run8_eq)

def box17503_12_gram1824 : Tree 11 := .close 16 0x843043104098905250819541503153a851a8928551a484a154a140a1a0819541
private theorem box17503_12_gram1824_checked : box17503_12_gram1824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1822_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1824_run (by decide +kernel)

def box17503_12_gram1822 : Tree 11 := .split 38 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a8a94191a8a941918393a8a941918393a8a94191a882a554a1a25151a884a1a38150818031 1 10 (143883837093418) box17503_12_gram1823 box17503_12_gram1824
private theorem box17503_12_gram1822_checked : box17503_12_gram1822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1814_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1822_run box17503_12_gram1822_left_eq box17503_12_gram1822_right_eq box17503_12_gram1823_checked box17503_12_gram1824_checked

def box17503_12_gram1814 : Tree 11 := .split 2 0x91a451a4 1 8 (187740317091245) box17503_12_gram1815 box17503_12_gram1822
private theorem box17503_12_gram1814_checked : box17503_12_gram1814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1802_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1814_run box17503_12_gram1814_left_eq box17503_12_gram1814_right_eq box17503_12_gram1815_checked box17503_12_gram1822_checked

def box17503_12_gram1802 : Tree 11 := .split 2 0x903195a8 1 10 (137670265682877) box17503_12_gram1803 box17503_12_gram1814
theorem box17503_12_gram1802_checked : box17503_12_gram1802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1801_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1802_run box17503_12_gram1802_left_eq box17503_12_gram1802_right_eq box17503_12_gram1803_checked box17503_12_gram1814_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
