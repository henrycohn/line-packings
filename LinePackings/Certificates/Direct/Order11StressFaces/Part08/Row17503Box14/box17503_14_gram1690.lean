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
private def box17503_14_gram1690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1680_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_14_gram1690_run0 : Option (Grid 11) := box17503_14_gram1690_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1690_run0_eq : (box17503_14_gram1680_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_14_gram1690_run0 := by decide +kernel

private theorem box17503_14_gram1690_run : box17503_14_gram1680_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_14_gram1690_run0 :=
  box17503_14_gram1690_run0_eq

private def box17503_14_gram1690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1690_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1690_left : Option (Grid 11) := box17503_14_gram1690_leftRows.map Grid.ofRows
private theorem box17503_14_gram1690_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1690_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1690_left := by decide +kernel

private def box17503_14_gram1690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1690_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1690_right : Option (Grid 11) := box17503_14_gram1690_rightRows.map Grid.ofRows
private theorem box17503_14_gram1690_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1690_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1690_right := by decide +kernel

private def box17503_14_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1690_left.bind (run row17503Orientation.signs 8 0x954354a1438153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_14_gram1691_run0 : Option (Grid 11) := box17503_14_gram1691_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1691_run0_eq : (box17503_14_gram1690_left.bind (run row17503Orientation.signs 8 0x954354a1438153a851a884a1a38193818031)) = box17503_14_gram1691_run0 := by decide +kernel

private def box17503_14_gram1691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1691_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_14_gram1691_run8 : Option (Grid 11) := box17503_14_gram1691_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1691_run8_eq : (box17503_14_gram1691_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_14_gram1691_run8 := by decide +kernel

private theorem box17503_14_gram1691_run : box17503_14_gram1690_left.bind (run row17503Orientation.signs 9 0x954354a1438153a851a884a1a38193818031) = box17503_14_gram1691_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a1438153a851a884a1a38193818031 box17503_14_gram1691_run0_eq (box17503_14_gram1691_run8_eq)

private def box17503_14_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1691_run8 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1691_left : Option (Grid 11) := box17503_14_gram1691_leftRows.map Grid.ofRows
private theorem box17503_14_gram1691_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1691_run8 0 0 1 10 (145188335813993) false = box17503_14_gram1691_left := by decide +kernel

private def box17503_14_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1691_run8 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1691_right : Option (Grid 11) := box17503_14_gram1691_rightRows.map Grid.ofRows
private theorem box17503_14_gram1691_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1691_run8 0 0 1 10 (145188335813993) true = box17503_14_gram1691_right := by decide +kernel

private def box17503_14_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1691_left.bind (run row17503Orientation.signs 8 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a893a8a285a94382a093a8a285a943438182a093a850a8a94384a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram1692_run0 : Option (Grid 11) := box17503_14_gram1692_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1692_run0_eq : (box17503_14_gram1691_left.bind (run row17503Orientation.signs 8 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a893a8a285a94382a093a8a285a943438182a093a850a8a94384a1a381a081a251)) = box17503_14_gram1692_run0 := by decide +kernel

private def box17503_14_gram1692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1692_run0.bind (run row17503Orientation.signs 8 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a893a8a285a94382a093a8a285a9434381))).map Grid.toRows)
private def box17503_14_gram1692_run8 : Option (Grid 11) := box17503_14_gram1692_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1692_run8_eq : (box17503_14_gram1692_run0.bind (run row17503Orientation.signs 8 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a893a8a285a94382a093a8a285a9434381)) = box17503_14_gram1692_run8 := by decide +kernel

private def box17503_14_gram1692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1692_run8.bind (run row17503Orientation.signs 8 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a8))).map Grid.toRows)
private def box17503_14_gram1692_run16 : Option (Grid 11) := box17503_14_gram1692_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1692_run16_eq : (box17503_14_gram1692_run8.bind (run row17503Orientation.signs 8 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a8)) = box17503_14_gram1692_run16 := by decide +kernel

private def box17503_14_gram1692_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1692_run16.bind (run row17503Orientation.signs 8 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180))).map Grid.toRows)
private def box17503_14_gram1692_run24 : Option (Grid 11) := box17503_14_gram1692_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1692_run24_eq : (box17503_14_gram1692_run16.bind (run row17503Orientation.signs 8 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180)) = box17503_14_gram1692_run24 := by decide +kernel

private def box17503_14_gram1692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1692_run24.bind (run row17503Orientation.signs 8 0x95a893a8a9419180905295a8a9419180905295a8a9419180))).map Grid.toRows)
private def box17503_14_gram1692_run32 : Option (Grid 11) := box17503_14_gram1692_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1692_run32_eq : (box17503_14_gram1692_run24.bind (run row17503Orientation.signs 8 0x95a893a8a9419180905295a8a9419180905295a8a9419180)) = box17503_14_gram1692_run32 := by decide +kernel

private def box17503_14_gram1692_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1692_run32.bind (run row17503Orientation.signs 4 0x95a893a8a9419180))).map Grid.toRows)
private def box17503_14_gram1692_run40 : Option (Grid 11) := box17503_14_gram1692_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1692_run40_eq : (box17503_14_gram1692_run32.bind (run row17503Orientation.signs 4 0x95a893a8a9419180)) = box17503_14_gram1692_run40 := by decide +kernel

private theorem box17503_14_gram1692_run : box17503_14_gram1691_left.bind (run row17503Orientation.signs 44 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a893a8a285a94382a093a8a285a943438182a093a850a8a94384a1a381a081a251) = box17503_14_gram1692_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a893a8a285a94382a093a8a285a943438182a093a850a8a94384a1a381a081a251 box17503_14_gram1692_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a893a8a285a94382a093a8a285a9434381 box17503_14_gram1692_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a8 box17503_14_gram1692_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180 box17503_14_gram1692_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x95a893a8a9419180905295a8a9419180905295a8a9419180 box17503_14_gram1692_run32_eq (box17503_14_gram1692_run40_eq)))))

private def box17503_14_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1692_run40 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1692_left : Option (Grid 11) := box17503_14_gram1692_leftRows.map Grid.ofRows
private theorem box17503_14_gram1692_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1692_run40 0 0 8 10 (-83546809029229) false = box17503_14_gram1692_left := by decide +kernel

private def box17503_14_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1692_run40 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1692_right : Option (Grid 11) := box17503_14_gram1692_rightRows.map Grid.ofRows
private theorem box17503_14_gram1692_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1692_run40 0 0 8 10 (-83546809029229) true = box17503_14_gram1692_right := by decide +kernel

private def box17503_14_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1692_left.bind (run row17503Orientation.signs 8 0x8094409390a2a941a280918082a98295a285a943905292a1438182a0213032a995a893a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1693_run0 : Option (Grid 11) := box17503_14_gram1693_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1693_run0_eq : (box17503_14_gram1692_left.bind (run row17503Orientation.signs 8 0x8094409390a2a941a280918082a98295a285a943905292a1438182a0213032a995a893a8a285a94384a140a1a381a081)) = box17503_14_gram1693_run0 := by decide +kernel

private def box17503_14_gram1693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1693_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a941a280918082a98295a285a943905292a1438182a0213032a9))).map Grid.toRows)
private def box17503_14_gram1693_run8 : Option (Grid 11) := box17503_14_gram1693_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1693_run8_eq : (box17503_14_gram1693_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a941a280918082a98295a285a943905292a1438182a0213032a9)) = box17503_14_gram1693_run8 := by decide +kernel

private def box17503_14_gram1693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1693_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a941a280918082a98295))).map Grid.toRows)
private def box17503_14_gram1693_run16 : Option (Grid 11) := box17503_14_gram1693_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1693_run16_eq : (box17503_14_gram1693_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a941a280918082a98295)) = box17503_14_gram1693_run16 := by decide +kernel

private theorem box17503_14_gram1693_run : box17503_14_gram1692_left.bind (run row17503Orientation.signs 24 0x8094409390a2a941a280918082a98295a285a943905292a1438182a0213032a995a893a8a285a94384a140a1a381a081) = box17503_14_gram1693_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094409390a2a941a280918082a98295a285a943905292a1438182a0213032a995a893a8a285a94384a140a1a381a081 box17503_14_gram1693_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094409390a2a941a280918082a98295a285a943905292a1438182a0213032a9 box17503_14_gram1693_run8_eq (box17503_14_gram1693_run16_eq))

def box17503_14_gram1693 : Tree 11 := .close 24 0x8094409390a2a941a280918082a98295a285a943905292a1438182a0213032a995a893a8a285a94384a140a1a381a081
private theorem box17503_14_gram1693_checked : box17503_14_gram1693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1692_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1693_run (by decide +kernel)

private def box17503_14_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1692_right.bind (run row17503Orientation.signs 8 0x8094409390a292a1a251a9419180213032a993a851a8a28591849084a943905284a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1694_run0 : Option (Grid 11) := box17503_14_gram1694_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1694_run0_eq : (box17503_14_gram1692_right.bind (run row17503Orientation.signs 8 0x8094409390a292a1a251a9419180213032a993a851a8a28591849084a943905284a140a1a381a08182a0)) = box17503_14_gram1694_run0 := by decide +kernel

private def box17503_14_gram1694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1694_run0.bind (run row17503Orientation.signs 8 0x8094409390a292a1a251a9419180213032a993a851a8a2859184))).map Grid.toRows)
private def box17503_14_gram1694_run8 : Option (Grid 11) := box17503_14_gram1694_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1694_run8_eq : (box17503_14_gram1694_run0.bind (run row17503Orientation.signs 8 0x8094409390a292a1a251a9419180213032a993a851a8a2859184)) = box17503_14_gram1694_run8 := by decide +kernel

private def box17503_14_gram1694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1694_run8.bind (run row17503Orientation.signs 5 0x8094409390a292a1a251))).map Grid.toRows)
private def box17503_14_gram1694_run16 : Option (Grid 11) := box17503_14_gram1694_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1694_run16_eq : (box17503_14_gram1694_run8.bind (run row17503Orientation.signs 5 0x8094409390a292a1a251)) = box17503_14_gram1694_run16 := by decide +kernel

private theorem box17503_14_gram1694_run : box17503_14_gram1692_right.bind (run row17503Orientation.signs 21 0x8094409390a292a1a251a9419180213032a993a851a8a28591849084a943905284a140a1a381a08182a0) = box17503_14_gram1694_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094409390a292a1a251a9419180213032a993a851a8a28591849084a943905284a140a1a381a08182a0 box17503_14_gram1694_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094409390a292a1a251a9419180213032a993a851a8a2859184 box17503_14_gram1694_run8_eq (box17503_14_gram1694_run16_eq))

def box17503_14_gram1694 : Tree 11 := .close 21 0x8094409390a292a1a251a9419180213032a993a851a8a28591849084a943905284a140a1a381a08182a0
private theorem box17503_14_gram1694_checked : box17503_14_gram1694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1692_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1694_run (by decide +kernel)

def box17503_14_gram1692 : Tree 11 := .split 44 0x95a893a8a9419180905295a8a9419180905295a8a9419180905295a8a9419180905292a190819180321095a8a943905292a1908121a095a893a8a285a94382a093a8a285a943438182a093a850a8a94384a1a381a081a251 8 10 (-83546809029229) box17503_14_gram1693 box17503_14_gram1694
private theorem box17503_14_gram1692_checked : box17503_14_gram1692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1691_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1692_run box17503_14_gram1692_left_eq box17503_14_gram1692_right_eq box17503_14_gram1693_checked box17503_14_gram1694_checked

private def box17503_14_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1691_right.bind (run row17503Orientation.signs 8 0x93a8a943a25182a021a093a8a94360529381438191a850a891a4718387a184a154a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram1695_run0 : Option (Grid 11) := box17503_14_gram1695_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1695_run0_eq : (box17503_14_gram1691_right.bind (run row17503Orientation.signs 8 0x93a8a943a25182a021a093a8a94360529381438191a850a891a4718387a184a154a1a381a081a251)) = box17503_14_gram1695_run0 := by decide +kernel

private def box17503_14_gram1695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1695_run0.bind (run row17503Orientation.signs 8 0x93a8a943a25182a021a093a8a94360529381438191a850a8))).map Grid.toRows)
private def box17503_14_gram1695_run8 : Option (Grid 11) := box17503_14_gram1695_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1695_run8_eq : (box17503_14_gram1695_run0.bind (run row17503Orientation.signs 8 0x93a8a943a25182a021a093a8a94360529381438191a850a8)) = box17503_14_gram1695_run8 := by decide +kernel

private def box17503_14_gram1695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1695_run8.bind (run row17503Orientation.signs 4 0x93a8a943a25182a0))).map Grid.toRows)
private def box17503_14_gram1695_run16 : Option (Grid 11) := box17503_14_gram1695_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1695_run16_eq : (box17503_14_gram1695_run8.bind (run row17503Orientation.signs 4 0x93a8a943a25182a0)) = box17503_14_gram1695_run16 := by decide +kernel

private theorem box17503_14_gram1695_run : box17503_14_gram1691_right.bind (run row17503Orientation.signs 20 0x93a8a943a25182a021a093a8a94360529381438191a850a891a4718387a184a154a1a381a081a251) = box17503_14_gram1695_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a8a943a25182a021a093a8a94360529381438191a850a891a4718387a184a154a1a381a081a251 box17503_14_gram1695_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a943a25182a021a093a8a94360529381438191a850a8 box17503_14_gram1695_run8_eq (box17503_14_gram1695_run16_eq))

private def box17503_14_gram1695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1695_run16 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1695_left : Option (Grid 11) := box17503_14_gram1695_leftRows.map Grid.ofRows
private theorem box17503_14_gram1695_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1695_run16 0 0 8 10 (-83546809029229) false = box17503_14_gram1695_left := by decide +kernel

private def box17503_14_gram1695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1695_run16 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1695_right : Option (Grid 11) := box17503_14_gram1695_rightRows.map Grid.ofRows
private theorem box17503_14_gram1695_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1695_run16 0 0 8 10 (-83546809029229) true = box17503_14_gram1695_right := by decide +kernel

private def box17503_14_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1695_left.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a0648095a893a853a891a851a850a886a7a28591a47183a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1696_run0 : Option (Grid 11) := box17503_14_gram1696_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1696_run0_eq : (box17503_14_gram1695_left.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a0648095a893a853a891a851a850a886a7a28591a47183a94387a184a140a1a381a081)) = box17503_14_gram1696_run0 := by decide +kernel

private def box17503_14_gram1696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1696_run0.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a0648095a893a853a891a851a850a886a7a285))).map Grid.toRows)
private def box17503_14_gram1696_run8 : Option (Grid 11) := box17503_14_gram1696_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1696_run8_eq : (box17503_14_gram1696_run0.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a0648095a893a853a891a851a850a886a7a285)) = box17503_14_gram1696_run8 := by decide +kernel

private def box17503_14_gram1696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1696_run8.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a06480))).map Grid.toRows)
private def box17503_14_gram1696_run16 : Option (Grid 11) := box17503_14_gram1696_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1696_run16_eq : (box17503_14_gram1696_run8.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a06480)) = box17503_14_gram1696_run16 := by decide +kernel

private def box17503_14_gram1696_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1696_run16.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a1))).map Grid.toRows)
private def box17503_14_gram1696_run24 : Option (Grid 11) := box17503_14_gram1696_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1696_run24_eq : (box17503_14_gram1696_run16.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a1)) = box17503_14_gram1696_run24 := by decide +kernel

private def box17503_14_gram1696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1696_run24.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120))).map Grid.toRows)
private def box17503_14_gram1696_run32 : Option (Grid 11) := box17503_14_gram1696_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1696_run32_eq : (box17503_14_gram1696_run24.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120)) = box17503_14_gram1696_run32 := by decide +kernel

private def box17503_14_gram1696_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1696_run32.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a2717261))).map Grid.toRows)
private def box17503_14_gram1696_run40 : Option (Grid 11) := box17503_14_gram1696_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1696_run40_eq : (box17503_14_gram1696_run32.bind (run row17503Orientation.signs 8 0x6073706370926092976290526052504292a190816571a2717261)) = box17503_14_gram1696_run40 := by decide +kernel

private def box17503_14_gram1696_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1696_run40.bind (run row17503Orientation.signs 5 0x60737063709260929762))).map Grid.toRows)
private def box17503_14_gram1696_run48 : Option (Grid 11) := box17503_14_gram1696_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1696_run48_eq : (box17503_14_gram1696_run40.bind (run row17503Orientation.signs 5 0x60737063709260929762)) = box17503_14_gram1696_run48 := by decide +kernel

private theorem box17503_14_gram1696_run : box17503_14_gram1695_left.bind (run row17503Orientation.signs 53 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a0648095a893a853a891a851a850a886a7a28591a47183a94387a184a140a1a381a081) = box17503_14_gram1696_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a0648095a893a853a891a851a850a886a7a28591a47183a94387a184a140a1a381a081 box17503_14_gram1696_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a0648095a893a853a891a851a850a886a7a285 box17503_14_gram1696_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a06480 box17503_14_gram1696_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a1 box17503_14_gram1696_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120 box17503_14_gram1696_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x6073706370926092976290526052504292a190816571a2717261 box17503_14_gram1696_run40_eq (box17503_14_gram1696_run48_eq))))))

def box17503_14_gram1696 : Tree 11 := .close 53 0x6073706370926092976290526052504292a190816571a27172616351a251725165212180824021306120321032a8429682956194a943605275a154a192a14381a251425182a021a0648095a893a853a891a851a850a886a7a28591a47183a94387a184a140a1a381a081
private theorem box17503_14_gram1696_checked : box17503_14_gram1696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1695_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1696_run (by decide +kernel)

private def box17503_14_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1695_right.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0648064a995a893a851a850a886a7a28591a487a3a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1697_run0 : Option (Grid 11) := box17503_14_gram1697_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1697_run0_eq : (box17503_14_gram1695_right.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0648064a995a893a851a850a886a7a28591a487a3a94384a140a1a381a08182a0)) = box17503_14_gram1697_run0 := by decide +kernel

private def box17503_14_gram1697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1697_run0.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0648064a995a893a851a850a886a7a285))).map Grid.toRows)
private def box17503_14_gram1697_run8 : Option (Grid 11) := box17503_14_gram1697_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1697_run8_eq : (box17503_14_gram1697_run0.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0648064a995a893a851a850a886a7a285)) = box17503_14_gram1697_run8 := by decide +kernel

private def box17503_14_gram1697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1697_run8.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0))).map Grid.toRows)
private def box17503_14_gram1697_run16 : Option (Grid 11) := box17503_14_gram1697_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1697_run16_eq : (box17503_14_gram1697_run8.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0)) = box17503_14_gram1697_run16 := by decide +kernel

private def box17503_14_gram1697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1697_run16.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a943904390526052))).map Grid.toRows)
private def box17503_14_gram1697_run24 : Option (Grid 11) := box17503_14_gram1697_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1697_run24_eq : (box17503_14_gram1697_run16.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a943904390526052)) = box17503_14_gram1697_run24 := by decide +kernel

private def box17503_14_gram1697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1697_run24.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285))).map Grid.toRows)
private def box17503_14_gram1697_run32 : Option (Grid 11) := box17503_14_gram1697_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1697_run32_eq : (box17503_14_gram1697_run24.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285)) = box17503_14_gram1697_run32 := by decide +kernel

private def box17503_14_gram1697_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1697_run32.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a28091802180824032404230))).map Grid.toRows)
private def box17503_14_gram1697_run40 : Option (Grid 11) := box17503_14_gram1697_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1697_run40_eq : (box17503_14_gram1697_run32.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a27172617251a28091802180824032404230)) = box17503_14_gram1697_run40 := by decide +kernel

private def box17503_14_gram1697_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1697_run40.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a271))).map Grid.toRows)
private def box17503_14_gram1697_run48 : Option (Grid 11) := box17503_14_gram1697_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1697_run48_eq : (box17503_14_gram1697_run40.bind (run row17503Orientation.signs 8 0x107370a27192a0927092976290525042a932973292a19081a271)) = box17503_14_gram1697_run48 := by decide +kernel

private def box17503_14_gram1697_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1697_run48.bind (run row17503Orientation.signs 5 0x107370a27192a0927092))).map Grid.toRows)
private def box17503_14_gram1697_run56 : Option (Grid 11) := box17503_14_gram1697_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1697_run56_eq : (box17503_14_gram1697_run48.bind (run row17503Orientation.signs 5 0x107370a27192a0927092)) = box17503_14_gram1697_run56 := by decide +kernel

private theorem box17503_14_gram1697_run : box17503_14_gram1695_right.bind (run row17503Orientation.signs 61 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0648064a995a893a851a850a886a7a28591a487a3a94384a140a1a381a08182a0) = box17503_14_gram1697_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0648064a995a893a851a850a886a7a28591a487a3a94384a140a1a381a08182a0 box17503_14_gram1697_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0648064a995a893a851a850a886a7a285 box17503_14_gram1697_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0 box17503_14_gram1697_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a943904390526052 box17503_14_gram1697_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285 box17503_14_gram1697_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x107370a27192a0927092976290525042a932973292a19081a27172617251a28091802180824032404230 box17503_14_gram1697_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x107370a27192a0927092976290525042a932973292a19081a271 box17503_14_gram1697_run48_eq (box17503_14_gram1697_run56_eq)))))))

def box17503_14_gram1697 : Tree 11 := .close 61 0x107370a27192a0927092976290525042a932973292a19081a27172617251a280918021808240324042302130612082a932a993a842968295a285928591a461947183a94390439052605275a154a192a14381a251425182a021a0648064a995a893a851a850a886a7a28591a487a3a94384a140a1a381a08182a0
private theorem box17503_14_gram1697_checked : box17503_14_gram1697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1695_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1697_run (by decide +kernel)

def box17503_14_gram1695 : Tree 11 := .split 20 0x93a8a943a25182a021a093a8a94360529381438191a850a891a4718387a184a154a1a381a081a251 8 10 (-83546809029229) box17503_14_gram1696 box17503_14_gram1697
private theorem box17503_14_gram1695_checked : box17503_14_gram1695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1691_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1695_run box17503_14_gram1695_left_eq box17503_14_gram1695_right_eq box17503_14_gram1696_checked box17503_14_gram1697_checked

def box17503_14_gram1691 : Tree 11 := .split 9 0x954354a1438153a851a884a1a38193818031 1 10 (145188335813993) box17503_14_gram1692 box17503_14_gram1695
private theorem box17503_14_gram1691_checked : box17503_14_gram1691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1690_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1691_run box17503_14_gram1691_left_eq box17503_14_gram1691_right_eq box17503_14_gram1692_checked box17503_14_gram1695_checked

private def box17503_14_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1690_right.bind (run row17503Orientation.signs 8 0x954354a153a851a8718387a150a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_14_gram1698_run0 : Option (Grid 11) := box17503_14_gram1698_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1698_run0_eq : (box17503_14_gram1690_right.bind (run row17503Orientation.signs 8 0x954354a153a851a8718387a150a1a38193814381a08184318031)) = box17503_14_gram1698_run0 := by decide +kernel

private def box17503_14_gram1698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1698_run0.bind (run row17503Orientation.signs 5 0x954354a153a851a87183))).map Grid.toRows)
private def box17503_14_gram1698_run8 : Option (Grid 11) := box17503_14_gram1698_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1698_run8_eq : (box17503_14_gram1698_run0.bind (run row17503Orientation.signs 5 0x954354a153a851a87183)) = box17503_14_gram1698_run8 := by decide +kernel

private theorem box17503_14_gram1698_run : box17503_14_gram1690_right.bind (run row17503Orientation.signs 13 0x954354a153a851a8718387a150a1a38193814381a08184318031) = box17503_14_gram1698_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x954354a153a851a8718387a150a1a38193814381a08184318031 box17503_14_gram1698_run0_eq (box17503_14_gram1698_run8_eq)

private def box17503_14_gram1698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1698_run8 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram1698_left : Option (Grid 11) := box17503_14_gram1698_leftRows.map Grid.ofRows
private theorem box17503_14_gram1698_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1698_run8 0 0 1 10 (145188335813993) false = box17503_14_gram1698_left := by decide +kernel

private def box17503_14_gram1698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1698_run8 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram1698_right : Option (Grid 11) := box17503_14_gram1698_rightRows.map Grid.ofRows
private theorem box17503_14_gram1698_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1698_run8 0 0 1 10 (145188335813993) true = box17503_14_gram1698_right := by decide +kernel

private def box17503_14_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1698_left.bind (run row17503Orientation.signs 7 0x4381a251215051a850a884a1a081))).map Grid.toRows)
private def box17503_14_gram1699_run0 : Option (Grid 11) := box17503_14_gram1699_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1699_run0_eq : (box17503_14_gram1698_left.bind (run row17503Orientation.signs 7 0x4381a251215051a850a884a1a081)) = box17503_14_gram1699_run0 := by decide +kernel

private theorem box17503_14_gram1699_run : box17503_14_gram1698_left.bind (run row17503Orientation.signs 7 0x4381a251215051a850a884a1a081) = box17503_14_gram1699_run0 :=
  box17503_14_gram1699_run0_eq

private def box17503_14_gram1699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1699_run0 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1699_left : Option (Grid 11) := box17503_14_gram1699_leftRows.map Grid.ofRows
private theorem box17503_14_gram1699_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1699_run0 0 0 8 10 (-83546809029229) false = box17503_14_gram1699_left := by decide +kernel

private def box17503_14_gram1699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1699_run0 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1699_right : Option (Grid 11) := box17503_14_gram1699_rightRows.map Grid.ofRows
private theorem box17503_14_gram1699_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1699_run0 0 0 8 10 (-83546809029229) true = box17503_14_gram1699_right := by decide +kernel

private def box17503_14_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1699_left.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a19081a251a941215095a853a891a851a850a886a77183a94387a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1700_run0 : Option (Grid 11) := box17503_14_gram1700_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1700_run0_eq : (box17503_14_gram1699_left.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a19081a251a941215095a853a891a851a850a886a77183a94387a140a1a381a081)) = box17503_14_gram1700_run0 := by decide +kernel

private def box17503_14_gram1700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1700_run0.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a19081a251a941215095a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram1700_run8 : Option (Grid 11) := box17503_14_gram1700_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1700_run8_eq : (box17503_14_gram1700_run0.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a19081a251a941215095a853a891a851a8)) = box17503_14_gram1700_run8 := by decide +kernel

private def box17503_14_gram1700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1700_run8.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a1))).map Grid.toRows)
private def box17503_14_gram1700_run16 : Option (Grid 11) := box17503_14_gram1700_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1700_run16_eq : (box17503_14_gram1700_run8.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a1)) = box17503_14_gram1700_run16 := by decide +kernel

private def box17503_14_gram1700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1700_run16.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351))).map Grid.toRows)
private def box17503_14_gram1700_run24 : Option (Grid 11) := box17503_14_gram1700_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1700_run24_eq : (box17503_14_gram1700_run16.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351)) = box17503_14_gram1700_run24 := by decide +kernel

private def box17503_14_gram1700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1700_run24.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a8))).map Grid.toRows)
private def box17503_14_gram1700_run32 : Option (Grid 11) := box17503_14_gram1700_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1700_run32_eq : (box17503_14_gram1700_run24.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a8)) = box17503_14_gram1700_run32 := by decide +kernel

private def box17503_14_gram1700_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1700_run32.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a285))).map Grid.toRows)
private def box17503_14_gram1700_run40 : Option (Grid 11) := box17503_14_gram1700_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1700_run40_eq : (box17503_14_gram1700_run32.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a285)) = box17503_14_gram1700_run40 := by decide +kernel

private def box17503_14_gram1700_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1700_run40.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521))).map Grid.toRows)
private def box17503_14_gram1700_run48 : Option (Grid 11) := box17503_14_gram1700_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1700_run48_eq : (box17503_14_gram1700_run40.bind (run row17503Orientation.signs 8 0x9062605260816571869061206194605450929052605292a16451a2516521)) = box17503_14_gram1700_run48 := by decide +kernel

private def box17503_14_gram1700_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1700_run48.bind (run row17503Orientation.signs 7 0x9062605260816571869061206194))).map Grid.toRows)
private def box17503_14_gram1700_run56 : Option (Grid 11) := box17503_14_gram1700_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1700_run56_eq : (box17503_14_gram1700_run48.bind (run row17503Orientation.signs 7 0x9062605260816571869061206194)) = box17503_14_gram1700_run56 := by decide +kernel

private theorem box17503_14_gram1700_run : box17503_14_gram1699_left.bind (run row17503Orientation.signs 63 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a19081a251a941215095a853a891a851a850a886a77183a94387a140a1a381a081) = box17503_14_gram1700_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a19081a251a941215095a853a891a851a850a886a77183a94387a140a1a381a081 box17503_14_gram1700_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a19081a251a941215095a853a891a851a8 box17503_14_gram1700_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a1 box17503_14_gram1700_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351 box17503_14_gram1700_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a8 box17503_14_gram1700_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a285 box17503_14_gram1700_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x9062605260816571869061206194605450929052605292a16451a2516521 box17503_14_gram1700_run48_eq (box17503_14_gram1700_run56_eq)))))))

def box17503_14_gram1700 : Tree 11 := .close 63 0x9062605260816571869061206194605450929052605292a16451a2516521502121306120321032a882a58295a2856194605292a1a25164802130321032a865988295a2855043605292a165714351a25121a095a882a5829575a154a192a19081a251a941215095a853a891a851a850a886a77183a94387a140a1a381a081
private theorem box17503_14_gram1700_checked : box17503_14_gram1700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1699_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1700_run (by decide +kernel)

private def box17503_14_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1699_right.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a887a5a94375a192a14381a25121a093a891a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1701_run0 : Option (Grid 11) := box17503_14_gram1701_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1701_run0_eq : (box17503_14_gram1699_right.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a887a5a94375a192a14381a25121a093a891a851a850a8a94384a140a1a381a081)) = box17503_14_gram1701_run0 := by decide +kernel

private def box17503_14_gram1701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1701_run0.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a887a5a94375a192a14381a25121a093a8))).map Grid.toRows)
private def box17503_14_gram1701_run8 : Option (Grid 11) := box17503_14_gram1701_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1701_run8_eq : (box17503_14_gram1701_run0.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a887a5a94375a192a14381a25121a093a8)) = box17503_14_gram1701_run8 := by decide +kernel

private def box17503_14_gram1701_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1701_run8.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a8))).map Grid.toRows)
private def box17503_14_gram1701_run16 : Option (Grid 11) := box17503_14_gram1701_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1701_run16_eq : (box17503_14_gram1701_run8.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a8)) = box17503_14_gram1701_run16 := by decide +kernel

private def box17503_14_gram1701_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1701_run16.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a8))).map Grid.toRows)
private def box17503_14_gram1701_run24 : Option (Grid 11) := box17503_14_gram1701_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1701_run24_eq : (box17503_14_gram1701_run16.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a8)) = box17503_14_gram1701_run24 := by decide +kernel

private def box17503_14_gram1701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1701_run24.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a1))).map Grid.toRows)
private def box17503_14_gram1701_run32 : Option (Grid 11) := box17503_14_gram1701_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1701_run32_eq : (box17503_14_gram1701_run24.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a1)) = box17503_14_gram1701_run32 := by decide +kernel

private def box17503_14_gram1701_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1701_run32.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8))).map Grid.toRows)
private def box17503_14_gram1701_run40 : Option (Grid 11) := box17503_14_gram1701_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1701_run40_eq : (box17503_14_gram1701_run32.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8)) = box17503_14_gram1701_run40 := by decide +kernel

private def box17503_14_gram1701_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1701_run40.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a25172518231))).map Grid.toRows)
private def box17503_14_gram1701_run48 : Option (Grid 11) := box17503_14_gram1701_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1701_run48_eq : (box17503_14_gram1701_run40.bind (run row17503Orientation.signs 8 0x217661946492648291729762865292a142a172616451a25172518231)) = box17503_14_gram1701_run48 := by decide +kernel

private def box17503_14_gram1701_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1701_run48.bind (run row17503Orientation.signs 6 0x217661946492648291729762))).map Grid.toRows)
private def box17503_14_gram1701_run56 : Option (Grid 11) := box17503_14_gram1701_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1701_run56_eq : (box17503_14_gram1701_run48.bind (run row17503Orientation.signs 6 0x217661946492648291729762)) = box17503_14_gram1701_run56 := by decide +kernel

private theorem box17503_14_gram1701_run : box17503_14_gram1699_right.bind (run row17503Orientation.signs 62 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a887a5a94375a192a14381a25121a093a891a851a850a8a94384a140a1a381a081) = box17503_14_gram1701_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a887a5a94375a192a14381a25121a093a891a851a850a8a94384a140a1a381a081 box17503_14_gram1701_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a887a5a94375a192a14381a25121a093a8 box17503_14_gram1701_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a8 box17503_14_gram1701_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a8 box17503_14_gram1701_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a1 box17503_14_gram1701_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8 box17503_14_gram1701_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x217661946492648291729762865292a142a172616451a25172518231 box17503_14_gram1701_run48_eq (box17503_14_gram1701_run56_eq)))))))

def box17503_14_gram1701 : Tree 11 := .close 62 0x217661946492648291729762865292a142a172616451a2517251823165218490918021306120321082a932a8429682a58295a28561949052605275a192a1a25150212130321064a995a832a882a582957183a943a25121a095a893a887a5a94375a192a14381a25121a093a891a851a850a8a94384a140a1a381a081
private theorem box17503_14_gram1701_checked : box17503_14_gram1701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1699_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1701_run (by decide +kernel)

def box17503_14_gram1699 : Tree 11 := .split 7 0x4381a251215051a850a884a1a081 8 10 (-83546809029229) box17503_14_gram1700 box17503_14_gram1701
private theorem box17503_14_gram1699_checked : box17503_14_gram1699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1698_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1699_run box17503_14_gram1699_left_eq box17503_14_gram1699_right_eq box17503_14_gram1700_checked box17503_14_gram1701_checked

private def box17503_14_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1698_right.bind (run row17503Orientation.signs 8 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a995a891a451a454a1a94191a851a850a891a451a4718387a154a1a081a941a031))).map Grid.toRows)
private def box17503_14_gram1702_run0 : Option (Grid 11) := box17503_14_gram1702_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1702_run0_eq : (box17503_14_gram1698_right.bind (run row17503Orientation.signs 8 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a995a891a451a454a1a94191a851a850a891a451a4718387a154a1a081a941a031)) = box17503_14_gram1702_run0 := by decide +kernel

private def box17503_14_gram1702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1702_run0.bind (run row17503Orientation.signs 8 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a995a891a451a454a1a94191a851a850a8))).map Grid.toRows)
private def box17503_14_gram1702_run8 : Option (Grid 11) := box17503_14_gram1702_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1702_run8_eq : (box17503_14_gram1702_run0.bind (run row17503Orientation.signs 8 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a995a891a451a454a1a94191a851a850a8)) = box17503_14_gram1702_run8 := by decide +kernel

private def box17503_14_gram1702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1702_run8.bind (run row17503Orientation.signs 8 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a9))).map Grid.toRows)
private def box17503_14_gram1702_run16 : Option (Grid 11) := box17503_14_gram1702_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1702_run16_eq : (box17503_14_gram1702_run8.bind (run row17503Orientation.signs 8 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a9)) = box17503_14_gram1702_run16 := by decide +kernel

private def box17503_14_gram1702_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1702_run16.bind (run row17503Orientation.signs 8 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a285))).map Grid.toRows)
private def box17503_14_gram1702_run24 : Option (Grid 11) := box17503_14_gram1702_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1702_run24_eq : (box17503_14_gram1702_run16.bind (run row17503Orientation.signs 8 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a285)) = box17503_14_gram1702_run24 := by decide +kernel

private def box17503_14_gram1702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1702_run24.bind (run row17503Orientation.signs 8 0xa25121a08295a285605292a1a25121a095a88295))).map Grid.toRows)
private def box17503_14_gram1702_run32 : Option (Grid 11) := box17503_14_gram1702_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1702_run32_eq : (box17503_14_gram1702_run24.bind (run row17503Orientation.signs 8 0xa25121a08295a285605292a1a25121a095a88295)) = box17503_14_gram1702_run32 := by decide +kernel

private def box17503_14_gram1702_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1702_run32.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_14_gram1702_run40 : Option (Grid 11) := box17503_14_gram1702_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1702_run40_eq : (box17503_14_gram1702_run32.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_14_gram1702_run40 := by decide +kernel

private theorem box17503_14_gram1702_run : box17503_14_gram1698_right.bind (run row17503Orientation.signs 42 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a995a891a451a454a1a94191a851a850a891a451a4718387a154a1a081a941a031) = box17503_14_gram1702_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a995a891a451a454a1a94191a851a850a891a451a4718387a154a1a081a941a031 box17503_14_gram1702_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a995a891a451a454a1a94191a851a850a8 box17503_14_gram1702_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a9 box17503_14_gram1702_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a285 box17503_14_gram1702_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a08295a285605292a1a25121a095a88295 box17503_14_gram1702_run32_eq (box17503_14_gram1702_run40_eq)))))

private def box17503_14_gram1702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1702_run40 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1702_left : Option (Grid 11) := box17503_14_gram1702_leftRows.map Grid.ofRows
private theorem box17503_14_gram1702_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1702_run40 0 0 8 10 (-83546809029229) false = box17503_14_gram1702_left := by decide +kernel

private def box17503_14_gram1702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1702_run40 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1702_right : Option (Grid 11) := box17503_14_gram1702_rightRows.map Grid.ofRows
private theorem box17503_14_gram1702_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1702_run40 0 0 8 10 (-83546809029229) true = box17503_14_gram1702_right := by decide +kernel

private def box17503_14_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1702_left.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941503164802130321095a853a832a891a861a851a886a787a184a192a140a1a381))).map Grid.toRows)
private def box17503_14_gram1703_run0 : Option (Grid 11) := box17503_14_gram1703_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1703_run0_eq : (box17503_14_gram1702_left.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941503164802130321095a853a832a891a861a851a886a787a184a192a140a1a381)) = box17503_14_gram1703_run0 := by decide +kernel

private def box17503_14_gram1703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1703_run0.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941503164802130321095a853a832a891a8))).map Grid.toRows)
private def box17503_14_gram1703_run8 : Option (Grid 11) := box17503_14_gram1703_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1703_run8_eq : (box17503_14_gram1703_run0.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941503164802130321095a853a832a891a8)) = box17503_14_gram1703_run8 := by decide +kernel

private def box17503_14_gram1703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1703_run8.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941))).map Grid.toRows)
private def box17503_14_gram1703_run16 : Option (Grid 11) := box17503_14_gram1703_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1703_run16_eq : (box17503_14_gram1703_run8.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941)) = box17503_14_gram1703_run16 := by decide +kernel

private def box17503_14_gram1703_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1703_run16.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8))).map Grid.toRows)
private def box17503_14_gram1703_run24 : Option (Grid 11) := box17503_14_gram1703_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1703_run24_eq : (box17503_14_gram1703_run16.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8)) = box17503_14_gram1703_run24 := by decide +kernel

private def box17503_14_gram1703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1703_run24.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a2717261))).map Grid.toRows)
private def box17503_14_gram1703_run32 : Option (Grid 11) := box17503_14_gram1703_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1703_run32_eq : (box17503_14_gram1703_run24.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a19081a2717261)) = box17503_14_gram1703_run32 := by decide +kernel

private def box17503_14_gram1703_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1703_run32.bind (run row17503Orientation.signs 2 0x60737092))).map Grid.toRows)
private def box17503_14_gram1703_run40 : Option (Grid 11) := box17503_14_gram1703_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1703_run40_eq : (box17503_14_gram1703_run32.bind (run row17503Orientation.signs 2 0x60737092)) = box17503_14_gram1703_run40 := by decide +kernel

private theorem box17503_14_gram1703_run : box17503_14_gram1702_left.bind (run row17503Orientation.signs 42 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941503164802130321095a853a832a891a861a851a886a787a184a192a140a1a381) = box17503_14_gram1703_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941503164802130321095a853a832a891a861a851a886a787a184a192a140a1a381 box17503_14_gram1703_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941503164802130321095a853a832a891a8 box17503_14_gram1703_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941 box17503_14_gram1703_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8 box17503_14_gram1703_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x60737092609297629052605292a19081a2717261 box17503_14_gram1703_run32_eq (box17503_14_gram1703_run40_eq)))))

def box17503_14_gram1703 : Tree 11 := .close 42 0x60737092609297629052605292a19081a27172616351a2517251652150212130321032a8659882a5829591a4619475a1a251a941503164802130321095a853a832a891a861a851a886a787a184a192a140a1a381
private theorem box17503_14_gram1703_checked : box17503_14_gram1703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1702_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1703_run (by decide +kernel)

private def box17503_14_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1702_right.bind (run row17503Orientation.signs 8 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a14351a2512130321095a893a853a832a891a851a882a5a285a381a251425121a0))).map Grid.toRows)
private def box17503_14_gram1704_run0 : Option (Grid 11) := box17503_14_gram1704_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1704_run0_eq : (box17503_14_gram1702_right.bind (run row17503Orientation.signs 8 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a14351a2512130321095a893a853a832a891a851a882a5a285a381a251425121a0)) = box17503_14_gram1704_run0 := by decide +kernel

private def box17503_14_gram1704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1704_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a14351a2512130321095a893a853a832a8))).map Grid.toRows)
private def box17503_14_gram1704_run8 : Option (Grid 11) := box17503_14_gram1704_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1704_run8_eq : (box17503_14_gram1704_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a14351a2512130321095a893a853a832a8)) = box17503_14_gram1704_run8 := by decide +kernel

private def box17503_14_gram1704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1704_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a1))).map Grid.toRows)
private def box17503_14_gram1704_run16 : Option (Grid 11) := box17503_14_gram1704_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1704_run16_eq : (box17503_14_gram1704_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a1)) = box17503_14_gram1704_run16 := by decide +kernel

private def box17503_14_gram1704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1704_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a142a14351a2512130321093a832a8))).map Grid.toRows)
private def box17503_14_gram1704_run24 : Option (Grid 11) := box17503_14_gram1704_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1704_run24_eq : (box17503_14_gram1704_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a142a14351a2512130321093a832a8)) = box17503_14_gram1704_run24 := by decide +kernel

private def box17503_14_gram1704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1704_run24.bind (run row17503Orientation.signs 4 0x3210329421944293))).map Grid.toRows)
private def box17503_14_gram1704_run32 : Option (Grid 11) := box17503_14_gram1704_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1704_run32_eq : (box17503_14_gram1704_run24.bind (run row17503Orientation.signs 4 0x3210329421944293)) = box17503_14_gram1704_run32 := by decide +kernel

private theorem box17503_14_gram1704_run : box17503_14_gram1702_right.bind (run row17503Orientation.signs 36 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a14351a2512130321095a893a853a832a891a851a882a5a285a381a251425121a0) = box17503_14_gram1704_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a14351a2512130321095a893a853a832a891a851a882a5a285a381a251425121a0 box17503_14_gram1704_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a14351a2512130321095a893a853a832a8 box17503_14_gram1704_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a1 box17503_14_gram1704_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321032942194429392a142a14351a2512130321093a832a8 box17503_14_gram1704_run24_eq (box17503_14_gram1704_run32_eq))))

def box17503_14_gram1704 : Tree 11 := .close 36 0x321032942194429392a142a14351a2512130321093a832a8429682a5829591a451a4a94354a192a14351a2512130321095a893a853a832a891a851a882a5a285a381a251425121a0
private theorem box17503_14_gram1704_checked : box17503_14_gram1704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1702_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1704_run (by decide +kernel)

def box17503_14_gram1702 : Tree 11 := .split 42 0xa25121a08295a285605292a1a25121a095a88295a28554a192a1a251a94121a08295a28591a495a8829592a1a251a941215064a995a891a451a454a1a94191a851a850a891a451a4718387a154a1a081a941a031 8 10 (-83546809029229) box17503_14_gram1703 box17503_14_gram1704
private theorem box17503_14_gram1702_checked : box17503_14_gram1702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1698_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1702_run box17503_14_gram1702_left_eq box17503_14_gram1702_right_eq box17503_14_gram1703_checked box17503_14_gram1704_checked

def box17503_14_gram1698 : Tree 11 := .split 13 0x954354a153a851a8718387a150a1a38193814381a08184318031 1 10 (145188335813993) box17503_14_gram1699 box17503_14_gram1702
private theorem box17503_14_gram1698_checked : box17503_14_gram1698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1690_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1698_run box17503_14_gram1698_left_eq box17503_14_gram1698_right_eq box17503_14_gram1699_checked box17503_14_gram1702_checked

def box17503_14_gram1690 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (164730420639040) box17503_14_gram1691 box17503_14_gram1698
theorem box17503_14_gram1690_checked : box17503_14_gram1690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1680_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1690_run box17503_14_gram1690_left_eq box17503_14_gram1690_right_eq box17503_14_gram1691_checked box17503_14_gram1698_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
