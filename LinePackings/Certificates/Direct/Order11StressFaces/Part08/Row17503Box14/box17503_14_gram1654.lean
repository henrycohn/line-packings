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
private def box17503_14_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1653_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_14_gram1654_run0 : Option (Grid 11) := box17503_14_gram1654_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1654_run0_eq : (box17503_14_gram1653_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_14_gram1654_run0 := by decide +kernel

private theorem box17503_14_gram1654_run : box17503_14_gram1653_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_14_gram1654_run0 :=
  box17503_14_gram1654_run0_eq

private def box17503_14_gram1654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1654_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1654_left : Option (Grid 11) := box17503_14_gram1654_leftRows.map Grid.ofRows
private theorem box17503_14_gram1654_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1654_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1654_left := by decide +kernel

private def box17503_14_gram1654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1654_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1654_right : Option (Grid 11) := box17503_14_gram1654_rightRows.map Grid.ofRows
private theorem box17503_14_gram1654_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1654_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1654_right := by decide +kernel

private def box17503_14_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1654_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0954354a1a251215053a851a850a8a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram1655_run0 : Option (Grid 11) := box17503_14_gram1655_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1655_run0_eq : (box17503_14_gram1654_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0954354a1a251215053a851a850a8a3814381a0818031)) = box17503_14_gram1655_run0 := by decide +kernel

private def box17503_14_gram1655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1655_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0954354a1a251))).map Grid.toRows)
private def box17503_14_gram1655_run8 : Option (Grid 11) := box17503_14_gram1655_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1655_run8_eq : (box17503_14_gram1655_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0954354a1a251)) = box17503_14_gram1655_run8 := by decide +kernel

private theorem box17503_14_gram1655_run : box17503_14_gram1654_left.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0954354a1a251215053a851a850a8a3814381a0818031) = box17503_14_gram1655_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0954354a1a251215053a851a850a8a3814381a0818031 box17503_14_gram1655_run0_eq (box17503_14_gram1655_run8_eq)

private def box17503_14_gram1655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1655_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1655_left : Option (Grid 11) := box17503_14_gram1655_leftRows.map Grid.ofRows
private theorem box17503_14_gram1655_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1655_run8 0 0 1 10 (132860030457040) false = box17503_14_gram1655_left := by decide +kernel

private def box17503_14_gram1655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1655_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1655_right : Option (Grid 11) := box17503_14_gram1655_rightRows.map Grid.ofRows
private theorem box17503_14_gram1655_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1655_run8 0 0 1 10 (132860030457040) true = box17503_14_gram1655_right := by decide +kernel

private def box17503_14_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1655_left.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a943938190819180905292a1425121a0a285a943438182a0908487a384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1656_run0 : Option (Grid 11) := box17503_14_gram1656_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1656_run0_eq : (box17503_14_gram1655_left.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a943938190819180905292a1425121a0a285a943438182a0908487a384a140a1a381a081)) = box17503_14_gram1656_run0 := by decide +kernel

private def box17503_14_gram1656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1656_run0.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a943938190819180905292a1425121a0a285a943))).map Grid.toRows)
private def box17503_14_gram1656_run8 : Option (Grid 11) := box17503_14_gram1656_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1656_run8_eq : (box17503_14_gram1656_run0.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a943938190819180905292a1425121a0a285a943)) = box17503_14_gram1656_run8 := by decide +kernel

private def box17503_14_gram1656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1656_run8.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a9439381))).map Grid.toRows)
private def box17503_14_gram1656_run16 : Option (Grid 11) := box17503_14_gram1656_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1656_run16_eq : (box17503_14_gram1656_run8.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a9439381)) = box17503_14_gram1656_run16 := by decide +kernel

private def box17503_14_gram1656_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1656_run16.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a941))).map Grid.toRows)
private def box17503_14_gram1656_run24 : Option (Grid 11) := box17503_14_gram1656_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1656_run24_eq : (box17503_14_gram1656_run16.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a941)) = box17503_14_gram1656_run24 := by decide +kernel

private def box17503_14_gram1656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1656_run24.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180))).map Grid.toRows)
private def box17503_14_gram1656_run32 : Option (Grid 11) := box17503_14_gram1656_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1656_run32_eq : (box17503_14_gram1656_run24.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180)) = box17503_14_gram1656_run32 := by decide +kernel

private def box17503_14_gram1656_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1656_run32.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180))).map Grid.toRows)
private def box17503_14_gram1656_run40 : Option (Grid 11) := box17503_14_gram1656_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1656_run40_eq : (box17503_14_gram1656_run32.bind (run row17503Orientation.signs 8 0x7183905287a192a1a94191807183905292a1a9419180)) = box17503_14_gram1656_run40 := by decide +kernel

private def box17503_14_gram1656_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1656_run40.bind (run row17503Orientation.signs 3 0x7183905287a1))).map Grid.toRows)
private def box17503_14_gram1656_run48 : Option (Grid 11) := box17503_14_gram1656_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1656_run48_eq : (box17503_14_gram1656_run40.bind (run row17503Orientation.signs 3 0x7183905287a1)) = box17503_14_gram1656_run48 := by decide +kernel

private theorem box17503_14_gram1656_run : box17503_14_gram1655_left.bind (run row17503Orientation.signs 51 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a943938190819180905292a1425121a0a285a943438182a0908487a384a140a1a381a081) = box17503_14_gram1656_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a943938190819180905292a1425121a0a285a943438182a0908487a384a140a1a381a081 box17503_14_gram1656_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a943938190819180905292a1425121a0a285a943 box17503_14_gram1656_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a9439381 box17503_14_gram1656_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a941 box17503_14_gram1656_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180 box17503_14_gram1656_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x7183905287a192a1a94191807183905292a1a9419180 box17503_14_gram1656_run40_eq (box17503_14_gram1656_run48_eq))))))

private def box17503_14_gram1656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1656_run48 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1656_left : Option (Grid 11) := box17503_14_gram1656_leftRows.map Grid.ofRows
private theorem box17503_14_gram1656_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1656_run48 0 0 8 10 (-95875114386182) false = box17503_14_gram1656_left := by decide +kernel

private def box17503_14_gram1656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1656_run48 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1656_right : Option (Grid 11) := box17503_14_gram1656_rightRows.map Grid.ofRows
private theorem box17503_14_gram1656_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1656_run48 0 0 8 10 (-95875114386182) true = box17503_14_gram1656_right := by decide +kernel

private def box17503_14_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1656_left.bind (run row17503Orientation.signs 8 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a192a142a17251a94121a0918051a87296a28591849084718387a175a184a1a081))).map Grid.toRows)
private def box17503_14_gram1657_run0 : Option (Grid 11) := box17503_14_gram1657_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1657_run0_eq : (box17503_14_gram1656_left.bind (run row17503Orientation.signs 8 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a192a142a17251a94121a0918051a87296a28591849084718387a175a184a1a081)) = box17503_14_gram1657_run0 := by decide +kernel

private def box17503_14_gram1657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1657_run0.bind (run row17503Orientation.signs 8 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a192a142a17251a94121a0918051a87296))).map Grid.toRows)
private def box17503_14_gram1657_run8 : Option (Grid 11) := box17503_14_gram1657_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1657_run8_eq : (box17503_14_gram1657_run0.bind (run row17503Orientation.signs 8 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a192a142a17251a94121a0918051a87296)) = box17503_14_gram1657_run8 := by decide +kernel

private def box17503_14_gram1657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1657_run8.bind (run row17503Orientation.signs 8 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a1))).map Grid.toRows)
private def box17503_14_gram1657_run16 : Option (Grid 11) := box17503_14_gram1657_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1657_run16_eq : (box17503_14_gram1657_run8.bind (run row17503Orientation.signs 8 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a1)) = box17503_14_gram1657_run16 := by decide +kernel

private def box17503_14_gram1657_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1657_run16.bind (run row17503Orientation.signs 8 0x907370929072976297a192a170a19381a2717251a0419041a980914021404210))).map Grid.toRows)
private def box17503_14_gram1657_run24 : Option (Grid 11) := box17503_14_gram1657_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1657_run24_eq : (box17503_14_gram1657_run16.bind (run row17503Orientation.signs 8 0x907370929072976297a192a170a19381a2717251a0419041a980914021404210)) = box17503_14_gram1657_run24 := by decide +kernel

private def box17503_14_gram1657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1657_run24.bind (run row17503Orientation.signs 8 0x907370929072976297a192a170a19381))).map Grid.toRows)
private def box17503_14_gram1657_run32 : Option (Grid 11) := box17503_14_gram1657_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1657_run32_eq : (box17503_14_gram1657_run24.bind (run row17503Orientation.signs 8 0x907370929072976297a192a170a19381)) = box17503_14_gram1657_run32 := by decide +kernel

private theorem box17503_14_gram1657_run : box17503_14_gram1656_left.bind (run row17503Orientation.signs 40 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a192a142a17251a94121a0918051a87296a28591849084718387a175a184a1a081) = box17503_14_gram1657_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a192a142a17251a94121a0918051a87296a28591849084718387a175a184a1a081 box17503_14_gram1657_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a192a142a17251a94121a0918051a87296 box17503_14_gram1657_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a1 box17503_14_gram1657_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x907370929072976297a192a170a19381a2717251a0419041a980914021404210 box17503_14_gram1657_run24_eq (box17503_14_gram1657_run32_eq))))

def box17503_14_gram1657 : Tree 11 := .close 40 0x907370929072976297a192a170a19381a2717251a0419041a98091402140421040987296718390a2976297a187a175a192a142a17251a94121a0918051a87296a28591849084718387a175a184a1a081
private theorem box17503_14_gram1657_checked : box17503_14_gram1657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1656_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1657_run (by decide +kernel)

private def box17503_14_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1656_right.bind (run row17503Orientation.signs 8 0x8094409390a24381a251a94121a0918093a851a8a28591849084905284a192a140a1a381a081a94182a09180))).map Grid.toRows)
private def box17503_14_gram1658_run0 : Option (Grid 11) := box17503_14_gram1658_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1658_run0_eq : (box17503_14_gram1656_right.bind (run row17503Orientation.signs 8 0x8094409390a24381a251a94121a0918093a851a8a28591849084905284a192a140a1a381a081a94182a09180)) = box17503_14_gram1658_run0 := by decide +kernel

private def box17503_14_gram1658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1658_run0.bind (run row17503Orientation.signs 8 0x8094409390a24381a251a94121a0918093a851a8a285918490849052))).map Grid.toRows)
private def box17503_14_gram1658_run8 : Option (Grid 11) := box17503_14_gram1658_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1658_run8_eq : (box17503_14_gram1658_run0.bind (run row17503Orientation.signs 8 0x8094409390a24381a251a94121a0918093a851a8a285918490849052)) = box17503_14_gram1658_run8 := by decide +kernel

private def box17503_14_gram1658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1658_run8.bind (run row17503Orientation.signs 6 0x8094409390a24381a251a941))).map Grid.toRows)
private def box17503_14_gram1658_run16 : Option (Grid 11) := box17503_14_gram1658_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1658_run16_eq : (box17503_14_gram1658_run8.bind (run row17503Orientation.signs 6 0x8094409390a24381a251a941)) = box17503_14_gram1658_run16 := by decide +kernel

private theorem box17503_14_gram1658_run : box17503_14_gram1656_right.bind (run row17503Orientation.signs 22 0x8094409390a24381a251a94121a0918093a851a8a28591849084905284a192a140a1a381a081a94182a09180) = box17503_14_gram1658_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094409390a24381a251a94121a0918093a851a8a28591849084905284a192a140a1a381a081a94182a09180 box17503_14_gram1658_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094409390a24381a251a94121a0918093a851a8a285918490849052 box17503_14_gram1658_run8_eq (box17503_14_gram1658_run16_eq))

def box17503_14_gram1658 : Tree 11 := .close 22 0x8094409390a24381a251a94121a0918093a851a8a28591849084905284a192a140a1a381a081a94182a09180
private theorem box17503_14_gram1658_checked : box17503_14_gram1658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1656_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1658_run (by decide +kernel)

def box17503_14_gram1656 : Tree 11 := .split 51 0x7183905287a192a1a94191807183905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905287a192a1a9419180905292a19180905292a1a943938190819180905292a1425121a0a285a943438182a0908487a384a140a1a381a081 8 10 (-95875114386182) box17503_14_gram1657 box17503_14_gram1658
private theorem box17503_14_gram1656_checked : box17503_14_gram1656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1655_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1656_run box17503_14_gram1656_left_eq box17503_14_gram1656_right_eq box17503_14_gram1657_checked box17503_14_gram1658_checked

private def box17503_14_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1655_right.bind (run row17503Orientation.signs 8 0x93814381745191a851a891a4718387a184a154a1a081))).map Grid.toRows)
private def box17503_14_gram1659_run0 : Option (Grid 11) := box17503_14_gram1659_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1659_run0_eq : (box17503_14_gram1655_right.bind (run row17503Orientation.signs 8 0x93814381745191a851a891a4718387a184a154a1a081)) = box17503_14_gram1659_run0 := by decide +kernel

private def box17503_14_gram1659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1659_run0.bind (run row17503Orientation.signs 3 0x938143817451))).map Grid.toRows)
private def box17503_14_gram1659_run8 : Option (Grid 11) := box17503_14_gram1659_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1659_run8_eq : (box17503_14_gram1659_run0.bind (run row17503Orientation.signs 3 0x938143817451)) = box17503_14_gram1659_run8 := by decide +kernel

private theorem box17503_14_gram1659_run : box17503_14_gram1655_right.bind (run row17503Orientation.signs 11 0x93814381745191a851a891a4718387a184a154a1a081) = box17503_14_gram1659_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93814381745191a851a891a4718387a184a154a1a081 box17503_14_gram1659_run0_eq (box17503_14_gram1659_run8_eq)

private def box17503_14_gram1659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1659_run8 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1659_left : Option (Grid 11) := box17503_14_gram1659_leftRows.map Grid.ofRows
private theorem box17503_14_gram1659_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1659_run8 0 0 8 10 (-95875114386182) false = box17503_14_gram1659_left := by decide +kernel

private def box17503_14_gram1659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1659_run8 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1659_right : Option (Grid 11) := box17503_14_gram1659_rightRows.map Grid.ofRows
private theorem box17503_14_gram1659_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1659_run8 0 0 8 10 (-95875114386182) true = box17503_14_gram1659_right := by decide +kernel

private def box17503_14_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1659_left.bind (run row17503Orientation.signs 8 0x312021766194718387a172513251648021306120321087a5605275a1325121a053a891a851a850a886a7a285718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1660_run0 : Option (Grid 11) := box17503_14_gram1660_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1660_run0_eq : (box17503_14_gram1659_left.bind (run row17503Orientation.signs 8 0x312021766194718387a172513251648021306120321087a5605275a1325121a053a891a851a850a886a7a285718387a184a140a1a381a081)) = box17503_14_gram1660_run0 := by decide +kernel

private def box17503_14_gram1660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1660_run0.bind (run row17503Orientation.signs 8 0x312021766194718387a172513251648021306120321087a5605275a1325121a053a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram1660_run8 : Option (Grid 11) := box17503_14_gram1660_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1660_run8_eq : (box17503_14_gram1660_run0.bind (run row17503Orientation.signs 8 0x312021766194718387a172513251648021306120321087a5605275a1325121a053a891a851a850a8)) = box17503_14_gram1660_run8 := by decide +kernel

private def box17503_14_gram1660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1660_run8.bind (run row17503Orientation.signs 8 0x312021766194718387a172513251648021306120321087a5))).map Grid.toRows)
private def box17503_14_gram1660_run16 : Option (Grid 11) := box17503_14_gram1660_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1660_run16_eq : (box17503_14_gram1660_run8.bind (run row17503Orientation.signs 8 0x312021766194718387a172513251648021306120321087a5)) = box17503_14_gram1660_run16 := by decide +kernel

private def box17503_14_gram1660_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1660_run16.bind (run row17503Orientation.signs 4 0x3120217661947183))).map Grid.toRows)
private def box17503_14_gram1660_run24 : Option (Grid 11) := box17503_14_gram1660_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1660_run24_eq : (box17503_14_gram1660_run16.bind (run row17503Orientation.signs 4 0x3120217661947183)) = box17503_14_gram1660_run24 := by decide +kernel

private theorem box17503_14_gram1660_run : box17503_14_gram1659_left.bind (run row17503Orientation.signs 28 0x312021766194718387a172513251648021306120321087a5605275a1325121a053a891a851a850a886a7a285718387a184a140a1a381a081) = box17503_14_gram1660_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312021766194718387a172513251648021306120321087a5605275a1325121a053a891a851a850a886a7a285718387a184a140a1a381a081 box17503_14_gram1660_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312021766194718387a172513251648021306120321087a5605275a1325121a053a891a851a850a8 box17503_14_gram1660_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312021766194718387a172513251648021306120321087a5 box17503_14_gram1660_run16_eq (box17503_14_gram1660_run24_eq)))

def box17503_14_gram1660 : Tree 11 := .close 28 0x312021766194718387a172513251648021306120321087a5605275a1325121a053a891a851a850a886a7a285718387a184a140a1a381a081
private theorem box17503_14_gram1660_checked : box17503_14_gram1660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1659_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1660_run (by decide +kernel)

private def box17503_14_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1659_right.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a25182a021a095a893a891a851a850a8a285908487a3a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram1661_run0 : Option (Grid 11) := box17503_14_gram1661_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1661_run0_eq : (box17503_14_gram1659_right.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a25182a021a095a893a891a851a850a8a285908487a3a94384a140a1a381a08182a0)) = box17503_14_gram1661_run0 := by decide +kernel

private def box17503_14_gram1661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1661_run0.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a25182a021a095a893a891a851a850a8a285))).map Grid.toRows)
private def box17503_14_gram1661_run8 : Option (Grid 11) := box17503_14_gram1661_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1661_run8_eq : (box17503_14_gram1661_run0.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a25182a021a095a893a891a851a850a8a285)) = box17503_14_gram1661_run8 := by decide +kernel

private def box17503_14_gram1661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1661_run8.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a251))).map Grid.toRows)
private def box17503_14_gram1661_run16 : Option (Grid 11) := box17503_14_gram1661_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1661_run16_eq : (box17503_14_gram1661_run8.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a251)) = box17503_14_gram1661_run16 := by decide +kernel

private def box17503_14_gram1661_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1661_run16.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052))).map Grid.toRows)
private def box17503_14_gram1661_run24 : Option (Grid 11) := box17503_14_gram1661_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1661_run24_eq : (box17503_14_gram1661_run16.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052)) = box17503_14_gram1661_run24 := by decide +kernel

private def box17503_14_gram1661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1661_run24.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a9))).map Grid.toRows)
private def box17503_14_gram1661_run32 : Option (Grid 11) := box17503_14_gram1661_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1661_run32_eq : (box17503_14_gram1661_run24.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a9)) = box17503_14_gram1661_run32 := by decide +kernel

private def box17503_14_gram1661_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1661_run32.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a1))).map Grid.toRows)
private def box17503_14_gram1661_run40 : Option (Grid 11) := box17503_14_gram1661_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1661_run40_eq : (box17503_14_gram1661_run32.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a1)) = box17503_14_gram1661_run40 := by decide +kernel

private def box17503_14_gram1661_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1661_run40.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a9409842768295))).map Grid.toRows)
private def box17503_14_gram1661_run48 : Option (Grid 11) := box17503_14_gram1661_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1661_run48_eq : (box17503_14_gram1661_run40.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a9409842768295)) = box17503_14_gram1661_run48 := by decide +kernel

private def box17503_14_gram1661_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1661_run48.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a0419041652142802180824032409140))).map Grid.toRows)
private def box17503_14_gram1661_run56 : Option (Grid 11) := box17503_14_gram1661_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1661_run56_eq : (box17503_14_gram1661_run48.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a0419041652142802180824032409140)) = box17503_14_gram1661_run56 := by decide +kernel

private def box17503_14_gram1661_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1661_run56.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941))).map Grid.toRows)
private def box17503_14_gram1661_run64 : Option (Grid 11) := box17503_14_gram1661_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1661_run64_eq : (box17503_14_gram1661_run56.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941)) = box17503_14_gram1661_run64 := by decide +kernel

private def box17503_14_gram1661_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1661_run64.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a1))).map Grid.toRows)
private def box17503_14_gram1661_run72 : Option (Grid 11) := box17503_14_gram1661_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1661_run72_eq : (box17503_14_gram1661_run64.bind (run row17503Orientation.signs 8 0x406360436092637290726052634297a1)) = box17503_14_gram1661_run72 := by decide +kernel

private theorem box17503_14_gram1661_run : box17503_14_gram1659_right.bind (run row17503Orientation.signs 80 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a25182a021a095a893a891a851a850a8a285908487a3a94384a140a1a381a08182a0) = box17503_14_gram1661_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a25182a021a095a893a891a851a850a8a285908487a3a94384a140a1a381a08182a0 box17503_14_gram1661_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a25182a021a095a893a891a851a850a8a285 box17503_14_gram1661_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a251 box17503_14_gram1661_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052 box17503_14_gram1661_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a9 box17503_14_gram1661_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a1 box17503_14_gram1661_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a9409842768295 box17503_14_gram1661_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a0419041652142802180824032409140 box17503_14_gram1661_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x406360436092637290726052634297a192a170a150a172616451a2517251a941 box17503_14_gram1661_run64_eq (box17503_14_gram1661_run72_eq)))))))))

def box17503_14_gram1661 : Tree 11 := .close 80 0x406360436092637290726052634297a192a170a150a172616451a2517251a941a041904165214280218082403240914061208410431082a932a940984276829561947183a94390a26592905287a175a174a192a17251425191802130321064a932a995a893a87296a2857183a9439052605287a175a154a192a197814381a25182a021a095a893a891a851a850a8a285908487a3a94384a140a1a381a08182a0
private theorem box17503_14_gram1661_checked : box17503_14_gram1661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1659_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1661_run (by decide +kernel)

def box17503_14_gram1659 : Tree 11 := .split 11 0x93814381745191a851a891a4718387a184a154a1a081 8 10 (-95875114386182) box17503_14_gram1660 box17503_14_gram1661
private theorem box17503_14_gram1659_checked : box17503_14_gram1659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1655_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1659_run box17503_14_gram1659_left_eq box17503_14_gram1659_right_eq box17503_14_gram1660_checked box17503_14_gram1661_checked

def box17503_14_gram1655 : Tree 11 := .split 15 0xa28582a0a28582a0954354a1a251215053a851a850a8a3814381a0818031 1 10 (132860030457040) box17503_14_gram1656 box17503_14_gram1659
private theorem box17503_14_gram1655_checked : box17503_14_gram1655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1654_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1655_run box17503_14_gram1655_left_eq box17503_14_gram1655_right_eq box17503_14_gram1656_checked box17503_14_gram1659_checked

private def box17503_14_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1654_right.bind (run row17503Orientation.signs 8 0x7451954354a1938175a853a891a851a887a150a1a3814381a08184318031))).map Grid.toRows)
private def box17503_14_gram1662_run0 : Option (Grid 11) := box17503_14_gram1662_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1662_run0_eq : (box17503_14_gram1654_right.bind (run row17503Orientation.signs 8 0x7451954354a1938175a853a891a851a887a150a1a3814381a08184318031)) = box17503_14_gram1662_run0 := by decide +kernel

private def box17503_14_gram1662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1662_run0.bind (run row17503Orientation.signs 7 0x7451954354a1938175a853a891a8))).map Grid.toRows)
private def box17503_14_gram1662_run8 : Option (Grid 11) := box17503_14_gram1662_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1662_run8_eq : (box17503_14_gram1662_run0.bind (run row17503Orientation.signs 7 0x7451954354a1938175a853a891a8)) = box17503_14_gram1662_run8 := by decide +kernel

private theorem box17503_14_gram1662_run : box17503_14_gram1654_right.bind (run row17503Orientation.signs 15 0x7451954354a1938175a853a891a851a887a150a1a3814381a08184318031) = box17503_14_gram1662_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x7451954354a1938175a853a891a851a887a150a1a3814381a08184318031 box17503_14_gram1662_run0_eq (box17503_14_gram1662_run8_eq)

private def box17503_14_gram1662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1662_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1662_left : Option (Grid 11) := box17503_14_gram1662_leftRows.map Grid.ofRows
private theorem box17503_14_gram1662_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1662_run8 0 0 1 10 (132860030457040) false = box17503_14_gram1662_left := by decide +kernel

private def box17503_14_gram1662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1662_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1662_right : Option (Grid 11) := box17503_14_gram1662_rightRows.map Grid.ofRows
private theorem box17503_14_gram1662_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1662_run8 0 0 1 10 (132860030457040) true = box17503_14_gram1662_right := by decide +kernel

private def box17503_14_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1662_left.bind (run row17503Orientation.signs 5 0xa081a251a03151a8a381))).map Grid.toRows)
private def box17503_14_gram1663_run0 : Option (Grid 11) := box17503_14_gram1663_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1663_run0_eq : (box17503_14_gram1662_left.bind (run row17503Orientation.signs 5 0xa081a251a03151a8a381)) = box17503_14_gram1663_run0 := by decide +kernel

private theorem box17503_14_gram1663_run : box17503_14_gram1662_left.bind (run row17503Orientation.signs 5 0xa081a251a03151a8a381) = box17503_14_gram1663_run0 :=
  box17503_14_gram1663_run0_eq

private def box17503_14_gram1663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1663_run0 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1663_left : Option (Grid 11) := box17503_14_gram1663_leftRows.map Grid.ofRows
private theorem box17503_14_gram1663_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1663_run0 0 0 8 10 (-95875114386182) false = box17503_14_gram1663_left := by decide +kernel

private def box17503_14_gram1663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1663_run0 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1663_right : Option (Grid 11) := box17503_14_gram1663_rightRows.map Grid.ofRows
private theorem box17503_14_gram1663_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1663_run0 0 0 8 10 (-95875114386182) true = box17503_14_gram1663_right := by decide +kernel

private def box17503_14_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1663_left.bind (run row17503Orientation.signs 8 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a575a154a13251a94121a053a891a851a850a8718387a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1664_run0 : Option (Grid 11) := box17503_14_gram1664_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1664_run0_eq : (box17503_14_gram1663_left.bind (run row17503Orientation.signs 8 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a575a154a13251a94121a053a891a851a850a8718387a140a1a381a081a25121a0)) = box17503_14_gram1664_run0 := by decide +kernel

private def box17503_14_gram1664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1664_run0.bind (run row17503Orientation.signs 8 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a575a154a13251a94121a053a891a851a8))).map Grid.toRows)
private def box17503_14_gram1664_run8 : Option (Grid 11) := box17503_14_gram1664_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1664_run8_eq : (box17503_14_gram1664_run0.bind (run row17503Orientation.signs 8 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a575a154a13251a94121a053a891a851a8)) = box17503_14_gram1664_run8 := by decide +kernel

private def box17503_14_gram1664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1664_run8.bind (run row17503Orientation.signs 8 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a5))).map Grid.toRows)
private def box17503_14_gram1664_run16 : Option (Grid 11) := box17503_14_gram1664_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1664_run16_eq : (box17503_14_gram1664_run8.bind (run row17503Orientation.signs 8 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a5)) = box17503_14_gram1664_run16 := by decide +kernel

private def box17503_14_gram1664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1664_run16.bind (run row17503Orientation.signs 8 0xa0855042427674a1726172514251213061203210729661947183))).map Grid.toRows)
private def box17503_14_gram1664_run24 : Option (Grid 11) := box17503_14_gram1664_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1664_run24_eq : (box17503_14_gram1664_run16.bind (run row17503Orientation.signs 8 0xa0855042427674a1726172514251213061203210729661947183)) = box17503_14_gram1664_run24 := by decide +kernel

private def box17503_14_gram1664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1664_run24.bind (run row17503Orientation.signs 5 0xa0855042427674a17261))).map Grid.toRows)
private def box17503_14_gram1664_run32 : Option (Grid 11) := box17503_14_gram1664_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1664_run32_eq : (box17503_14_gram1664_run24.bind (run row17503Orientation.signs 5 0xa0855042427674a17261)) = box17503_14_gram1664_run32 := by decide +kernel

private theorem box17503_14_gram1664_run : box17503_14_gram1663_left.bind (run row17503Orientation.signs 37 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a575a154a13251a94121a053a891a851a850a8718387a140a1a381a081a25121a0) = box17503_14_gram1664_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a575a154a13251a94121a053a891a851a850a8718387a140a1a381a081a25121a0 box17503_14_gram1664_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a575a154a13251a94121a053a891a851a8 box17503_14_gram1664_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a5 box17503_14_gram1664_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa0855042427674a1726172514251213061203210729661947183 box17503_14_gram1664_run24_eq (box17503_14_gram1664_run32_eq))))

def box17503_14_gram1664 : Tree 11 := .close 37 0xa0855042427674a1726172514251213061203210729661947183605292a1a25132512130321064a987a575a154a13251a94121a053a891a851a850a8718387a140a1a381a081a25121a0
private theorem box17503_14_gram1664_checked : box17503_14_gram1664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1663_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1664_run (by decide +kernel)

private def box17503_14_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1663_right.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a943325121303210605254a143819081325121a053a851a850a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1665_run0 : Option (Grid 11) := box17503_14_gram1665_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1665_run0_eq : (box17503_14_gram1663_right.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a943325121303210605254a143819081325121a053a851a850a884a1a381a081a25121a0)) = box17503_14_gram1665_run0 := by decide +kernel

private def box17503_14_gram1665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1665_run0.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a943325121303210605254a143819081325121a0))).map Grid.toRows)
private def box17503_14_gram1665_run8 : Option (Grid 11) := box17503_14_gram1665_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1665_run8_eq : (box17503_14_gram1665_run0.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a943325121303210605254a143819081325121a0)) = box17503_14_gram1665_run8 := by decide +kernel

private def box17503_14_gram1665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1665_run8.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a9433251))).map Grid.toRows)
private def box17503_14_gram1665_run16 : Option (Grid 11) := box17503_14_gram1665_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1665_run16_eq : (box17503_14_gram1665_run8.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a9433251)) = box17503_14_gram1665_run16 := by decide +kernel

private def box17503_14_gram1665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1665_run16.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251))).map Grid.toRows)
private def box17503_14_gram1665_run24 : Option (Grid 11) := box17503_14_gram1665_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1665_run24_eq : (box17503_14_gram1665_run16.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251)) = box17503_14_gram1665_run24 := by decide +kernel

private def box17503_14_gram1665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1665_run24.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a941823150219180))).map Grid.toRows)
private def box17503_14_gram1665_run32 : Option (Grid 11) := box17503_14_gram1665_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1665_run32_eq : (box17503_14_gram1665_run24.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a941823150219180)) = box17503_14_gram1665_run32 := by decide +kernel

private def box17503_14_gram1665_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1665_run32.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592))).map Grid.toRows)
private def box17503_14_gram1665_run40 : Option (Grid 11) := box17503_14_gram1665_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1665_run40_eq : (box17503_14_gram1665_run32.bind (run row17503Orientation.signs 8 0x321032a821766194645172516521918021306120321082a98295619471836592)) = box17503_14_gram1665_run40 := by decide +kernel

private def box17503_14_gram1665_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1665_run40.bind (run row17503Orientation.signs 8 0x321032a8217661946451725165219180))).map Grid.toRows)
private def box17503_14_gram1665_run48 : Option (Grid 11) := box17503_14_gram1665_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1665_run48_eq : (box17503_14_gram1665_run40.bind (run row17503Orientation.signs 8 0x321032a8217661946451725165219180)) = box17503_14_gram1665_run48 := by decide +kernel

private theorem box17503_14_gram1665_run : box17503_14_gram1663_right.bind (run row17503Orientation.signs 56 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a943325121303210605254a143819081325121a053a851a850a884a1a381a081a25121a0) = box17503_14_gram1665_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a943325121303210605254a143819081325121a053a851a850a884a1a381a081a25121a0 box17503_14_gram1665_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a943325121303210605254a143819081325121a0 box17503_14_gram1665_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a9433251 box17503_14_gram1665_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251 box17503_14_gram1665_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a941823150219180 box17503_14_gram1665_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a821766194645172516521918021306120321082a98295619471836592 box17503_14_gram1665_run40_eq (box17503_14_gram1665_run48_eq))))))

def box17503_14_gram1665 : Tree 11 := .close 56 0x321032a821766194645172516521918021306120321082a98295619471836592905292a1a2513251a9418231502191802130321064a987a5905275a192a1a251325150212130321095a87183a943325121303210605254a143819081325121a053a851a850a884a1a381a081a25121a0
private theorem box17503_14_gram1665_checked : box17503_14_gram1665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1663_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1665_run (by decide +kernel)

def box17503_14_gram1663 : Tree 11 := .split 5 0xa081a251a03151a8a381 8 10 (-95875114386182) box17503_14_gram1664 box17503_14_gram1665
private theorem box17503_14_gram1663_checked : box17503_14_gram1663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1662_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1663_run box17503_14_gram1663_left_eq box17503_14_gram1663_right_eq box17503_14_gram1664_checked box17503_14_gram1665_checked

private def box17503_14_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1662_right.bind (run row17503Orientation.signs 8 0x619475a154a1a25164a95198a941215095a891a851a850a891a4718387a1a081a941a031))).map Grid.toRows)
private def box17503_14_gram1666_run0 : Option (Grid 11) := box17503_14_gram1666_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1666_run0_eq : (box17503_14_gram1662_right.bind (run row17503Orientation.signs 8 0x619475a154a1a25164a95198a941215095a891a851a850a891a4718387a1a081a941a031)) = box17503_14_gram1666_run0 := by decide +kernel

private def box17503_14_gram1666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1666_run0.bind (run row17503Orientation.signs 8 0x619475a154a1a25164a95198a941215095a891a8))).map Grid.toRows)
private def box17503_14_gram1666_run8 : Option (Grid 11) := box17503_14_gram1666_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1666_run8_eq : (box17503_14_gram1666_run0.bind (run row17503Orientation.signs 8 0x619475a154a1a25164a95198a941215095a891a8)) = box17503_14_gram1666_run8 := by decide +kernel

private def box17503_14_gram1666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1666_run8.bind (run row17503Orientation.signs 2 0x619475a1))).map Grid.toRows)
private def box17503_14_gram1666_run16 : Option (Grid 11) := box17503_14_gram1666_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1666_run16_eq : (box17503_14_gram1666_run8.bind (run row17503Orientation.signs 2 0x619475a1)) = box17503_14_gram1666_run16 := by decide +kernel

private theorem box17503_14_gram1666_run : box17503_14_gram1662_right.bind (run row17503Orientation.signs 18 0x619475a154a1a25164a95198a941215095a891a851a850a891a4718387a1a081a941a031) = box17503_14_gram1666_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x619475a154a1a25164a95198a941215095a891a851a850a891a4718387a1a081a941a031 box17503_14_gram1666_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x619475a154a1a25164a95198a941215095a891a8 box17503_14_gram1666_run8_eq (box17503_14_gram1666_run16_eq))

private def box17503_14_gram1666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1666_run16 0 0 8 10 (-95875114386182) false).map Grid.toRows)
private def box17503_14_gram1666_left : Option (Grid 11) := box17503_14_gram1666_leftRows.map Grid.ofRows
private theorem box17503_14_gram1666_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1666_run16 0 0 8 10 (-95875114386182) false = box17503_14_gram1666_left := by decide +kernel

private def box17503_14_gram1666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1666_run16 0 0 8 10 (-95875114386182) true).map Grid.toRows)
private def box17503_14_gram1666_right : Option (Grid 11) := box17503_14_gram1666_rightRows.map Grid.ofRows
private theorem box17503_14_gram1666_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1666_run16 0 0 8 10 (-95875114386182) true = box17503_14_gram1666_right := by decide +kernel

private def box17503_14_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1666_left.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a154a165714351a941503153a891a861a851a886a7718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1667_run0 : Option (Grid 11) := box17503_14_gram1667_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1667_run0_eq : (box17503_14_gram1666_left.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a154a165714351a941503153a891a861a851a886a7718387a184a140a1a381a081)) = box17503_14_gram1667_run0 := by decide +kernel

private def box17503_14_gram1667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1667_run0.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a154a165714351a941503153a891a861a8))).map Grid.toRows)
private def box17503_14_gram1667_run8 : Option (Grid 11) := box17503_14_gram1667_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1667_run8_eq : (box17503_14_gram1667_run0.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a154a165714351a941503153a891a861a8)) = box17503_14_gram1667_run8 := by decide +kernel

private def box17503_14_gram1667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1667_run8.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a1))).map Grid.toRows)
private def box17503_14_gram1667_run16 : Option (Grid 11) := box17503_14_gram1667_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1667_run16_eq : (box17503_14_gram1667_run8.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a1)) = box17503_14_gram1667_run16 := by decide +kernel

private def box17503_14_gram1667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1667_run16.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a251))).map Grid.toRows)
private def box17503_14_gram1667_run24 : Option (Grid 11) := box17503_14_gram1667_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1667_run24_eq : (box17503_14_gram1667_run16.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a251)) = box17503_14_gram1667_run24 := by decide +kernel

private def box17503_14_gram1667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1667_run24.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8))).map Grid.toRows)
private def box17503_14_gram1667_run32 : Option (Grid 11) := box17503_14_gram1667_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1667_run32_eq : (box17503_14_gram1667_run24.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8)) = box17503_14_gram1667_run32 := by decide +kernel

private def box17503_14_gram1667_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1667_run32.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a1))).map Grid.toRows)
private def box17503_14_gram1667_run40 : Option (Grid 11) := box17503_14_gram1667_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1667_run40_eq : (box17503_14_gram1667_run32.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a1)) = box17503_14_gram1667_run40 := by decide +kernel

private def box17503_14_gram1667_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1667_run40.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310))).map Grid.toRows)
private def box17503_14_gram1667_run48 : Option (Grid 11) := box17503_14_gram1667_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1667_run48_eq : (box17503_14_gram1667_run40.bind (run row17503Orientation.signs 8 0x65a1a671652161808630213061206310)) = box17503_14_gram1667_run48 := by decide +kernel

private theorem box17503_14_gram1667_run : box17503_14_gram1666_left.bind (run row17503Orientation.signs 56 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a154a165714351a941503153a891a861a851a886a7718387a184a140a1a381a081) = box17503_14_gram1667_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a154a165714351a941503153a891a861a851a886a7718387a184a140a1a381a081 box17503_14_gram1667_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a154a165714351a941503153a891a861a8 box17503_14_gram1667_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a1 box17503_14_gram1667_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a251 box17503_14_gram1667_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8 box17503_14_gram1667_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x65a1a671652161808630213061206310321032a88295a28561946084605292a1 box17503_14_gram1667_run40_eq (box17503_14_gram1667_run48_eq))))))

def box17503_14_gram1667 : Tree 11 := .close 56 0x65a1a671652161808630213061206310321032a88295a28561946084605292a186716571a251648021306120321032a8829561945043605292a165714351a2516480215095a8519861945043605275a154a165714351a941503153a891a861a851a886a7718387a184a140a1a381a081
private theorem box17503_14_gram1667_checked : box17503_14_gram1667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1666_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1667_run (by decide +kernel)

private def box17503_14_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1666_right.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a192a143819081a251a94121a095a853a891a861a851a886a784a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1668_run0 : Option (Grid 11) := box17503_14_gram1668_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1668_run0_eq : (box17503_14_gram1666_right.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a192a143819081a251a94121a095a853a891a861a851a886a784a140a1a381a081)) = box17503_14_gram1668_run0 := by decide +kernel

private def box17503_14_gram1668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1668_run0.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a192a143819081a251a94121a095a853a8))).map Grid.toRows)
private def box17503_14_gram1668_run8 : Option (Grid 11) := box17503_14_gram1668_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1668_run8_eq : (box17503_14_gram1668_run0.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a192a143819081a251a94121a095a853a8)) = box17503_14_gram1668_run8 := by decide +kernel

private def box17503_14_gram1668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1668_run8.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a1))).map Grid.toRows)
private def box17503_14_gram1668_run16 : Option (Grid 11) := box17503_14_gram1668_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1668_run16_eq : (box17503_14_gram1668_run8.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a1)) = box17503_14_gram1668_run16 := by decide +kernel

private def box17503_14_gram1668_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1668_run16.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a8))).map Grid.toRows)
private def box17503_14_gram1668_run24 : Option (Grid 11) := box17503_14_gram1668_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1668_run24_eq : (box17503_14_gram1668_run16.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a8)) = box17503_14_gram1668_run24 := by decide +kernel

private def box17503_14_gram1668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1668_run24.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194))).map Grid.toRows)
private def box17503_14_gram1668_run32 : Option (Grid 11) := box17503_14_gram1668_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1668_run32_eq : (box17503_14_gram1668_run24.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194)) = box17503_14_gram1668_run32 := by decide +kernel

private def box17503_14_gram1668_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1668_run32.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251))).map Grid.toRows)
private def box17503_14_gram1668_run40 : Option (Grid 11) := box17503_14_gram1668_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1668_run40_eq : (box17503_14_gram1668_run32.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251)) = box17503_14_gram1668_run40 := by decide +kernel

private def box17503_14_gram1668_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1668_run40.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a82176))).map Grid.toRows)
private def box17503_14_gram1668_run48 : Option (Grid 11) := box17503_14_gram1668_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1668_run48_eq : (box17503_14_gram1668_run40.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a82176)) = box17503_14_gram1668_run48 := by decide +kernel

private def box17503_14_gram1668_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1668_run48.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351))).map Grid.toRows)
private def box17503_14_gram1668_run56 : Option (Grid 11) := box17503_14_gram1668_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1668_run56_eq : (box17503_14_gram1668_run48.bind (run row17503Orientation.signs 8 0x60737092609297629052605292a16571a27172616351)) = box17503_14_gram1668_run56 := by decide +kernel

private def box17503_14_gram1668_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1668_run56.bind (run row17503Orientation.signs 3 0x607370926092))).map Grid.toRows)
private def box17503_14_gram1668_run64 : Option (Grid 11) := box17503_14_gram1668_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1668_run64_eq : (box17503_14_gram1668_run56.bind (run row17503Orientation.signs 3 0x607370926092)) = box17503_14_gram1668_run64 := by decide +kernel

private theorem box17503_14_gram1668_run : box17503_14_gram1666_right.bind (run row17503Orientation.signs 67 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a192a143819081a251a94121a095a853a891a861a851a886a784a140a1a381a081) = box17503_14_gram1668_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a192a143819081a251a94121a095a853a891a861a851a886a784a140a1a381a081 box17503_14_gram1668_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a192a143819081a251a94121a095a853a8 box17503_14_gram1668_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a1 box17503_14_gram1668_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a8 box17503_14_gram1668_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194 box17503_14_gram1668_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251 box17503_14_gram1668_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a82176 box17503_14_gram1668_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x60737092609297629052605292a16571a27172616351 box17503_14_gram1668_run56_eq (box17503_14_gram1668_run64_eq))))))))

def box17503_14_gram1668 : Tree 11 := .close 67 0x60737092609297629052605292a16571a27172616351a2517251652121306120321032a8217682a5a2856194615260526571a2517251648021306120321032a882a582956194718360526571a2512130321064a995a832a887a582a582956194504375a154a192a143819081a251a94121a095a853a891a861a851a886a784a140a1a381a081
private theorem box17503_14_gram1668_checked : box17503_14_gram1668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1666_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1668_run (by decide +kernel)

def box17503_14_gram1666 : Tree 11 := .split 18 0x619475a154a1a25164a95198a941215095a891a851a850a891a4718387a1a081a941a031 8 10 (-95875114386182) box17503_14_gram1667 box17503_14_gram1668
private theorem box17503_14_gram1666_checked : box17503_14_gram1666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1662_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1666_run box17503_14_gram1666_left_eq box17503_14_gram1666_right_eq box17503_14_gram1667_checked box17503_14_gram1668_checked

def box17503_14_gram1662 : Tree 11 := .split 15 0x7451954354a1938175a853a891a851a887a150a1a3814381a08184318031 1 10 (132860030457040) box17503_14_gram1663 box17503_14_gram1666
private theorem box17503_14_gram1662_checked : box17503_14_gram1662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1654_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1662_run box17503_14_gram1662_left_eq box17503_14_gram1662_right_eq box17503_14_gram1663_checked box17503_14_gram1666_checked

def box17503_14_gram1654 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (164730420639040) box17503_14_gram1655 box17503_14_gram1662
theorem box17503_14_gram1654_checked : box17503_14_gram1654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1653_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1654_run box17503_14_gram1654_left_eq box17503_14_gram1654_right_eq box17503_14_gram1655_checked box17503_14_gram1662_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
