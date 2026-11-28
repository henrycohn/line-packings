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
private def box17503_11_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1440_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371))).map Grid.toRows)
private def box17503_11_gram1468_run0 : Option (Grid 11) := box17503_11_gram1468_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1468_run0_eq : (box17503_11_gram1440_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371)) = box17503_11_gram1468_run0 := by decide +kernel

private theorem box17503_11_gram1468_run : box17503_11_gram1440_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371) = box17503_11_gram1468_run0 :=
  box17503_11_gram1468_run0_eq

private def box17503_11_gram1468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1468_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1468_left : Option (Grid 11) := box17503_11_gram1468_leftRows.map Grid.ofRows
private theorem box17503_11_gram1468_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1468_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram1468_left := by decide +kernel

private def box17503_11_gram1468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1468_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1468_right : Option (Grid 11) := box17503_11_gram1468_rightRows.map Grid.ofRows
private theorem box17503_11_gram1468_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1468_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram1468_right := by decide +kernel

private def box17503_11_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1468_left.bind (run row17503Orientation.signs 8 0x90315031954354a1438153a851a884a1))).map Grid.toRows)
private def box17503_11_gram1469_run0 : Option (Grid 11) := box17503_11_gram1469_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1469_run0_eq : (box17503_11_gram1468_left.bind (run row17503Orientation.signs 8 0x90315031954354a1438153a851a884a1)) = box17503_11_gram1469_run0 := by decide +kernel

private theorem box17503_11_gram1469_run : box17503_11_gram1468_left.bind (run row17503Orientation.signs 8 0x90315031954354a1438153a851a884a1) = box17503_11_gram1469_run0 :=
  box17503_11_gram1469_run0_eq

private def box17503_11_gram1469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1469_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1469_left : Option (Grid 11) := box17503_11_gram1469_leftRows.map Grid.ofRows
private theorem box17503_11_gram1469_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1469_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1469_left := by decide +kernel

private def box17503_11_gram1469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1469_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1469_right : Option (Grid 11) := box17503_11_gram1469_rightRows.map Grid.ofRows
private theorem box17503_11_gram1469_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1469_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1469_right := by decide +kernel

private def box17503_11_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1469_left.bind (run row17503Orientation.signs 3 0x438184a18031))).map Grid.toRows)
private def box17503_11_gram1470_run0 : Option (Grid 11) := box17503_11_gram1470_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1470_run0_eq : (box17503_11_gram1469_left.bind (run row17503Orientation.signs 3 0x438184a18031)) = box17503_11_gram1470_run0 := by decide +kernel

private theorem box17503_11_gram1470_run : box17503_11_gram1469_left.bind (run row17503Orientation.signs 3 0x438184a18031) = box17503_11_gram1470_run0 :=
  box17503_11_gram1470_run0_eq

private def box17503_11_gram1470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1470_run0 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1470_left : Option (Grid 11) := box17503_11_gram1470_leftRows.map Grid.ofRows
private theorem box17503_11_gram1470_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1470_run0 0 0 1 10 (143232695550819) false = box17503_11_gram1470_left := by decide +kernel

private def box17503_11_gram1470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1470_run0 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1470_right : Option (Grid 11) := box17503_11_gram1470_rightRows.map Grid.ofRows
private theorem box17503_11_gram1470_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1470_run0 0 0 1 10 (143232695550819) true = box17503_11_gram1470_right := by decide +kernel

private def box17503_11_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1470_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a893a8a94392a193a8a9434381a251215093a851a850a8a94384a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1471_run0 : Option (Grid 11) := box17503_11_gram1471_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1471_run0_eq : (box17503_11_gram1470_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a893a8a94392a193a8a9434381a251215093a851a850a8a94384a1a381a081a941)) = box17503_11_gram1471_run0 := by decide +kernel

private def box17503_11_gram1471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1471_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a893a8a94392a193a8a9434381a2512150))).map Grid.toRows)
private def box17503_11_gram1471_run8 : Option (Grid 11) := box17503_11_gram1471_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1471_run8_eq : (box17503_11_gram1471_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a893a8a94392a193a8a9434381a2512150)) = box17503_11_gram1471_run8 := by decide +kernel

private def box17503_11_gram1471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1471_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a8))).map Grid.toRows)
private def box17503_11_gram1471_run16 : Option (Grid 11) := box17503_11_gram1471_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1471_run16_eq : (box17503_11_gram1471_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a8)) = box17503_11_gram1471_run16 := by decide +kernel

private def box17503_11_gram1471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1471_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a251))).map Grid.toRows)
private def box17503_11_gram1471_run24 : Option (Grid 11) := box17503_11_gram1471_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1471_run24_eq : (box17503_11_gram1471_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a25121a0a251)) = box17503_11_gram1471_run24 := by decide +kernel

private def box17503_11_gram1471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1471_run24.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_11_gram1471_run32 : Option (Grid 11) := box17503_11_gram1471_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1471_run32_eq : (box17503_11_gram1471_run24.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_11_gram1471_run32 := by decide +kernel

private theorem box17503_11_gram1471_run : box17503_11_gram1470_left.bind (run row17503Orientation.signs 34 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a893a8a94392a193a8a9434381a251215093a851a850a8a94384a1a381a081a941) = box17503_11_gram1471_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a893a8a94392a193a8a9434381a251215093a851a850a8a94384a1a381a081a941 box17503_11_gram1471_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a893a8a94392a193a8a9434381a2512150 box17503_11_gram1471_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a8 box17503_11_gram1471_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25121a0a285829592a1a25121a0a251 box17503_11_gram1471_run24_eq (box17503_11_gram1471_run32_eq))))

private def box17503_11_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1471_run32 0 0 8 10 (-68374803322186) false).map Grid.toRows)
private def box17503_11_gram1471_left : Option (Grid 11) := box17503_11_gram1471_leftRows.map Grid.ofRows
private theorem box17503_11_gram1471_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1471_run32 0 0 8 10 (-68374803322186) false = box17503_11_gram1471_left := by decide +kernel

private def box17503_11_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1471_run32 0 0 8 10 (-68374803322186) true).map Grid.toRows)
private def box17503_11_gram1471_right : Option (Grid 11) := box17503_11_gram1471_rightRows.map Grid.ofRows
private theorem box17503_11_gram1471_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1471_run32 0 0 8 10 (-68374803322186) true = box17503_11_gram1471_right := by decide +kernel

private def box17503_11_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1471_left.bind (run row17503Orientation.signs 8 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351a2512130321095a893a853a832a891a851a882a5a285a94340a1a381a25121a0))).map Grid.toRows)
private def box17503_11_gram1472_run0 : Option (Grid 11) := box17503_11_gram1472_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1472_run0_eq : (box17503_11_gram1471_left.bind (run row17503Orientation.signs 8 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351a2512130321095a893a853a832a891a851a882a5a285a94340a1a381a25121a0)) = box17503_11_gram1472_run0 := by decide +kernel

private def box17503_11_gram1472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1472_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351a2512130321095a893a853a832a891a8))).map Grid.toRows)
private def box17503_11_gram1472_run8 : Option (Grid 11) := box17503_11_gram1472_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1472_run8_eq : (box17503_11_gram1472_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351a2512130321095a893a853a832a891a8)) = box17503_11_gram1472_run8 := by decide +kernel

private def box17503_11_gram1472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1472_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351))).map Grid.toRows)
private def box17503_11_gram1472_run16 : Option (Grid 11) := box17503_11_gram1472_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1472_run16_eq : (box17503_11_gram1472_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351)) = box17503_11_gram1472_run16 := by decide +kernel

private def box17503_11_gram1472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1472_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a14351a251502191802130321093a832a85098))).map Grid.toRows)
private def box17503_11_gram1472_run24 : Option (Grid 11) := box17503_11_gram1472_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1472_run24_eq : (box17503_11_gram1472_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a14351a251502191802130321093a832a85098)) = box17503_11_gram1472_run24 := by decide +kernel

private def box17503_11_gram1472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1472_run24.bind (run row17503Orientation.signs 6 0x409880944093905292a14351))).map Grid.toRows)
private def box17503_11_gram1472_run32 : Option (Grid 11) := box17503_11_gram1472_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1472_run32_eq : (box17503_11_gram1472_run24.bind (run row17503Orientation.signs 6 0x409880944093905292a14351)) = box17503_11_gram1472_run32 := by decide +kernel

private theorem box17503_11_gram1472_run : box17503_11_gram1471_left.bind (run row17503Orientation.signs 38 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351a2512130321095a893a853a832a891a851a882a5a285a94340a1a381a25121a0) = box17503_11_gram1472_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351a2512130321095a893a853a832a891a851a882a5a285a94340a1a381a25121a0 box17503_11_gram1472_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351a2512130321095a893a853a832a891a8 box17503_11_gram1472_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351 box17503_11_gram1472_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x409880944093905292a14351a251502191802130321093a832a85098 box17503_11_gram1472_run24_eq (box17503_11_gram1472_run32_eq))))

def box17503_11_gram1472 : Tree 11 := .close 38 0x409880944093905292a14351a251502191802130321093a832a8509882a58295a9439043905254a192a14351a2512130321095a893a853a832a891a851a882a5a285a94340a1a381a25121a0
private theorem box17503_11_gram1472_checked : box17503_11_gram1472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1471_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1472_run (by decide +kernel)

private def box17503_11_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1471_right.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a192a14381a251425182a021a064a995a893a891a851a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1473_run0 : Option (Grid 11) := box17503_11_gram1473_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1473_run0_eq : (box17503_11_gram1471_right.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a192a14381a251425182a021a064a995a893a891a851a8a94384a140a1a381a081)) = box17503_11_gram1473_run0 := by decide +kernel

private def box17503_11_gram1473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1473_run0.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a192a14381a251425182a021a064a995a8))).map Grid.toRows)
private def box17503_11_gram1473_run8 : Option (Grid 11) := box17503_11_gram1473_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1473_run8_eq : (box17503_11_gram1473_run0.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a192a14381a251425182a021a064a995a8)) = box17503_11_gram1473_run8 := by decide +kernel

private def box17503_11_gram1473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1473_run8.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a1))).map Grid.toRows)
private def box17503_11_gram1473_run16 : Option (Grid 11) := box17503_11_gram1473_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1473_run16_eq : (box17503_11_gram1473_run8.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a1)) = box17503_11_gram1473_run16 := by decide +kernel

private def box17503_11_gram1473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1473_run16.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a2515021913021303210))).map Grid.toRows)
private def box17503_11_gram1473_run24 : Option (Grid 11) := box17503_11_gram1473_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1473_run24_eq : (box17503_11_gram1473_run16.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a2515021913021303210)) = box17503_11_gram1473_run24 := by decide +kernel

private def box17503_11_gram1473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1473_run24.bind (run row17503Orientation.signs 2 0x20544293))).map Grid.toRows)
private def box17503_11_gram1473_run32 : Option (Grid 11) := box17503_11_gram1473_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1473_run32_eq : (box17503_11_gram1473_run24.bind (run row17503Orientation.signs 2 0x20544293)) = box17503_11_gram1473_run32 := by decide +kernel

private theorem box17503_11_gram1473_run : box17503_11_gram1471_right.bind (run row17503Orientation.signs 34 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a192a14381a251425182a021a064a995a893a891a851a8a94384a140a1a381a081) = box17503_11_gram1473_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a192a14381a251425182a021a064a995a893a891a851a8a94384a140a1a381a081 box17503_11_gram1473_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a192a14381a251425182a021a064a995a8 box17503_11_gram1473_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a1 box17503_11_gram1473_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x20544293509292a142a1a2515021913021303210 box17503_11_gram1473_run24_eq (box17503_11_gram1473_run32_eq))))

def box17503_11_gram1473 : Tree 11 := .close 34 0x20544293509292a142a1a251502191302130321093a832a842968295a9439043905254a192a14381a251425182a021a064a995a893a891a851a8a94384a140a1a381a081
private theorem box17503_11_gram1473_checked : box17503_11_gram1473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1471_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1473_run (by decide +kernel)

def box17503_11_gram1471 : Tree 11 := .split 34 0xa25121a0a25121a0a285829592a1a25121a0a25121a095a8a285a94393a88295a94395a893a8a94392a193a8a9434381a251215093a851a850a8a94384a1a381a081a941 8 10 (-68374803322186) box17503_11_gram1472 box17503_11_gram1473
private theorem box17503_11_gram1471_checked : box17503_11_gram1471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1470_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1471_run box17503_11_gram1471_left_eq box17503_11_gram1471_right_eq box17503_11_gram1472_checked box17503_11_gram1473_checked

private def box17503_11_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1470_right.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a893a882a5a9434381a25193a891a851a850a851a4a94384a1a381a081a941a031))).map Grid.toRows)
private def box17503_11_gram1474_run0 : Option (Grid 11) := box17503_11_gram1474_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1474_run0_eq : (box17503_11_gram1470_right.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a893a882a5a9434381a25193a891a851a850a851a4a94384a1a381a081a941a031)) = box17503_11_gram1474_run0 := by decide +kernel

private def box17503_11_gram1474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1474_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a893a882a5a9434381a25193a891a851a8))).map Grid.toRows)
private def box17503_11_gram1474_run8 : Option (Grid 11) := box17503_11_gram1474_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1474_run8_eq : (box17503_11_gram1474_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a893a882a5a9434381a25193a891a851a8)) = box17503_11_gram1474_run8 := by decide +kernel

private def box17503_11_gram1474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1474_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a8))).map Grid.toRows)
private def box17503_11_gram1474_run16 : Option (Grid 11) := box17503_11_gram1474_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1474_run16_eq : (box17503_11_gram1474_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a8)) = box17503_11_gram1474_run16 := by decide +kernel

private def box17503_11_gram1474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1474_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a8))).map Grid.toRows)
private def box17503_11_gram1474_run24 : Option (Grid 11) := box17503_11_gram1474_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1474_run24_eq : (box17503_11_gram1474_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a8)) = box17503_11_gram1474_run24 := by decide +kernel

private def box17503_11_gram1474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1474_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285))).map Grid.toRows)
private def box17503_11_gram1474_run32 : Option (Grid 11) := box17503_11_gram1474_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1474_run32_eq : (box17503_11_gram1474_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285)) = box17503_11_gram1474_run32 := by decide +kernel

private def box17503_11_gram1474_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1474_run32.bind (run row17503Orientation.signs 7 0x321021a43294429392a142a1a251))).map Grid.toRows)
private def box17503_11_gram1474_run40 : Option (Grid 11) := box17503_11_gram1474_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1474_run40_eq : (box17503_11_gram1474_run32.bind (run row17503Orientation.signs 7 0x321021a43294429392a142a1a251)) = box17503_11_gram1474_run40 := by decide +kernel

private theorem box17503_11_gram1474_run : box17503_11_gram1470_right.bind (run row17503Orientation.signs 47 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a893a882a5a9434381a25193a891a851a850a851a4a94384a1a381a081a941a031) = box17503_11_gram1474_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a893a882a5a9434381a25193a891a851a850a851a4a94384a1a381a081a941a031 box17503_11_gram1474_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a893a882a5a9434381a25193a891a851a8 box17503_11_gram1474_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a8 box17503_11_gram1474_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a8 box17503_11_gram1474_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285 box17503_11_gram1474_run32_eq (box17503_11_gram1474_run40_eq)))))

def box17503_11_gram1474 : Tree 11 := .close 47 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a28591a492a1a25142512130321064a995a832a882a582959285a943a251215095a893a882a5a9434381a25193a891a851a850a851a4a94384a1a381a081a941a031
private theorem box17503_11_gram1474_checked : box17503_11_gram1474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1470_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1474_run (by decide +kernel)

def box17503_11_gram1470 : Tree 11 := .split 3 0x438184a18031 1 10 (143232695550819) box17503_11_gram1471 box17503_11_gram1474
private theorem box17503_11_gram1470_checked : box17503_11_gram1470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1469_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1470_run box17503_11_gram1470_left_eq box17503_11_gram1470_right_eq box17503_11_gram1471_checked box17503_11_gram1474_checked

private def box17503_11_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1469_right.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a893a854a192a1a251a941215053a891a851a850a886a787a150a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1475_run0 : Option (Grid 11) := box17503_11_gram1475_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1475_run0_eq : (box17503_11_gram1469_right.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a893a854a192a1a251a941215053a891a851a850a886a787a150a1a381a0818031)) = box17503_11_gram1475_run0 := by decide +kernel

private def box17503_11_gram1475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1475_run0.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a893a854a192a1a251a941215053a891a8))).map Grid.toRows)
private def box17503_11_gram1475_run8 : Option (Grid 11) := box17503_11_gram1475_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1475_run8_eq : (box17503_11_gram1475_run0.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a893a854a192a1a251a941215053a891a8)) = box17503_11_gram1475_run8 := by decide +kernel

private def box17503_11_gram1475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1475_run8.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a8))).map Grid.toRows)
private def box17503_11_gram1475_run16 : Option (Grid 11) := box17503_11_gram1475_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1475_run16_eq : (box17503_11_gram1475_run8.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a8)) = box17503_11_gram1475_run16 := by decide +kernel

private def box17503_11_gram1475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1475_run16.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a865988295))).map Grid.toRows)
private def box17503_11_gram1475_run24 : Option (Grid 11) := box17503_11_gram1475_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1475_run24_eq : (box17503_11_gram1475_run16.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a865988295)) = box17503_11_gram1475_run24 := by decide +kernel

private def box17503_11_gram1475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1475_run24.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a28590526052))).map Grid.toRows)
private def box17503_11_gram1475_run32 : Option (Grid 11) := box17503_11_gram1475_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1475_run32_eq : (box17503_11_gram1475_run24.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a28590526052)) = box17503_11_gram1475_run32 := by decide +kernel

private def box17503_11_gram1475_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1475_run32.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a2518231652150212130))).map Grid.toRows)
private def box17503_11_gram1475_run40 : Option (Grid 11) := box17503_11_gram1475_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1475_run40_eq : (box17503_11_gram1475_run32.bind (run row17503Orientation.signs 8 0x609440936092608286529052605292a16451a2518231652150212130)) = box17503_11_gram1475_run40 := by decide +kernel

private def box17503_11_gram1475_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1475_run40.bind (run row17503Orientation.signs 6 0x609440936092608286529052))).map Grid.toRows)
private def box17503_11_gram1475_run48 : Option (Grid 11) := box17503_11_gram1475_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1475_run48_eq : (box17503_11_gram1475_run40.bind (run row17503Orientation.signs 6 0x609440936092608286529052)) = box17503_11_gram1475_run48 := by decide +kernel

private theorem box17503_11_gram1475_run : box17503_11_gram1469_right.bind (run row17503Orientation.signs 54 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a893a854a192a1a251a941215053a891a851a850a886a787a150a1a381a0818031) = box17503_11_gram1475_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a893a854a192a1a251a941215053a891a851a850a886a787a150a1a381a0818031 box17503_11_gram1475_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a893a854a192a1a251a941215053a891a8 box17503_11_gram1475_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a8 box17503_11_gram1475_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a865988295 box17503_11_gram1475_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a28590526052 box17503_11_gram1475_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x609440936092608286529052605292a16451a2518231652150212130 box17503_11_gram1475_run40_eq (box17503_11_gram1475_run48_eq))))))

def box17503_11_gram1475 : Tree 11 := .close 54 0x609440936092608286529052605292a16451a25182316521502121306120321032a8509882a5a2859052605292a1a25140315021213032a86598829561949243435142519031321064a995a893a854a192a1a251a941215053a891a851a850a886a787a150a1a381a0818031
private theorem box17503_11_gram1475_checked : box17503_11_gram1475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1469_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1475_run (by decide +kernel)

def box17503_11_gram1469 : Tree 11 := .split 8 0x90315031954354a1438153a851a884a1 1 8 (187267179800668) box17503_11_gram1470 box17503_11_gram1475
private theorem box17503_11_gram1469_checked : box17503_11_gram1469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1468_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1469_run box17503_11_gram1469_left_eq box17503_11_gram1469_right_eq box17503_11_gram1470_checked box17503_11_gram1475_checked

private def box17503_11_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1468_right.bind (run row17503Orientation.signs 6 0x93a854a1a941903153a851a8))).map Grid.toRows)
private def box17503_11_gram1476_run0 : Option (Grid 11) := box17503_11_gram1476_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1476_run0_eq : (box17503_11_gram1468_right.bind (run row17503Orientation.signs 6 0x93a854a1a941903153a851a8)) = box17503_11_gram1476_run0 := by decide +kernel

private theorem box17503_11_gram1476_run : box17503_11_gram1468_right.bind (run row17503Orientation.signs 6 0x93a854a1a941903153a851a8) = box17503_11_gram1476_run0 :=
  box17503_11_gram1476_run0_eq

private def box17503_11_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1476_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1476_left : Option (Grid 11) := box17503_11_gram1476_leftRows.map Grid.ofRows
private theorem box17503_11_gram1476_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1476_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1476_left := by decide +kernel

private def box17503_11_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1476_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1476_right : Option (Grid 11) := box17503_11_gram1476_rightRows.map Grid.ofRows
private theorem box17503_11_gram1476_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1476_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1476_right := by decide +kernel

private def box17503_11_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1476_left.bind (run row17503Orientation.signs 8 0x93a8a9439543438184a150a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1477_run0 : Option (Grid 11) := box17503_11_gram1477_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1477_run0_eq : (box17503_11_gram1476_left.bind (run row17503Orientation.signs 8 0x93a8a9439543438184a150a1a381a0818031)) = box17503_11_gram1477_run0 := by decide +kernel

private def box17503_11_gram1477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1477_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_11_gram1477_run8 : Option (Grid 11) := box17503_11_gram1477_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1477_run8_eq : (box17503_11_gram1477_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_11_gram1477_run8 := by decide +kernel

private theorem box17503_11_gram1477_run : box17503_11_gram1476_left.bind (run row17503Orientation.signs 9 0x93a8a9439543438184a150a1a381a0818031) = box17503_11_gram1477_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a8a9439543438184a150a1a381a0818031 box17503_11_gram1477_run0_eq (box17503_11_gram1477_run8_eq)

private def box17503_11_gram1477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1477_run8 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1477_left : Option (Grid 11) := box17503_11_gram1477_leftRows.map Grid.ofRows
private theorem box17503_11_gram1477_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1477_run8 0 0 1 10 (143232695550819) false = box17503_11_gram1477_left := by decide +kernel

private def box17503_11_gram1477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1477_run8 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1477_right : Option (Grid 11) := box17503_11_gram1477_rightRows.map Grid.ofRows
private theorem box17503_11_gram1477_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1477_run8 0 0 1 10 (143232695550819) true = box17503_11_gram1477_right := by decide +kernel

private def box17503_11_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1477_left.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a943504354a14381a25182a0215095a893a853a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1478_run0 : Option (Grid 11) := box17503_11_gram1478_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1478_run0_eq : (box17503_11_gram1477_left.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a943504354a14381a25182a0215095a893a853a851a850a8a94384a140a1a381a081a251)) = box17503_11_gram1478_run0 := by decide +kernel

private def box17503_11_gram1478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1478_run0.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a943504354a14381a25182a0215095a893a853a8))).map Grid.toRows)
private def box17503_11_gram1478_run8 : Option (Grid 11) := box17503_11_gram1478_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1478_run8_eq : (box17503_11_gram1478_run0.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a943504354a14381a25182a0215095a893a853a8)) = box17503_11_gram1478_run8 := by decide +kernel

private def box17503_11_gram1478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1478_run8.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a9435043))).map Grid.toRows)
private def box17503_11_gram1478_run16 : Option (Grid 11) := box17503_11_gram1478_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1478_run16_eq : (box17503_11_gram1478_run8.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a9435043)) = box17503_11_gram1478_run16 := by decide +kernel

private def box17503_11_gram1478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1478_run16.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a251))).map Grid.toRows)
private def box17503_11_gram1478_run24 : Option (Grid 11) := box17503_11_gram1478_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1478_run24_eq : (box17503_11_gram1478_run16.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a251)) = box17503_11_gram1478_run24 := by decide +kernel

private def box17503_11_gram1478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1478_run24.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052))).map Grid.toRows)
private def box17503_11_gram1478_run32 : Option (Grid 11) := box17503_11_gram1478_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1478_run32_eq : (box17503_11_gram1478_run24.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052)) = box17503_11_gram1478_run32 := by decide +kernel

private def box17503_11_gram1478_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1478_run32.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a943))).map Grid.toRows)
private def box17503_11_gram1478_run40 : Option (Grid 11) := box17503_11_gram1478_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1478_run40_eq : (box17503_11_gram1478_run32.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a943)) = box17503_11_gram1478_run40 := by decide +kernel

private def box17503_11_gram1478_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1478_run40.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a943904390524381))).map Grid.toRows)
private def box17503_11_gram1478_run48 : Option (Grid 11) := box17503_11_gram1478_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1478_run48_eq : (box17503_11_gram1478_run40.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a943904390524381)) = box17503_11_gram1478_run48 := by decide +kernel

private def box17503_11_gram1478_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1478_run48.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a09850984098))).map Grid.toRows)
private def box17503_11_gram1478_run56 : Option (Grid 11) := box17503_11_gram1478_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1478_run56_eq : (box17503_11_gram1478_run48.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250324082a993a832a84298a09850984098)) = box17503_11_gram1478_run56 := by decide +kernel

private def box17503_11_gram1478_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1478_run56.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250))).map Grid.toRows)
private def box17503_11_gram1478_run64 : Option (Grid 11) := box17503_11_gram1478_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1478_run64_eq : (box17503_11_gram1478_run56.bind (run row17503Orientation.signs 8 0x439292a121a03290a280428091804250)) = box17503_11_gram1478_run64 := by decide +kernel

private theorem box17503_11_gram1478_run : box17503_11_gram1477_left.bind (run row17503Orientation.signs 72 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a943504354a14381a25182a0215095a893a853a851a850a8a94384a140a1a381a081a251) = box17503_11_gram1478_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a943504354a14381a25182a0215095a893a853a851a850a8a94384a140a1a381a081a251 box17503_11_gram1478_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a943504354a14381a25182a0215095a893a853a8 box17503_11_gram1478_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a9435043 box17503_11_gram1478_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a251 box17503_11_gram1478_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052 box17503_11_gram1478_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a943 box17503_11_gram1478_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a943904390524381 box17503_11_gram1478_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x439292a121a03290a280428091804250324082a993a832a84298a09850984098 box17503_11_gram1478_run56_eq (box17503_11_gram1478_run64_eq))))))))

def box17503_11_gram1478 : Tree 11 := .close 72 0x439292a121a03290a280428091804250324082a993a832a84298a098509840988295a28592859184a94390439052438182a0849095a893a85098a2859285a94350439052438182a08490a28592859052425182a095a88295a2859285a943a25182a021a095a893a882959285a943504354a14381a25182a0215095a893a853a851a850a8a94384a140a1a381a081a251
private theorem box17503_11_gram1478_checked : box17503_11_gram1478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1477_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1478_run (by decide +kernel)

private def box17503_11_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1477_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a14381a251215095a893a891a851a850a891a451a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1479_run0 : Option (Grid 11) := box17503_11_gram1479_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run0_eq : (box17503_11_gram1477_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a14381a251215095a893a891a851a850a891a451a4a94384a154a140a1a381a081)) = box17503_11_gram1479_run0 := by decide +kernel

private def box17503_11_gram1479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1479_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a14381a251215095a893a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram1479_run8 : Option (Grid 11) := box17503_11_gram1479_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run8_eq : (box17503_11_gram1479_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a14381a251215095a893a891a851a850a8)) = box17503_11_gram1479_run8 := by decide +kernel

private def box17503_11_gram1479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1479_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a1))).map Grid.toRows)
private def box17503_11_gram1479_run16 : Option (Grid 11) := box17503_11_gram1479_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run16_eq : (box17503_11_gram1479_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a1)) = box17503_11_gram1479_run16 := by decide +kernel

private def box17503_11_gram1479_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1479_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a8))).map Grid.toRows)
private def box17503_11_gram1479_run24 : Option (Grid 11) := box17503_11_gram1479_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run24_eq : (box17503_11_gram1479_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a8)) = box17503_11_gram1479_run24 := by decide +kernel

private def box17503_11_gram1479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1479_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943))).map Grid.toRows)
private def box17503_11_gram1479_run32 : Option (Grid 11) := box17503_11_gram1479_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run32_eq : (box17503_11_gram1479_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943)) = box17503_11_gram1479_run32 := by decide +kernel

private def box17503_11_gram1479_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1479_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a8829592859043))).map Grid.toRows)
private def box17503_11_gram1479_run40 : Option (Grid 11) := box17503_11_gram1479_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run40_eq : (box17503_11_gram1479_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a8829592859043)) = box17503_11_gram1479_run40 := by decide +kernel

private def box17503_11_gram1479_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1479_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941))).map Grid.toRows)
private def box17503_11_gram1479_run48 : Option (Grid 11) := box17503_11_gram1479_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run48_eq : (box17503_11_gram1479_run40.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941)) = box17503_11_gram1479_run48 := by decide +kernel

private def box17503_11_gram1479_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1479_run48.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130))).map Grid.toRows)
private def box17503_11_gram1479_run56 : Option (Grid 11) := box17503_11_gram1479_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run56_eq : (box17503_11_gram1479_run48.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130)) = box17503_11_gram1479_run56 := by decide +kernel

private def box17503_11_gram1479_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1479_run56.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a590439052))).map Grid.toRows)
private def box17503_11_gram1479_run64 : Option (Grid 11) := box17503_11_gram1479_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run64_eq : (box17503_11_gram1479_run56.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a590439052)) = box17503_11_gram1479_run64 := by decide +kernel

private def box17503_11_gram1479_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1479_run64.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a2809280213043103210))).map Grid.toRows)
private def box17503_11_gram1479_run72 : Option (Grid 11) := box17503_11_gram1479_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run72_eq : (box17503_11_gram1479_run64.bind (run row17503Orientation.signs 8 0x943292a142a1a2913281a9213290a2809280213043103210)) = box17503_11_gram1479_run72 := by decide +kernel

private def box17503_11_gram1479_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1479_run72.bind (run row17503Orientation.signs 4 0x943292a142a1a291))).map Grid.toRows)
private def box17503_11_gram1479_run80 : Option (Grid 11) := box17503_11_gram1479_run80Rows.map Grid.ofRows
private theorem box17503_11_gram1479_run80_eq : (box17503_11_gram1479_run72.bind (run row17503Orientation.signs 4 0x943292a142a1a291)) = box17503_11_gram1479_run80 := by decide +kernel

private theorem box17503_11_gram1479_run : box17503_11_gram1477_right.bind (run row17503Orientation.signs 84 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a14381a251215095a893a891a851a850a891a451a4a94384a154a140a1a381a081) = box17503_11_gram1479_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a14381a251215095a893a891a851a850a891a451a4a94384a154a140a1a381a081 box17503_11_gram1479_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a14381a251215095a893a891a851a850a8 box17503_11_gram1479_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a1 box17503_11_gram1479_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a8 box17503_11_gram1479_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943 box17503_11_gram1479_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a8829592859043 box17503_11_gram1479_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941 box17503_11_gram1479_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130 box17503_11_gram1479_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a590439052 box17503_11_gram1479_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x943292a142a1a2913281a9213290a2809280213043103210 box17503_11_gram1479_run72_eq (box17503_11_gram1479_run80_eq))))))))))

def box17503_11_gram1479 : Tree 11 := .close 84 0x943292a142a1a2913281a9213290a280928021304310321082a932a993a84098429682a59043905292a14381a251a9415021849091802130321064a995a893a832a89052a251a941918091302130321032a88295928590439052a25182a021a095a8a2859285a943a25182a021a08295a285a25121a095a893a892a8829591a451a4a94354a192a14381a251215095a893a891a851a850a891a451a4a94384a154a140a1a381a081
private theorem box17503_11_gram1479_checked : box17503_11_gram1479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1477_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1479_run (by decide +kernel)

def box17503_11_gram1477 : Tree 11 := .split 9 0x93a8a9439543438184a150a1a381a0818031 1 10 (143232695550819) box17503_11_gram1478 box17503_11_gram1479
private theorem box17503_11_gram1477_checked : box17503_11_gram1477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1476_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1477_run box17503_11_gram1477_left_eq box17503_11_gram1477_right_eq box17503_11_gram1478_checked box17503_11_gram1479_checked

private def box17503_11_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1476_right.bind (run row17503Orientation.signs 4 0x9543438184318031))).map Grid.toRows)
private def box17503_11_gram1480_run0 : Option (Grid 11) := box17503_11_gram1480_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1480_run0_eq : (box17503_11_gram1476_right.bind (run row17503Orientation.signs 4 0x9543438184318031)) = box17503_11_gram1480_run0 := by decide +kernel

private theorem box17503_11_gram1480_run : box17503_11_gram1476_right.bind (run row17503Orientation.signs 4 0x9543438184318031) = box17503_11_gram1480_run0 :=
  box17503_11_gram1480_run0_eq

private def box17503_11_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1480_run0 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1480_left : Option (Grid 11) := box17503_11_gram1480_leftRows.map Grid.ofRows
private theorem box17503_11_gram1480_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1480_run0 0 0 1 10 (143232695550819) false = box17503_11_gram1480_left := by decide +kernel

private def box17503_11_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1480_run0 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1480_right : Option (Grid 11) := box17503_11_gram1480_rightRows.map Grid.ofRows
private theorem box17503_11_gram1480_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1480_run0 0 0 1 10 (143232695550819) true = box17503_11_gram1480_right := by decide +kernel

private def box17503_11_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1480_left.bind (run row17503Orientation.signs 8 0x93a882959285a251215095a882a5a94354a14381a251503193a853a851a884a1a381))).map Grid.toRows)
private def box17503_11_gram1481_run0 : Option (Grid 11) := box17503_11_gram1481_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1481_run0_eq : (box17503_11_gram1480_left.bind (run row17503Orientation.signs 8 0x93a882959285a251215095a882a5a94354a14381a251503193a853a851a884a1a381)) = box17503_11_gram1481_run0 := by decide +kernel

private def box17503_11_gram1481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1481_run0.bind (run row17503Orientation.signs 8 0x93a882959285a251215095a882a5a94354a1))).map Grid.toRows)
private def box17503_11_gram1481_run8 : Option (Grid 11) := box17503_11_gram1481_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1481_run8_eq : (box17503_11_gram1481_run0.bind (run row17503Orientation.signs 8 0x93a882959285a251215095a882a5a94354a1)) = box17503_11_gram1481_run8 := by decide +kernel

private def box17503_11_gram1481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1481_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_11_gram1481_run16 : Option (Grid 11) := box17503_11_gram1481_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1481_run16_eq : (box17503_11_gram1481_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_11_gram1481_run16 := by decide +kernel

private theorem box17503_11_gram1481_run : box17503_11_gram1480_left.bind (run row17503Orientation.signs 17 0x93a882959285a251215095a882a5a94354a14381a251503193a853a851a884a1a381) = box17503_11_gram1481_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a882959285a251215095a882a5a94354a14381a251503193a853a851a884a1a381 box17503_11_gram1481_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a882959285a251215095a882a5a94354a1 box17503_11_gram1481_run8_eq (box17503_11_gram1481_run16_eq))

private def box17503_11_gram1481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1481_run16 0 0 8 10 (-55898487950747) false).map Grid.toRows)
private def box17503_11_gram1481_left : Option (Grid 11) := box17503_11_gram1481_leftRows.map Grid.ofRows
private theorem box17503_11_gram1481_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1481_run16 0 0 8 10 (-55898487950747) false = box17503_11_gram1481_left := by decide +kernel

private def box17503_11_gram1481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1481_run16 0 0 8 10 (-55898487950747) true).map Grid.toRows)
private def box17503_11_gram1481_right : Option (Grid 11) := box17503_11_gram1481_rightRows.map Grid.ofRows
private theorem box17503_11_gram1481_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1481_run16 0 0 8 10 (-55898487950747) true = box17503_11_gram1481_right := by decide +kernel

private def box17503_11_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1481_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a14351a2512130321093a832a8429682959285a94321a064a995a893a853a891a851a882a5a285a943a381a081))).map Grid.toRows)
private def box17503_11_gram1482_run0 : Option (Grid 11) := box17503_11_gram1482_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1482_run0_eq : (box17503_11_gram1481_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a14351a2512130321093a832a8429682959285a94321a064a995a893a853a891a851a882a5a285a943a381a081)) = box17503_11_gram1482_run0 := by decide +kernel

private def box17503_11_gram1482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1482_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a14351a2512130321093a832a8429682959285a94321a064a995a893a8))).map Grid.toRows)
private def box17503_11_gram1482_run8 : Option (Grid 11) := box17503_11_gram1482_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1482_run8_eq : (box17503_11_gram1482_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a14351a2512130321093a832a8429682959285a94321a064a995a893a8)) = box17503_11_gram1482_run8 := by decide +kernel

private def box17503_11_gram1482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1482_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a14351a2512130321093a832a8))).map Grid.toRows)
private def box17503_11_gram1482_run16 : Option (Grid 11) := box17503_11_gram1482_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1482_run16_eq : (box17503_11_gram1482_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a14351a2512130321093a832a8)) = box17503_11_gram1482_run16 := by decide +kernel

private def box17503_11_gram1482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1482_run16.bind (run row17503Orientation.signs 3 0x321021a43254))).map Grid.toRows)
private def box17503_11_gram1482_run24 : Option (Grid 11) := box17503_11_gram1482_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1482_run24_eq : (box17503_11_gram1482_run16.bind (run row17503Orientation.signs 3 0x321021a43254)) = box17503_11_gram1482_run24 := by decide +kernel

private theorem box17503_11_gram1482_run : box17503_11_gram1481_left.bind (run row17503Orientation.signs 27 0x321021a43254429392a14351a2512130321093a832a8429682959285a94321a064a995a893a853a891a851a882a5a285a943a381a081) = box17503_11_gram1482_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321021a43254429392a14351a2512130321093a832a8429682959285a94321a064a995a893a853a891a851a882a5a285a943a381a081 box17503_11_gram1482_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a43254429392a14351a2512130321093a832a8429682959285a94321a064a995a893a8 box17503_11_gram1482_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a43254429392a14351a2512130321093a832a8 box17503_11_gram1482_run16_eq (box17503_11_gram1482_run24_eq)))

def box17503_11_gram1482 : Tree 11 := .close 27 0x321021a43254429392a14351a2512130321093a832a8429682959285a94321a064a995a893a853a891a851a882a5a285a943a381a081
private theorem box17503_11_gram1482_checked : box17503_11_gram1482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1481_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1482_run (by decide +kernel)

private def box17503_11_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1481_right.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a14351a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1483_run0 : Option (Grid 11) := box17503_11_gram1483_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1483_run0_eq : (box17503_11_gram1481_right.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a14351a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081)) = box17503_11_gram1483_run0 := by decide +kernel

private def box17503_11_gram1483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1483_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a14351a251503121a095a893a853a891a8))).map Grid.toRows)
private def box17503_11_gram1483_run8 : Option (Grid 11) := box17503_11_gram1483_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1483_run8_eq : (box17503_11_gram1483_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a14351a251503121a095a893a853a891a8)) = box17503_11_gram1483_run8 := by decide +kernel

private def box17503_11_gram1483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1483_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a1))).map Grid.toRows)
private def box17503_11_gram1483_run16 : Option (Grid 11) := box17503_11_gram1483_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1483_run16_eq : (box17503_11_gram1483_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a1)) = box17503_11_gram1483_run16 := by decide +kernel

private def box17503_11_gram1483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1483_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321095a893a8))).map Grid.toRows)
private def box17503_11_gram1483_run24 : Option (Grid 11) := box17503_11_gram1483_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1483_run24_eq : (box17503_11_gram1483_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321095a893a8)) = box17503_11_gram1483_run24 := by decide +kernel

private def box17503_11_gram1483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1483_run24.bind (run row17503Orientation.signs 4 0x4098809440939052))).map Grid.toRows)
private def box17503_11_gram1483_run32 : Option (Grid 11) := box17503_11_gram1483_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1483_run32_eq : (box17503_11_gram1483_run24.bind (run row17503Orientation.signs 4 0x4098809440939052)) = box17503_11_gram1483_run32 := by decide +kernel

private theorem box17503_11_gram1483_run : box17503_11_gram1481_right.bind (run row17503Orientation.signs 36 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a14351a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081) = box17503_11_gram1483_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a14351a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081 box17503_11_gram1483_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a14351a251503121a095a893a853a891a8 box17503_11_gram1483_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a1 box17503_11_gram1483_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x409880944093905292a1a251502191802130321095a893a8 box17503_11_gram1483_run24_eq (box17503_11_gram1483_run32_eq))))

def box17503_11_gram1483 : Tree 11 := .close 36 0x409880944093905292a1a251502191802130321095a893a832a8509882a58295a9439043905292a14351a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081
private theorem box17503_11_gram1483_checked : box17503_11_gram1483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1481_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1483_run (by decide +kernel)

def box17503_11_gram1481 : Tree 11 := .split 17 0x93a882959285a251215095a882a5a94354a14381a251503193a853a851a884a1a381 8 10 (-55898487950747) box17503_11_gram1482 box17503_11_gram1483
private theorem box17503_11_gram1481_checked : box17503_11_gram1481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1480_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1481_run box17503_11_gram1481_left_eq box17503_11_gram1481_right_eq box17503_11_gram1482_checked box17503_11_gram1483_checked

private def box17503_11_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1480_right.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321032a8429682959285a251215064a995a893a882a5a251a941503153a891a851a891a451a4a381))).map Grid.toRows)
private def box17503_11_gram1484_run0 : Option (Grid 11) := box17503_11_gram1484_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1484_run0_eq : (box17503_11_gram1480_right.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321032a8429682959285a251215064a995a893a882a5a251a941503153a891a851a891a451a4a381)) = box17503_11_gram1484_run0 := by decide +kernel

private def box17503_11_gram1484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1484_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321032a8429682959285a251215064a995a893a882a5a251))).map Grid.toRows)
private def box17503_11_gram1484_run8 : Option (Grid 11) := box17503_11_gram1484_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1484_run8_eq : (box17503_11_gram1484_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321032a8429682959285a251215064a995a893a882a5a251)) = box17503_11_gram1484_run8 := by decide +kernel

private def box17503_11_gram1484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1484_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321032a842968295))).map Grid.toRows)
private def box17503_11_gram1484_run16 : Option (Grid 11) := box17503_11_gram1484_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1484_run16_eq : (box17503_11_gram1484_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a14351a25142512130321032a842968295)) = box17503_11_gram1484_run16 := by decide +kernel

private def box17503_11_gram1484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1484_run16.bind (run row17503Orientation.signs 5 0x321021a43294429392a1))).map Grid.toRows)
private def box17503_11_gram1484_run24 : Option (Grid 11) := box17503_11_gram1484_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1484_run24_eq : (box17503_11_gram1484_run16.bind (run row17503Orientation.signs 5 0x321021a43294429392a1)) = box17503_11_gram1484_run24 := by decide +kernel

private theorem box17503_11_gram1484_run : box17503_11_gram1480_right.bind (run row17503Orientation.signs 29 0x321021a43294429392a14351a25142512130321032a8429682959285a251215064a995a893a882a5a251a941503153a891a851a891a451a4a381) = box17503_11_gram1484_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321021a43294429392a14351a25142512130321032a8429682959285a251215064a995a893a882a5a251a941503153a891a851a891a451a4a381 box17503_11_gram1484_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a43294429392a14351a25142512130321032a8429682959285a251215064a995a893a882a5a251 box17503_11_gram1484_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a43294429392a14351a25142512130321032a842968295 box17503_11_gram1484_run16_eq (box17503_11_gram1484_run24_eq)))

def box17503_11_gram1484 : Tree 11 := .close 29 0x321021a43294429392a14351a25142512130321032a8429682959285a251215064a995a893a882a5a251a941503153a891a851a891a451a4a381
private theorem box17503_11_gram1484_checked : box17503_11_gram1484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1480_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1484_run (by decide +kernel)

def box17503_11_gram1480 : Tree 11 := .split 4 0x9543438184318031 1 10 (143232695550819) box17503_11_gram1481 box17503_11_gram1484
private theorem box17503_11_gram1480_checked : box17503_11_gram1480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1476_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1480_run box17503_11_gram1480_left_eq box17503_11_gram1480_right_eq box17503_11_gram1481_checked box17503_11_gram1484_checked

def box17503_11_gram1476 : Tree 11 := .split 6 0x93a854a1a941903153a851a8 1 8 (187267179800668) box17503_11_gram1477 box17503_11_gram1480
private theorem box17503_11_gram1476_checked : box17503_11_gram1476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1468_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1476_run box17503_11_gram1476_left_eq box17503_11_gram1476_right_eq box17503_11_gram1477_checked box17503_11_gram1480_checked

def box17503_11_gram1468 : Tree 11 := .split 5 0x938191a891a451a4a371 8 10 (-62136645636466) box17503_11_gram1469 box17503_11_gram1476
theorem box17503_11_gram1468_checked : box17503_11_gram1468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1440_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1468_run box17503_11_gram1468_left_eq box17503_11_gram1468_right_eq box17503_11_gram1469_checked box17503_11_gram1476_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
