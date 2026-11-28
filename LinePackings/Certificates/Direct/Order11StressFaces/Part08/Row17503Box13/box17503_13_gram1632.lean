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
private def box17503_13_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1631_left.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_13_gram1632_run0 : Option (Grid 11) := box17503_13_gram1632_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1632_run0_eq : (box17503_13_gram1631_left.bind (run row17503Orientation.signs 1 0xa941)) = box17503_13_gram1632_run0 := by decide +kernel

private theorem box17503_13_gram1632_run : box17503_13_gram1631_left.bind (run row17503Orientation.signs 1 0xa941) = box17503_13_gram1632_run0 :=
  box17503_13_gram1632_run0_eq

private def box17503_13_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1632_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1632_left : Option (Grid 11) := box17503_13_gram1632_leftRows.map Grid.ofRows
private theorem box17503_13_gram1632_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1632_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1632_left := by decide +kernel

private def box17503_13_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1632_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1632_right : Option (Grid 11) := box17503_13_gram1632_rightRows.map Grid.ofRows
private theorem box17503_13_gram1632_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1632_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1632_right := by decide +kernel

private def box17503_13_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1632_left.bind (run row17503Orientation.signs 8 0x954354a1903153a851a850a1a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram1633_run0 : Option (Grid 11) := box17503_13_gram1633_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1633_run0_eq : (box17503_13_gram1632_left.bind (run row17503Orientation.signs 8 0x954354a1903153a851a850a1a38193814381a0818031)) = box17503_13_gram1633_run0 := by decide +kernel

private def box17503_13_gram1633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1633_run0.bind (run row17503Orientation.signs 3 0x954354a19031))).map Grid.toRows)
private def box17503_13_gram1633_run8 : Option (Grid 11) := box17503_13_gram1633_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1633_run8_eq : (box17503_13_gram1633_run0.bind (run row17503Orientation.signs 3 0x954354a19031)) = box17503_13_gram1633_run8 := by decide +kernel

private theorem box17503_13_gram1633_run : box17503_13_gram1632_left.bind (run row17503Orientation.signs 11 0x954354a1903153a851a850a1a38193814381a0818031) = box17503_13_gram1633_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a1903153a851a850a1a38193814381a0818031 box17503_13_gram1633_run0_eq (box17503_13_gram1633_run8_eq)

private def box17503_13_gram1633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1633_run8 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1633_left : Option (Grid 11) := box17503_13_gram1633_leftRows.map Grid.ofRows
private theorem box17503_13_gram1633_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1633_run8 0 0 1 10 (132157911031555) false = box17503_13_gram1633_left := by decide +kernel

private def box17503_13_gram1633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1633_run8 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1633_right : Option (Grid 11) := box17503_13_gram1633_rightRows.map Grid.ofRows
private theorem box17503_13_gram1633_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1633_run8 0 0 1 10 (132157911031555) true = box17503_13_gram1633_right := by decide +kernel

private def box17503_13_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1633_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a94393a8a943a25121a093a8a9434381a25151a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1634_run0 : Option (Grid 11) := box17503_13_gram1634_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1634_run0_eq : (box17503_13_gram1633_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a94393a8a943a25121a093a8a9434381a25151a884a1a381a081)) = box17503_13_gram1634_run0 := by decide +kernel

private def box17503_13_gram1634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1634_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a94393a8a943a25121a0))).map Grid.toRows)
private def box17503_13_gram1634_run8 : Option (Grid 11) := box17503_13_gram1634_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1634_run8_eq : (box17503_13_gram1634_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a8a94393a8a943a25121a0)) = box17503_13_gram1634_run8 := by decide +kernel

private def box17503_13_gram1634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1634_run8.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_13_gram1634_run16 : Option (Grid 11) := box17503_13_gram1634_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1634_run16_eq : (box17503_13_gram1634_run8.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_13_gram1634_run16 := by decide +kernel

private theorem box17503_13_gram1634_run : box17503_13_gram1633_left.bind (run row17503Orientation.signs 20 0xa25121a0a25121a0a25121a093a8a94393a8a943a25121a093a8a9434381a25151a884a1a381a081) = box17503_13_gram1634_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a25121a093a8a94393a8a943a25121a093a8a9434381a25151a884a1a381a081 box17503_13_gram1634_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a093a8a94393a8a943a25121a0 box17503_13_gram1634_run8_eq (box17503_13_gram1634_run16_eq))

private def box17503_13_gram1634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1634_run16 0 0 8 10 (-70268880283622) false).map Grid.toRows)
private def box17503_13_gram1634_left : Option (Grid 11) := box17503_13_gram1634_leftRows.map Grid.ofRows
private theorem box17503_13_gram1634_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1634_run16 0 0 8 10 (-70268880283622) false = box17503_13_gram1634_left := by decide +kernel

private def box17503_13_gram1634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1634_run16 0 0 8 10 (-70268880283622) true).map Grid.toRows)
private def box17503_13_gram1634_right : Option (Grid 11) := box17503_13_gram1634_rightRows.map Grid.ofRows
private theorem box17503_13_gram1634_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1634_run16 0 0 8 10 (-70268880283622) true = box17503_13_gram1634_right := by decide +kernel

private def box17503_13_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1634_left.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a94392a1a25121a095a893a8a9434381a25121a093a891a851a8a94384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1635_run0 : Option (Grid 11) := box17503_13_gram1635_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1635_run0_eq : (box17503_13_gram1634_left.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a94392a1a25121a095a893a8a9434381a25121a093a891a851a8a94384a1a381a081)) = box17503_13_gram1635_run0 := by decide +kernel

private def box17503_13_gram1635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1635_run0.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a94392a1a25121a095a893a8a9434381a251))).map Grid.toRows)
private def box17503_13_gram1635_run8 : Option (Grid 11) := box17503_13_gram1635_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1635_run8_eq : (box17503_13_gram1635_run0.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a94392a1a25121a095a893a8a9434381a251)) = box17503_13_gram1635_run8 := by decide +kernel

private def box17503_13_gram1635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1635_run8.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a943))).map Grid.toRows)
private def box17503_13_gram1635_run16 : Option (Grid 11) := box17503_13_gram1635_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1635_run16_eq : (box17503_13_gram1635_run8.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a943)) = box17503_13_gram1635_run16 := by decide +kernel

private def box17503_13_gram1635_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1635_run16.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a2514251))).map Grid.toRows)
private def box17503_13_gram1635_run24 : Option (Grid 11) := box17503_13_gram1635_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1635_run24_eq : (box17503_13_gram1635_run16.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a2514251)) = box17503_13_gram1635_run24 := by decide +kernel

private def box17503_13_gram1635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1635_run24.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130))).map Grid.toRows)
private def box17503_13_gram1635_run32 : Option (Grid 11) := box17503_13_gram1635_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1635_run32_eq : (box17503_13_gram1635_run24.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130)) = box17503_13_gram1635_run32 := by decide +kernel

private def box17503_13_gram1635_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1635_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_13_gram1635_run40 : Option (Grid 11) := box17503_13_gram1635_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1635_run40_eq : (box17503_13_gram1635_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_13_gram1635_run40 := by decide +kernel

private theorem box17503_13_gram1635_run : box17503_13_gram1634_left.bind (run row17503Orientation.signs 41 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a94392a1a25121a095a893a8a9434381a25121a093a891a851a8a94384a1a381a081) = box17503_13_gram1635_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a94392a1a25121a095a893a8a9434381a25121a093a891a851a8a94384a1a381a081 box17503_13_gram1635_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a94392a1a25121a095a893a8a9434381a251 box17503_13_gram1635_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a943 box17503_13_gram1635_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a2514251 box17503_13_gram1635_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a821a48294429392a142a1a2512130 box17503_13_gram1635_run32_eq (box17503_13_gram1635_run40_eq)))))

def box17503_13_gram1635 : Tree 11 := .close 41 0x321032a821a48294429392a142a1a2512130321032a8429882a58295a285a25142512130321095a893a832a882a58295a94392a1a25121a095a893a8a9434381a25121a093a891a851a8a94384a1a381a081
private theorem box17503_13_gram1635_checked : box17503_13_gram1635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1634_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1635_run (by decide +kernel)

private def box17503_13_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1634_right.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a251503182a021a095a893a853a891a851a850a89184a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1636_run0 : Option (Grid 11) := box17503_13_gram1636_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1636_run0_eq : (box17503_13_gram1634_right.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a251503182a021a095a893a853a891a851a850a89184a94384a140a1a381a081a25121a0)) = box17503_13_gram1636_run0 := by decide +kernel

private def box17503_13_gram1636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1636_run0.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a251503182a021a095a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram1636_run8 : Option (Grid 11) := box17503_13_gram1636_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1636_run8_eq : (box17503_13_gram1636_run0.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a251503182a021a095a893a853a891a851a850a8)) = box17503_13_gram1636_run8 := by decide +kernel

private def box17503_13_gram1636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1636_run8.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a2515031))).map Grid.toRows)
private def box17503_13_gram1636_run16 : Option (Grid 11) := box17503_13_gram1636_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1636_run16_eq : (box17503_13_gram1636_run8.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a2515031)) = box17503_13_gram1636_run16 := by decide +kernel

private def box17503_13_gram1636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1636_run16.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a943))).map Grid.toRows)
private def box17503_13_gram1636_run24 : Option (Grid 11) := box17503_13_gram1636_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1636_run24_eq : (box17503_13_gram1636_run16.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a943)) = box17503_13_gram1636_run24 := by decide +kernel

private def box17503_13_gram1636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1636_run24.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941))).map Grid.toRows)
private def box17503_13_gram1636_run32 : Option (Grid 11) := box17503_13_gram1636_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1636_run32_eq : (box17503_13_gram1636_run24.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941)) = box17503_13_gram1636_run32 := by decide +kernel

private def box17503_13_gram1636_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1636_run32.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295))).map Grid.toRows)
private def box17503_13_gram1636_run40 : Option (Grid 11) := box17503_13_gram1636_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1636_run40_eq : (box17503_13_gram1636_run32.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295)) = box17503_13_gram1636_run40 := by decide +kernel

private def box17503_13_gram1636_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1636_run40.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a0))).map Grid.toRows)
private def box17503_13_gram1636_run48 : Option (Grid 11) := box17503_13_gram1636_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1636_run48_eq : (box17503_13_gram1636_run40.bind (run row17503Orientation.signs 8 0x205442935043509292a190a150a14381a941a04121a0)) = box17503_13_gram1636_run48 := by decide +kernel

private def box17503_13_gram1636_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1636_run48.bind (run row17503Orientation.signs 3 0x205442935043))).map Grid.toRows)
private def box17503_13_gram1636_run56 : Option (Grid 11) := box17503_13_gram1636_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1636_run56_eq : (box17503_13_gram1636_run48.bind (run row17503Orientation.signs 3 0x205442935043)) = box17503_13_gram1636_run56 := by decide +kernel

private theorem box17503_13_gram1636_run : box17503_13_gram1634_right.bind (run row17503Orientation.signs 59 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a251503182a021a095a893a853a891a851a850a89184a94384a140a1a381a081a25121a0) = box17503_13_gram1636_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a251503182a021a095a893a853a891a851a850a89184a94384a140a1a381a081a25121a0 box17503_13_gram1636_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a251503182a021a095a893a853a891a851a850a8 box17503_13_gram1636_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a2515031 box17503_13_gram1636_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a943 box17503_13_gram1636_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941 box17503_13_gram1636_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295 box17503_13_gram1636_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x205442935043509292a190a150a14381a941a04121a0 box17503_13_gram1636_run48_eq (box17503_13_gram1636_run56_eq)))))))

def box17503_13_gram1636 : Tree 11 := .close 59 0x205442935043509292a190a150a14381a941a04121a08490a2809180321082a993a840988295a28592859184905292a1a2514251a941a04121a08490918095a840988295a94390435043905254a192a14381a251503182a021a095a893a853a891a851a850a89184a94384a140a1a381a081a25121a0
private theorem box17503_13_gram1636_checked : box17503_13_gram1636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1634_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1636_run (by decide +kernel)

def box17503_13_gram1634 : Tree 11 := .split 20 0xa25121a0a25121a0a25121a093a8a94393a8a943a25121a093a8a9434381a25151a884a1a381a081 8 10 (-70268880283622) box17503_13_gram1635 box17503_13_gram1636
private theorem box17503_13_gram1634_checked : box17503_13_gram1634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1633_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1634_run box17503_13_gram1634_left_eq box17503_13_gram1634_right_eq box17503_13_gram1635_checked box17503_13_gram1636_checked

private def box17503_13_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1633_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943a25121a093a8a943a25121a04381a251215091a851a850a891a484a1a381a081))).map Grid.toRows)
private def box17503_13_gram1637_run0 : Option (Grid 11) := box17503_13_gram1637_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1637_run0_eq : (box17503_13_gram1633_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943a25121a093a8a943a25121a04381a251215091a851a850a891a484a1a381a081)) = box17503_13_gram1637_run0 := by decide +kernel

private def box17503_13_gram1637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1637_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943a25121a093a8a943a25121a04381a251))).map Grid.toRows)
private def box17503_13_gram1637_run8 : Option (Grid 11) := box17503_13_gram1637_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1637_run8_eq : (box17503_13_gram1637_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943a25121a093a8a943a25121a04381a251)) = box17503_13_gram1637_run8 := by decide +kernel

private def box17503_13_gram1637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1637_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943))).map Grid.toRows)
private def box17503_13_gram1637_run16 : Option (Grid 11) := box17503_13_gram1637_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1637_run16_eq : (box17503_13_gram1637_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943)) = box17503_13_gram1637_run16 := by decide +kernel

private def box17503_13_gram1637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1637_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_13_gram1637_run24 : Option (Grid 11) := box17503_13_gram1637_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1637_run24_eq : (box17503_13_gram1637_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_13_gram1637_run24 := by decide +kernel

private theorem box17503_13_gram1637_run : box17503_13_gram1633_right.bind (run row17503Orientation.signs 28 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943a25121a093a8a943a25121a04381a251215091a851a850a891a484a1a381a081) = box17503_13_gram1637_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943a25121a093a8a943a25121a04381a251215091a851a850a891a484a1a381a081 box17503_13_gram1637_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943a25121a093a8a943a25121a04381a251 box17503_13_gram1637_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943 box17503_13_gram1637_run16_eq (box17503_13_gram1637_run24_eq)))

private def box17503_13_gram1637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1637_run24 0 0 8 10 (-70268880283622) false).map Grid.toRows)
private def box17503_13_gram1637_left : Option (Grid 11) := box17503_13_gram1637_leftRows.map Grid.ofRows
private theorem box17503_13_gram1637_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1637_run24 0 0 8 10 (-70268880283622) false = box17503_13_gram1637_left := by decide +kernel

private def box17503_13_gram1637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1637_run24 0 0 8 10 (-70268880283622) true).map Grid.toRows)
private def box17503_13_gram1637_right : Option (Grid 11) := box17503_13_gram1637_rightRows.map Grid.ofRows
private theorem box17503_13_gram1637_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1637_run24 0 0 8 10 (-70268880283622) true = box17503_13_gram1637_right := by decide +kernel

private def box17503_13_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1637_left.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a993a832a882a5829592a1a25121a095a8a9434381a25191a851a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1638_run0 : Option (Grid 11) := box17503_13_gram1638_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1638_run0_eq : (box17503_13_gram1637_left.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a993a832a882a5829592a1a25121a095a8a9434381a25191a851a884a1a381a081)) = box17503_13_gram1638_run0 := by decide +kernel

private def box17503_13_gram1638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1638_run0.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a993a832a882a5829592a1a25121a095a8))).map Grid.toRows)
private def box17503_13_gram1638_run8 : Option (Grid 11) := box17503_13_gram1638_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1638_run8_eq : (box17503_13_gram1638_run0.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a993a832a882a5829592a1a25121a095a8)) = box17503_13_gram1638_run8 := by decide +kernel

private def box17503_13_gram1638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1638_run8.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a9))).map Grid.toRows)
private def box17503_13_gram1638_run16 : Option (Grid 11) := box17503_13_gram1638_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1638_run16_eq : (box17503_13_gram1638_run8.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a9)) = box17503_13_gram1638_run16 := by decide +kernel

private def box17503_13_gram1638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1638_run16.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25142512130321032a84296))).map Grid.toRows)
private def box17503_13_gram1638_run24 : Option (Grid 11) := box17503_13_gram1638_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1638_run24_eq : (box17503_13_gram1638_run16.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25142512130321032a84296)) = box17503_13_gram1638_run24 := by decide +kernel

private def box17503_13_gram1638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1638_run24.bind (run row17503Orientation.signs 5 0x321032a821a482944293))).map Grid.toRows)
private def box17503_13_gram1638_run32 : Option (Grid 11) := box17503_13_gram1638_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1638_run32_eq : (box17503_13_gram1638_run24.bind (run row17503Orientation.signs 5 0x321032a821a482944293)) = box17503_13_gram1638_run32 := by decide +kernel

private theorem box17503_13_gram1638_run : box17503_13_gram1637_left.bind (run row17503Orientation.signs 37 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a993a832a882a5829592a1a25121a095a8a9434381a25191a851a884a1a381a081) = box17503_13_gram1638_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a993a832a882a5829592a1a25121a095a8a9434381a25191a851a884a1a381a081 box17503_13_gram1638_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a993a832a882a5829592a1a25121a095a8 box17503_13_gram1638_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a9 box17503_13_gram1638_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a821a48294429392a142a1a25142512130321032a84296 box17503_13_gram1638_run24_eq (box17503_13_gram1638_run32_eq))))

def box17503_13_gram1638 : Tree 11 := .close 37 0x321032a821a48294429392a142a1a25142512130321032a8429682a5a285a94392a1a2512130321064a993a832a882a5829592a1a25121a095a8a9434381a25191a851a884a1a381a081
private theorem box17503_13_gram1638_checked : box17503_13_gram1638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1637_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1638_run (by decide +kernel)

private def box17503_13_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1637_right.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a14381a25121a093a853a851a850a88295a94384a192a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1639_run0 : Option (Grid 11) := box17503_13_gram1639_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1639_run0_eq : (box17503_13_gram1637_right.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a14381a25121a093a853a851a850a88295a94384a192a140a1a381a081a25121a0)) = box17503_13_gram1639_run0 := by decide +kernel

private def box17503_13_gram1639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1639_run0.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a14381a25121a093a853a851a850a88295))).map Grid.toRows)
private def box17503_13_gram1639_run8 : Option (Grid 11) := box17503_13_gram1639_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1639_run8_eq : (box17503_13_gram1639_run0.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a14381a25121a093a853a851a850a88295)) = box17503_13_gram1639_run8 := by decide +kernel

private def box17503_13_gram1639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1639_run8.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a1))).map Grid.toRows)
private def box17503_13_gram1639_run16 : Option (Grid 11) := box17503_13_gram1639_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1639_run16_eq : (box17503_13_gram1639_run8.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a1)) = box17503_13_gram1639_run16 := by decide +kernel

private def box17503_13_gram1639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1639_run16.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a0))).map Grid.toRows)
private def box17503_13_gram1639_run24 : Option (Grid 11) := box17503_13_gram1639_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1639_run24_eq : (box17503_13_gram1639_run16.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a0)) = box17503_13_gram1639_run24 := by decide +kernel

private def box17503_13_gram1639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1639_run24.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a5))).map Grid.toRows)
private def box17503_13_gram1639_run32 : Option (Grid 11) := box17503_13_gram1639_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1639_run32_eq : (box17503_13_gram1639_run24.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a5)) = box17503_13_gram1639_run32 := by decide +kernel

private def box17503_13_gram1639_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1639_run32.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a2515021))).map Grid.toRows)
private def box17503_13_gram1639_run40 : Option (Grid 11) := box17503_13_gram1639_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1639_run40_eq : (box17503_13_gram1639_run32.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a2515021)) = box17503_13_gram1639_run40 := by decide +kernel

private def box17503_13_gram1639_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1639_run40.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a84098))).map Grid.toRows)
private def box17503_13_gram1639_run48 : Option (Grid 11) := box17503_13_gram1639_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1639_run48_eq : (box17503_13_gram1639_run40.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94150219180213043104210321032a84098)) = box17503_13_gram1639_run48 := by decide +kernel

private def box17503_13_gram1639_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1639_run48.bind (run row17503Orientation.signs 7 0x20544293509292a142a1a251a941))).map Grid.toRows)
private def box17503_13_gram1639_run56 : Option (Grid 11) := box17503_13_gram1639_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1639_run56_eq : (box17503_13_gram1639_run48.bind (run row17503Orientation.signs 7 0x20544293509292a142a1a251a941)) = box17503_13_gram1639_run56 := by decide +kernel

private theorem box17503_13_gram1639_run : box17503_13_gram1637_right.bind (run row17503Orientation.signs 63 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a14381a25121a093a853a851a850a88295a94384a192a140a1a381a081a25121a0) = box17503_13_gram1639_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a14381a25121a093a853a851a850a88295a94384a192a140a1a381a081a25121a0 box17503_13_gram1639_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a14381a25121a093a853a851a850a88295 box17503_13_gram1639_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a1 box17503_13_gram1639_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a0 box17503_13_gram1639_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a5 box17503_13_gram1639_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a2515021 box17503_13_gram1639_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x20544293509292a142a1a251a94150219180213043104210321032a84098 box17503_13_gram1639_run48_eq (box17503_13_gram1639_run56_eq)))))))

def box17503_13_gram1639 : Tree 11 := .close 63 0x20544293509292a142a1a251a94150219180213043104210321032a8409882a58295a2859043905292a1a251502191802130321095a893a832a8509882a58295a285a9439043905292a1a25121a095a893a88295a285a943504354a192a14381a25121a093a853a851a850a88295a94384a192a140a1a381a081a25121a0
private theorem box17503_13_gram1639_checked : box17503_13_gram1639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1637_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1639_run (by decide +kernel)

def box17503_13_gram1637 : Tree 11 := .split 28 0xa25121a0a25121a0a25121a095a8a943a25121a093a8a943a25121a093a8a943a25121a04381a251215091a851a850a891a484a1a381a081 8 10 (-70268880283622) box17503_13_gram1638 box17503_13_gram1639
private theorem box17503_13_gram1637_checked : box17503_13_gram1637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1633_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1637_run box17503_13_gram1637_left_eq box17503_13_gram1637_right_eq box17503_13_gram1638_checked box17503_13_gram1639_checked

def box17503_13_gram1633 : Tree 11 := .split 11 0x954354a1903153a851a850a1a38193814381a0818031 1 10 (132157911031555) box17503_13_gram1634 box17503_13_gram1637
private theorem box17503_13_gram1633_checked : box17503_13_gram1633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1632_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1633_run box17503_13_gram1633_left_eq box17503_13_gram1633_right_eq box17503_13_gram1634_checked box17503_13_gram1637_checked

private def box17503_13_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1632_right.bind (run row17503Orientation.signs 8 0x7451954354a193a853a891a851a850a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram1640_run0 : Option (Grid 11) := box17503_13_gram1640_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1640_run0_eq : (box17503_13_gram1632_right.bind (run row17503Orientation.signs 8 0x7451954354a193a853a891a851a850a1a3814381a0818031)) = box17503_13_gram1640_run0 := by decide +kernel

private def box17503_13_gram1640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1640_run0.bind (run row17503Orientation.signs 4 0x7451954354a193a8))).map Grid.toRows)
private def box17503_13_gram1640_run8 : Option (Grid 11) := box17503_13_gram1640_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1640_run8_eq : (box17503_13_gram1640_run0.bind (run row17503Orientation.signs 4 0x7451954354a193a8)) = box17503_13_gram1640_run8 := by decide +kernel

private theorem box17503_13_gram1640_run : box17503_13_gram1632_right.bind (run row17503Orientation.signs 12 0x7451954354a193a853a891a851a850a1a3814381a0818031) = box17503_13_gram1640_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x7451954354a193a853a891a851a850a1a3814381a0818031 box17503_13_gram1640_run0_eq (box17503_13_gram1640_run8_eq)

private def box17503_13_gram1640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1640_run8 0 0 1 10 (132157911031555) false).map Grid.toRows)
private def box17503_13_gram1640_left : Option (Grid 11) := box17503_13_gram1640_leftRows.map Grid.ofRows
private theorem box17503_13_gram1640_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1640_run8 0 0 1 10 (132157911031555) false = box17503_13_gram1640_left := by decide +kernel

private def box17503_13_gram1640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1640_run8 0 0 1 10 (132157911031555) true).map Grid.toRows)
private def box17503_13_gram1640_right : Option (Grid 11) := box17503_13_gram1640_rightRows.map Grid.ofRows
private theorem box17503_13_gram1640_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1640_run8 0 0 1 10 (132157911031555) true = box17503_13_gram1640_right := by decide +kernel

private def box17503_13_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1640_left.bind (run row17503Orientation.signs 3 0x54a151a8a941))).map Grid.toRows)
private def box17503_13_gram1641_run0 : Option (Grid 11) := box17503_13_gram1641_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1641_run0_eq : (box17503_13_gram1640_left.bind (run row17503Orientation.signs 3 0x54a151a8a941)) = box17503_13_gram1641_run0 := by decide +kernel

private theorem box17503_13_gram1641_run : box17503_13_gram1640_left.bind (run row17503Orientation.signs 3 0x54a151a8a941) = box17503_13_gram1641_run0 :=
  box17503_13_gram1641_run0_eq

private def box17503_13_gram1641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1641_run0 0 0 8 10 (-70268880283622) false).map Grid.toRows)
private def box17503_13_gram1641_left : Option (Grid 11) := box17503_13_gram1641_leftRows.map Grid.ofRows
private theorem box17503_13_gram1641_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1641_run0 0 0 8 10 (-70268880283622) false = box17503_13_gram1641_left := by decide +kernel

private def box17503_13_gram1641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1641_run0 0 0 8 10 (-70268880283622) true).map Grid.toRows)
private def box17503_13_gram1641_right : Option (Grid 11) := box17503_13_gram1641_rightRows.map Grid.ofRows
private theorem box17503_13_gram1641_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1641_run0 0 0 8 10 (-70268880283622) true = box17503_13_gram1641_right := by decide +kernel

private def box17503_13_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1641_left.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a58295a94375a154a192a14351a2515031215095a893a853a891a851a850a8a381))).map Grid.toRows)
private def box17503_13_gram1642_run0 : Option (Grid 11) := box17503_13_gram1642_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1642_run0_eq : (box17503_13_gram1641_left.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a58295a94375a154a192a14351a2515031215095a893a853a891a851a850a8a381)) = box17503_13_gram1642_run0 := by decide +kernel

private def box17503_13_gram1642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1642_run0.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a58295a94375a154a192a14351a2515031))).map Grid.toRows)
private def box17503_13_gram1642_run8 : Option (Grid 11) := box17503_13_gram1642_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1642_run8_eq : (box17503_13_gram1642_run0.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a58295a94375a154a192a14351a2515031)) = box17503_13_gram1642_run8 := by decide +kernel

private def box17503_13_gram1642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1642_run8.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a5))).map Grid.toRows)
private def box17503_13_gram1642_run16 : Option (Grid 11) := box17503_13_gram1642_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1642_run16_eq : (box17503_13_gram1642_run8.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a5)) = box17503_13_gram1642_run16 := by decide +kernel

private def box17503_13_gram1642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1642_run16.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a9439243))).map Grid.toRows)
private def box17503_13_gram1642_run24 : Option (Grid 11) := box17503_13_gram1642_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1642_run24_eq : (box17503_13_gram1642_run16.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a9439243)) = box17503_13_gram1642_run24 := by decide +kernel

private def box17503_13_gram1642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1642_run24.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a9))).map Grid.toRows)
private def box17503_13_gram1642_run32 : Option (Grid 11) := box17503_13_gram1642_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1642_run32_eq : (box17503_13_gram1642_run24.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a9)) = box17503_13_gram1642_run32 := by decide +kernel

private def box17503_13_gram1642_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1642_run32.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a5))).map Grid.toRows)
private def box17503_13_gram1642_run40 : Option (Grid 11) := box17503_13_gram1642_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1642_run40_eq : (box17503_13_gram1642_run32.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a5)) = box17503_13_gram1642_run40 := by decide +kernel

private def box17503_13_gram1642_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1642_run40.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254))).map Grid.toRows)
private def box17503_13_gram1642_run48 : Option (Grid 11) := box17503_13_gram1642_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1642_run48_eq : (box17503_13_gram1642_run40.bind (run row17503Orientation.signs 8 0x219442939172976292a142a17261a25172512130612032103254)) = box17503_13_gram1642_run48 := by decide +kernel

private def box17503_13_gram1642_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1642_run48.bind (run row17503Orientation.signs 5 0x219442939172976292a1))).map Grid.toRows)
private def box17503_13_gram1642_run56 : Option (Grid 11) := box17503_13_gram1642_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1642_run56_eq : (box17503_13_gram1642_run48.bind (run row17503Orientation.signs 5 0x219442939172976292a1)) = box17503_13_gram1642_run56 := by decide +kernel

private theorem box17503_13_gram1642_run : box17503_13_gram1641_left.bind (run row17503Orientation.signs 61 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a58295a94375a154a192a14351a2515031215095a893a853a891a851a850a8a381) = box17503_13_gram1642_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a58295a94375a154a192a14351a2515031215095a893a853a891a851a850a8a381 box17503_13_gram1642_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a58295a94375a154a192a14351a2515031 box17503_13_gram1642_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a5 box17503_13_gram1642_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a9439243 box17503_13_gram1642_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a9 box17503_13_gram1642_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a5 box17503_13_gram1642_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x219442939172976292a142a17261a25172512130612032103254 box17503_13_gram1642_run48_eq (box17503_13_gram1642_run56_eq)))))))

def box17503_13_gram1642 : Tree 11 := .close 61 0x219442939172976292a142a17261a25172512130612032103254429392a1a2512130321032a8429682a58295a285605292a1a2512130321064a995a893a832a88295a2856194a94392434351a2514251215064a995a893a882a58295a94375a154a192a14351a2515031215095a893a853a891a851a850a8a381
private theorem box17503_13_gram1642_checked : box17503_13_gram1642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1641_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1642_run (by decide +kernel)

private def box17503_13_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1641_right.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251215095a893a853a851a850a8a381a081))).map Grid.toRows)
private def box17503_13_gram1643_run0 : Option (Grid 11) := box17503_13_gram1643_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1643_run0_eq : (box17503_13_gram1641_right.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251215095a893a853a851a850a8a381a081)) = box17503_13_gram1643_run0 := by decide +kernel

private def box17503_13_gram1643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1643_run0.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251))).map Grid.toRows)
private def box17503_13_gram1643_run8 : Option (Grid 11) := box17503_13_gram1643_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1643_run8_eq : (box17503_13_gram1643_run0.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251)) = box17503_13_gram1643_run8 := by decide +kernel

private def box17503_13_gram1643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1643_run8.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a8))).map Grid.toRows)
private def box17503_13_gram1643_run16 : Option (Grid 11) := box17503_13_gram1643_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1643_run16_eq : (box17503_13_gram1643_run8.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a8)) = box17503_13_gram1643_run16 := by decide +kernel

private def box17503_13_gram1643_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1643_run16.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285))).map Grid.toRows)
private def box17503_13_gram1643_run24 : Option (Grid 11) := box17503_13_gram1643_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1643_run24_eq : (box17503_13_gram1643_run16.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285)) = box17503_13_gram1643_run24 := by decide +kernel

private def box17503_13_gram1643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1643_run24.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a0))).map Grid.toRows)
private def box17503_13_gram1643_run32 : Option (Grid 11) := box17503_13_gram1643_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1643_run32_eq : (box17503_13_gram1643_run24.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a0)) = box17503_13_gram1643_run32 := by decide +kernel

private def box17503_13_gram1643_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1643_run32.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a5))).map Grid.toRows)
private def box17503_13_gram1643_run40 : Option (Grid 11) := box17503_13_gram1643_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1643_run40_eq : (box17503_13_gram1643_run32.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a5)) = box17503_13_gram1643_run40 := by decide +kernel

private def box17503_13_gram1643_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1643_run40.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a251))).map Grid.toRows)
private def box17503_13_gram1643_run48 : Option (Grid 11) := box17503_13_gram1643_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1643_run48_eq : (box17503_13_gram1643_run40.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a251)) = box17503_13_gram1643_run48 := by decide +kernel

private def box17503_13_gram1643_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1643_run48.bind (run row17503Orientation.signs 7 0x312021a43254429392a1a2512130))).map Grid.toRows)
private def box17503_13_gram1643_run56 : Option (Grid 11) := box17503_13_gram1643_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1643_run56_eq : (box17503_13_gram1643_run48.bind (run row17503Orientation.signs 7 0x312021a43254429392a1a2512130)) = box17503_13_gram1643_run56 := by decide +kernel

private theorem box17503_13_gram1643_run : box17503_13_gram1641_right.bind (run row17503Orientation.signs 63 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251215095a893a853a851a850a8a381a081) = box17503_13_gram1643_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251215095a893a853a851a850a8a381a081 box17503_13_gram1643_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251 box17503_13_gram1643_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a8 box17503_13_gram1643_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285 box17503_13_gram1643_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a0 box17503_13_gram1643_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a5 box17503_13_gram1643_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a251 box17503_13_gram1643_run48_eq (box17503_13_gram1643_run56_eq)))))))

def box17503_13_gram1643 : Tree 11 := .close 63 0x312021a43254429392a1a2512130321032a8a2512130321032a882a5a2512130321032a8a2512130321032a882a58295a25121a095a8a285a943a25121a08295a285a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251215095a893a853a851a850a8a381a081
private theorem box17503_13_gram1643_checked : box17503_13_gram1643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1641_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1643_run (by decide +kernel)

def box17503_13_gram1641 : Tree 11 := .split 3 0x54a151a8a941 8 10 (-70268880283622) box17503_13_gram1642 box17503_13_gram1643
private theorem box17503_13_gram1641_checked : box17503_13_gram1641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1640_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1641_run box17503_13_gram1641_left_eq box17503_13_gram1641_right_eq box17503_13_gram1642_checked box17503_13_gram1643_checked

private def box17503_13_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1640_right.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a9419031215093a853a891a861a851a850a886a791a451a487a174a170a1a381a081a941a031))).map Grid.toRows)
private def box17503_13_gram1644_run0 : Option (Grid 11) := box17503_13_gram1644_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run0_eq : (box17503_13_gram1640_right.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a9419031215093a853a891a861a851a850a886a791a451a487a174a170a1a381a081a941a031)) = box17503_13_gram1644_run0 := by decide +kernel

private def box17503_13_gram1644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run0.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a9419031215093a853a891a861a851a850a886a791a4))).map Grid.toRows)
private def box17503_13_gram1644_run8 : Option (Grid 11) := box17503_13_gram1644_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run8_eq : (box17503_13_gram1644_run0.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a9419031215093a853a891a861a851a850a886a791a4)) = box17503_13_gram1644_run8 := by decide +kernel

private def box17503_13_gram1644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run8.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a94190312150))).map Grid.toRows)
private def box17503_13_gram1644_run16 : Option (Grid 11) := box17503_13_gram1644_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run16_eq : (box17503_13_gram1644_run8.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a94190312150)) = box17503_13_gram1644_run16 := by decide +kernel

private def box17503_13_gram1644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run16.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a8))).map Grid.toRows)
private def box17503_13_gram1644_run24 : Option (Grid 11) := box17503_13_gram1644_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run24_eq : (box17503_13_gram1644_run16.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a8)) = box17503_13_gram1644_run24 := by decide +kernel

private def box17503_13_gram1644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run24.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a2856598))).map Grid.toRows)
private def box17503_13_gram1644_run32 : Option (Grid 11) := box17503_13_gram1644_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run32_eq : (box17503_13_gram1644_run24.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a2856598)) = box17503_13_gram1644_run32 := by decide +kernel

private def box17503_13_gram1644_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run32.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121303210))).map Grid.toRows)
private def box17503_13_gram1644_run40 : Option (Grid 11) := box17503_13_gram1644_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run40_eq : (box17503_13_gram1644_run32.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121303210)) = box17503_13_gram1644_run40 := by decide +kernel

private def box17503_13_gram1644_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run40.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a251))).map Grid.toRows)
private def box17503_13_gram1644_run48 : Option (Grid 11) := box17503_13_gram1644_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run48_eq : (box17503_13_gram1644_run40.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a251)) = box17503_13_gram1644_run48 := by decide +kernel

private def box17503_13_gram1644_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run48.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130))).map Grid.toRows)
private def box17503_13_gram1644_run56 : Option (Grid 11) := box17503_13_gram1644_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run56_eq : (box17503_13_gram1644_run48.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130)) = box17503_13_gram1644_run56 := by decide +kernel

private def box17503_13_gram1644_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run56.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a5619432544293))).map Grid.toRows)
private def box17503_13_gram1644_run64 : Option (Grid 11) := box17503_13_gram1644_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run64_eq : (box17503_13_gram1644_run56.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a5619432544293)) = box17503_13_gram1644_run64 := by decide +kernel

private def box17503_13_gram1644_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run64.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a2416521918082302130))).map Grid.toRows)
private def box17503_13_gram1644_run72 : Option (Grid 11) := box17503_13_gram1644_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run72_eq : (box17503_13_gram1644_run64.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a2416521918082302130)) = box17503_13_gram1644_run72 := by decide +kernel

private def box17503_13_gram1644_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run72.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a19081))).map Grid.toRows)
private def box17503_13_gram1644_run80 : Option (Grid 11) := box17503_13_gram1644_run80Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run80_eq : (box17503_13_gram1644_run72.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092608286529052605292a142a140a19081)) = box17503_13_gram1644_run80 := by decide +kernel

private def box17503_13_gram1644_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1644_run80.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092))).map Grid.toRows)
private def box17503_13_gram1644_run88 : Option (Grid 11) := box17503_13_gram1644_run88Rows.map Grid.ofRows
private theorem box17503_13_gram1644_run88_eq : (box17503_13_gram1644_run80.bind (run row17503Orientation.signs 8 0x706460544093708387a274a264926092)) = box17503_13_gram1644_run88 := by decide +kernel

private theorem box17503_13_gram1644_run : box17503_13_gram1640_right.bind (run row17503Orientation.signs 96 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a9419031215093a853a891a861a851a850a886a791a451a487a174a170a1a381a081a941a031) = box17503_13_gram1644_run88 :=
  run_from_eq row17503Orientation.signs 8 88 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a9419031215093a853a891a861a851a850a886a791a451a487a174a170a1a381a081a941a031 box17503_13_gram1644_run0_eq (run_from_eq row17503Orientation.signs 8 80 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a9419031215093a853a891a861a851a850a886a791a4 box17503_13_gram1644_run8_eq (run_from_eq row17503Orientation.signs 8 72 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a94190312150 box17503_13_gram1644_run16_eq (run_from_eq row17503Orientation.signs 8 64 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a8 box17503_13_gram1644_run24_eq (run_from_eq row17503Orientation.signs 8 56 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a2856598 box17503_13_gram1644_run32_eq (run_from_eq row17503Orientation.signs 8 48 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121303210 box17503_13_gram1644_run40_eq (run_from_eq row17503Orientation.signs 8 40 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a251 box17503_13_gram1644_run48_eq (run_from_eq row17503Orientation.signs 8 32 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130 box17503_13_gram1644_run56_eq (run_from_eq row17503Orientation.signs 8 24 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a5619432544293 box17503_13_gram1644_run64_eq (run_from_eq row17503Orientation.signs 8 16 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a2416521918082302130 box17503_13_gram1644_run72_eq (run_from_eq row17503Orientation.signs 8 8 0x706460544093708387a274a264926092608286529052605292a142a140a19081 box17503_13_gram1644_run80_eq (box17503_13_gram1644_run88_eq)))))))))))

def box17503_13_gram1644 : Tree 11 := .close 96 0x706460544093708387a274a264926092608286529052605292a142a140a190817261a251a941a24165219180823021306120321082a9509882a56194325442939052605292a16451a251652150212130321032a85098429682a5905292a1a25150212130321032a882a5a2512130321032a882a5a25121a0a25121a0a285659882956194924365714351425164a995a893a875a154a192a1a251a9419031215093a853a891a861a851a850a886a791a451a487a174a170a1a381a081a941a031
private theorem box17503_13_gram1644_checked : box17503_13_gram1644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1640_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1644_run (by decide +kernel)

def box17503_13_gram1640 : Tree 11 := .split 12 0x7451954354a193a853a891a851a850a1a3814381a0818031 1 10 (132157911031555) box17503_13_gram1641 box17503_13_gram1644
private theorem box17503_13_gram1640_checked : box17503_13_gram1640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1632_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1640_run box17503_13_gram1640_left_eq box17503_13_gram1640_right_eq box17503_13_gram1641_checked box17503_13_gram1644_checked

def box17503_13_gram1632 : Tree 11 := .split 1 0xa941 1 8 (188213684013902) box17503_13_gram1633 box17503_13_gram1640
theorem box17503_13_gram1632_checked : box17503_13_gram1632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1631_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1632_run box17503_13_gram1632_left_eq box17503_13_gram1632_right_eq box17503_13_gram1633_checked box17503_13_gram1640_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
