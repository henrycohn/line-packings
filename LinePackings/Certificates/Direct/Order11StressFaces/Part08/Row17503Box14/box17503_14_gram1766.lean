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
private theorem box17503_14_gram1766_run : box17503_14_gram1765_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1765_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1765_left

private def box17503_14_gram1766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1765_left 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1766_left : Option (Grid 11) := box17503_14_gram1766_leftRows.map Grid.ofRows
private theorem box17503_14_gram1766_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1765_left 0 0 1 8 (188687280159868) false = box17503_14_gram1766_left := by decide +kernel

private def box17503_14_gram1766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1765_left 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1766_right : Option (Grid 11) := box17503_14_gram1766_rightRows.map Grid.ofRows
private theorem box17503_14_gram1766_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1765_left 0 0 1 8 (188687280159868) true = box17503_14_gram1766_right := by decide +kernel

private def box17503_14_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1766_left.bind (run row17503Orientation.signs 8 0x9031954354a1438153a851a884a1a3818031))).map Grid.toRows)
private def box17503_14_gram1767_run0 : Option (Grid 11) := box17503_14_gram1767_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1767_run0_eq : (box17503_14_gram1766_left.bind (run row17503Orientation.signs 8 0x9031954354a1438153a851a884a1a3818031)) = box17503_14_gram1767_run0 := by decide +kernel

private def box17503_14_gram1767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1767_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_14_gram1767_run8 : Option (Grid 11) := box17503_14_gram1767_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1767_run8_eq : (box17503_14_gram1767_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_14_gram1767_run8 := by decide +kernel

private theorem box17503_14_gram1767_run : box17503_14_gram1766_left.bind (run row17503Orientation.signs 9 0x9031954354a1438153a851a884a1a3818031) = box17503_14_gram1767_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9031954354a1438153a851a884a1a3818031 box17503_14_gram1767_run0_eq (box17503_14_gram1767_run8_eq)

private def box17503_14_gram1767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1767_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1767_left : Option (Grid 11) := box17503_14_gram1767_leftRows.map Grid.ofRows
private theorem box17503_14_gram1767_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1767_run8 0 0 1 10 (132860030457040) false = box17503_14_gram1767_left := by decide +kernel

private def box17503_14_gram1767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1767_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1767_right : Option (Grid 11) := box17503_14_gram1767_rightRows.map Grid.ofRows
private theorem box17503_14_gram1767_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1767_run8 0 0 1 10 (132860030457040) true = box17503_14_gram1767_right := by decide +kernel

private def box17503_14_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1767_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a04381a25151a884a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1768_run0 : Option (Grid 11) := box17503_14_gram1768_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1768_run0_eq : (box17503_14_gram1767_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a04381a25151a884a1a381a081a941)) = box17503_14_gram1768_run0 := by decide +kernel

private def box17503_14_gram1768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1768_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a251))).map Grid.toRows)
private def box17503_14_gram1768_run8 : Option (Grid 11) := box17503_14_gram1768_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1768_run8_eq : (box17503_14_gram1768_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a251)) = box17503_14_gram1768_run8 := by decide +kernel

private def box17503_14_gram1768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1768_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_14_gram1768_run16 : Option (Grid 11) := box17503_14_gram1768_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1768_run16_eq : (box17503_14_gram1768_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_14_gram1768_run16 := by decide +kernel

private theorem box17503_14_gram1768_run : box17503_14_gram1767_left.bind (run row17503Orientation.signs 17 0xa25121a093a8a943a25121a093a8a943a25121a04381a25151a884a1a381a081a941) = box17503_14_gram1768_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa25121a093a8a943a25121a093a8a943a25121a04381a25151a884a1a381a081a941 box17503_14_gram1768_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a093a8a943a25121a093a8a943a251 box17503_14_gram1768_run8_eq (box17503_14_gram1768_run16_eq))

private def box17503_14_gram1768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1768_run16 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1768_left : Option (Grid 11) := box17503_14_gram1768_leftRows.map Grid.ofRows
private theorem box17503_14_gram1768_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1768_run16 0 0 8 10 (-71218503672276) false = box17503_14_gram1768_left := by decide +kernel

private def box17503_14_gram1768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1768_run16 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1768_right : Option (Grid 11) := box17503_14_gram1768_rightRows.map Grid.ofRows
private theorem box17503_14_gram1768_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1768_run16 0 0 8 10 (-71218503672276) true = box17503_14_gram1768_right := by decide +kernel

private def box17503_14_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1768_left.bind (run row17503Orientation.signs 8 0xa285a25121a093a88295a94392a1a25121a095a893a8a9434381a25193a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1769_run0 : Option (Grid 11) := box17503_14_gram1769_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1769_run0_eq : (box17503_14_gram1768_left.bind (run row17503Orientation.signs 8 0xa285a25121a093a88295a94392a1a25121a095a893a8a9434381a25193a851a850a8a94384a1a381a081)) = box17503_14_gram1769_run0 := by decide +kernel

private def box17503_14_gram1769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1769_run0.bind (run row17503Orientation.signs 8 0xa285a25121a093a88295a94392a1a25121a095a893a8a9434381))).map Grid.toRows)
private def box17503_14_gram1769_run8 : Option (Grid 11) := box17503_14_gram1769_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1769_run8_eq : (box17503_14_gram1769_run0.bind (run row17503Orientation.signs 8 0xa285a25121a093a88295a94392a1a25121a095a893a8a9434381)) = box17503_14_gram1769_run8 := by decide +kernel

private def box17503_14_gram1769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1769_run8.bind (run row17503Orientation.signs 5 0xa285a25121a093a88295))).map Grid.toRows)
private def box17503_14_gram1769_run16 : Option (Grid 11) := box17503_14_gram1769_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1769_run16_eq : (box17503_14_gram1769_run8.bind (run row17503Orientation.signs 5 0xa285a25121a093a88295)) = box17503_14_gram1769_run16 := by decide +kernel

private theorem box17503_14_gram1769_run : box17503_14_gram1768_left.bind (run row17503Orientation.signs 21 0xa285a25121a093a88295a94392a1a25121a095a893a8a9434381a25193a851a850a8a94384a1a381a081) = box17503_14_gram1769_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa285a25121a093a88295a94392a1a25121a095a893a8a9434381a25193a851a850a8a94384a1a381a081 box17503_14_gram1769_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa285a25121a093a88295a94392a1a25121a095a893a8a9434381 box17503_14_gram1769_run8_eq (box17503_14_gram1769_run16_eq))

private def box17503_14_gram1769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1769_run16 0 0 1 8 (182698065279661) false).map Grid.toRows)
private def box17503_14_gram1769_left : Option (Grid 11) := box17503_14_gram1769_leftRows.map Grid.ofRows
private theorem box17503_14_gram1769_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1769_run16 0 0 1 8 (182698065279661) false = box17503_14_gram1769_left := by decide +kernel

private def box17503_14_gram1769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1769_run16 0 0 1 8 (182698065279661) true).map Grid.toRows)
private def box17503_14_gram1769_right : Option (Grid 11) := box17503_14_gram1769_rightRows.map Grid.ofRows
private theorem box17503_14_gram1769_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1769_run16 0 0 1 8 (182698065279661) true = box17503_14_gram1769_right := by decide +kernel

private def box17503_14_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1769_left.bind (run row17503Orientation.signs 8 0x905292a1a251502191802130321032a993a851a890a89184a943905284a192a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_14_gram1770_run0 : Option (Grid 11) := box17503_14_gram1770_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1770_run0_eq : (box17503_14_gram1769_left.bind (run row17503Orientation.signs 8 0x905292a1a251502191802130321032a993a851a890a89184a943905284a192a1a3814381a081a251803121a0)) = box17503_14_gram1770_run0 := by decide +kernel

private def box17503_14_gram1770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1770_run0.bind (run row17503Orientation.signs 8 0x905292a1a251502191802130321032a993a851a890a89184a9439052))).map Grid.toRows)
private def box17503_14_gram1770_run8 : Option (Grid 11) := box17503_14_gram1770_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1770_run8_eq : (box17503_14_gram1770_run0.bind (run row17503Orientation.signs 8 0x905292a1a251502191802130321032a993a851a890a89184a9439052)) = box17503_14_gram1770_run8 := by decide +kernel

private def box17503_14_gram1770_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1770_run8.bind (run row17503Orientation.signs 6 0x905292a1a251502191802130))).map Grid.toRows)
private def box17503_14_gram1770_run16 : Option (Grid 11) := box17503_14_gram1770_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1770_run16_eq : (box17503_14_gram1770_run8.bind (run row17503Orientation.signs 6 0x905292a1a251502191802130)) = box17503_14_gram1770_run16 := by decide +kernel

private theorem box17503_14_gram1770_run : box17503_14_gram1769_left.bind (run row17503Orientation.signs 22 0x905292a1a251502191802130321032a993a851a890a89184a943905284a192a1a3814381a081a251803121a0) = box17503_14_gram1770_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a1a251502191802130321032a993a851a890a89184a943905284a192a1a3814381a081a251803121a0 box17503_14_gram1770_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a1a251502191802130321032a993a851a890a89184a9439052 box17503_14_gram1770_run8_eq (box17503_14_gram1770_run16_eq))

def box17503_14_gram1770 : Tree 11 := .close 22 0x905292a1a251502191802130321032a993a851a890a89184a943905284a192a1a3814381a081a251803121a0
private theorem box17503_14_gram1770_checked : box17503_14_gram1770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1769_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1770_run (by decide +kernel)

private def box17503_14_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1769_right.bind (run row17503Orientation.signs 8 0x9043905292a14381a251502191802130321032a993a851a890a850a89184a943905284a192a140a1a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_14_gram1771_run0 : Option (Grid 11) := box17503_14_gram1771_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1771_run0_eq : (box17503_14_gram1769_right.bind (run row17503Orientation.signs 8 0x9043905292a14381a251502191802130321032a993a851a890a850a89184a943905284a192a140a1a3814381a081a251803121a0)) = box17503_14_gram1771_run0 := by decide +kernel

private def box17503_14_gram1771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1771_run0.bind (run row17503Orientation.signs 8 0x9043905292a14381a251502191802130321032a993a851a890a850a89184a943905284a1))).map Grid.toRows)
private def box17503_14_gram1771_run8 : Option (Grid 11) := box17503_14_gram1771_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1771_run8_eq : (box17503_14_gram1771_run0.bind (run row17503Orientation.signs 8 0x9043905292a14381a251502191802130321032a993a851a890a850a89184a943905284a1)) = box17503_14_gram1771_run8 := by decide +kernel

private def box17503_14_gram1771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1771_run8.bind (run row17503Orientation.signs 8 0x9043905292a14381a251502191802130321032a9))).map Grid.toRows)
private def box17503_14_gram1771_run16 : Option (Grid 11) := box17503_14_gram1771_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1771_run16_eq : (box17503_14_gram1771_run8.bind (run row17503Orientation.signs 8 0x9043905292a14381a251502191802130321032a9)) = box17503_14_gram1771_run16 := by decide +kernel

private def box17503_14_gram1771_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1771_run16.bind (run row17503Orientation.signs 2 0x90439052))).map Grid.toRows)
private def box17503_14_gram1771_run24 : Option (Grid 11) := box17503_14_gram1771_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1771_run24_eq : (box17503_14_gram1771_run16.bind (run row17503Orientation.signs 2 0x90439052)) = box17503_14_gram1771_run24 := by decide +kernel

private theorem box17503_14_gram1771_run : box17503_14_gram1769_right.bind (run row17503Orientation.signs 26 0x9043905292a14381a251502191802130321032a993a851a890a850a89184a943905284a192a140a1a3814381a081a251803121a0) = box17503_14_gram1771_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9043905292a14381a251502191802130321032a993a851a890a850a89184a943905284a192a140a1a3814381a081a251803121a0 box17503_14_gram1771_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9043905292a14381a251502191802130321032a993a851a890a850a89184a943905284a1 box17503_14_gram1771_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9043905292a14381a251502191802130321032a9 box17503_14_gram1771_run16_eq (box17503_14_gram1771_run24_eq)))

def box17503_14_gram1771 : Tree 11 := .close 26 0x9043905292a14381a251502191802130321032a993a851a890a850a89184a943905284a192a140a1a3814381a081a251803121a0
private theorem box17503_14_gram1771_checked : box17503_14_gram1771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1769_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1771_run (by decide +kernel)

def box17503_14_gram1769 : Tree 11 := .split 21 0xa285a25121a093a88295a94392a1a25121a095a893a8a9434381a25193a851a850a8a94384a1a381a081 1 8 (182698065279661) box17503_14_gram1770 box17503_14_gram1771
private theorem box17503_14_gram1769_checked : box17503_14_gram1769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1768_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1769_run box17503_14_gram1769_left_eq box17503_14_gram1769_right_eq box17503_14_gram1770_checked box17503_14_gram1771_checked

private def box17503_14_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1768_right.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a850a89184a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1772_run0 : Option (Grid 11) := box17503_14_gram1772_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1772_run0_eq : (box17503_14_gram1768_right.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a850a89184a94384a140a1a381a081a25121a0)) = box17503_14_gram1772_run0 := by decide +kernel

private def box17503_14_gram1772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1772_run0.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram1772_run8 : Option (Grid 11) := box17503_14_gram1772_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1772_run8_eq : (box17503_14_gram1772_run0.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a850a8)) = box17503_14_gram1772_run8 := by decide +kernel

private def box17503_14_gram1772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1772_run8.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381))).map Grid.toRows)
private def box17503_14_gram1772_run16 : Option (Grid 11) := box17503_14_gram1772_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1772_run16_eq : (box17503_14_gram1772_run8.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381)) = box17503_14_gram1772_run16 := by decide +kernel

private def box17503_14_gram1772_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1772_run16.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a0))).map Grid.toRows)
private def box17503_14_gram1772_run24 : Option (Grid 11) := box17503_14_gram1772_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1772_run24_eq : (box17503_14_gram1772_run16.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a0)) = box17503_14_gram1772_run24 := by decide +kernel

private def box17503_14_gram1772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1772_run24.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a8))).map Grid.toRows)
private def box17503_14_gram1772_run32 : Option (Grid 11) := box17503_14_gram1772_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1772_run32_eq : (box17503_14_gram1772_run24.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a8)) = box17503_14_gram1772_run32 := by decide +kernel

private def box17503_14_gram1772_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1772_run32.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a285918450439052))).map Grid.toRows)
private def box17503_14_gram1772_run40 : Option (Grid 11) := box17503_14_gram1772_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1772_run40_eq : (box17503_14_gram1772_run32.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a285918450439052)) = box17503_14_gram1772_run40 := by decide +kernel

private def box17503_14_gram1772_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1772_run40.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a084909180))).map Grid.toRows)
private def box17503_14_gram1772_run48 : Option (Grid 11) := box17503_14_gram1772_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1772_run48_eq : (box17503_14_gram1772_run40.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a084909180)) = box17503_14_gram1772_run48 := by decide +kernel

private def box17503_14_gram1772_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1772_run48.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043))).map Grid.toRows)
private def box17503_14_gram1772_run56 : Option (Grid 11) := box17503_14_gram1772_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1772_run56_eq : (box17503_14_gram1772_run48.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043)) = box17503_14_gram1772_run56 := by decide +kernel

private def box17503_14_gram1772_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1772_run56.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490))).map Grid.toRows)
private def box17503_14_gram1772_run64 : Option (Grid 11) := box17503_14_gram1772_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1772_run64_eq : (box17503_14_gram1772_run56.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941a04121a08490)) = box17503_14_gram1772_run64 := by decide +kernel

private def box17503_14_gram1772_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1772_run64.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_14_gram1772_run72 : Option (Grid 11) := box17503_14_gram1772_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1772_run72_eq : (box17503_14_gram1772_run64.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_14_gram1772_run72 := by decide +kernel

private theorem box17503_14_gram1772_run : box17503_14_gram1768_right.bind (run row17503Orientation.signs 74 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a850a89184a94384a140a1a381a081a25121a0) = box17503_14_gram1772_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a850a89184a94384a140a1a381a081a25121a0 box17503_14_gram1772_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a850a8 box17503_14_gram1772_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381 box17503_14_gram1772_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a0 box17503_14_gram1772_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a8 box17503_14_gram1772_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a285918450439052 box17503_14_gram1772_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a084909180 box17503_14_gram1772_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043 box17503_14_gram1772_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x40988094409390a292a14381a941a04121a08490 box17503_14_gram1772_run64_eq (box17503_14_gram1772_run72_eq)))))))))

def box17503_14_gram1772 : Tree 11 := .close 74 0x40988094409390a292a14381a941a04121a08490a280918082a993a84098a28591849043905292a1a251a941a04121a08490918095a893a840988295a28591845043905292a14381a251a94121a08490918095a88295a285a9439043905292a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a850a89184a94384a140a1a381a081a25121a0
private theorem box17503_14_gram1772_checked : box17503_14_gram1772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1768_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1772_run (by decide +kernel)

def box17503_14_gram1768 : Tree 11 := .split 17 0xa25121a093a8a943a25121a093a8a943a25121a04381a25151a884a1a381a081a941 8 10 (-71218503672276) box17503_14_gram1769 box17503_14_gram1772
private theorem box17503_14_gram1768_checked : box17503_14_gram1768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1767_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1768_run box17503_14_gram1768_left_eq box17503_14_gram1768_right_eq box17503_14_gram1769_checked box17503_14_gram1772_checked

private def box17503_14_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1767_right.bind (run row17503Orientation.signs 8 0x93a84381a251a94191a851a891a451a484a1a381))).map Grid.toRows)
private def box17503_14_gram1773_run0 : Option (Grid 11) := box17503_14_gram1773_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1773_run0_eq : (box17503_14_gram1767_right.bind (run row17503Orientation.signs 8 0x93a84381a251a94191a851a891a451a484a1a381)) = box17503_14_gram1773_run0 := by decide +kernel

private def box17503_14_gram1773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1773_run0.bind (run row17503Orientation.signs 2 0x93a84381))).map Grid.toRows)
private def box17503_14_gram1773_run8 : Option (Grid 11) := box17503_14_gram1773_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1773_run8_eq : (box17503_14_gram1773_run0.bind (run row17503Orientation.signs 2 0x93a84381)) = box17503_14_gram1773_run8 := by decide +kernel

private theorem box17503_14_gram1773_run : box17503_14_gram1767_right.bind (run row17503Orientation.signs 10 0x93a84381a251a94191a851a891a451a484a1a381) = box17503_14_gram1773_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a84381a251a94191a851a891a451a484a1a381 box17503_14_gram1773_run0_eq (box17503_14_gram1773_run8_eq)

private def box17503_14_gram1773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1773_run8 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1773_left : Option (Grid 11) := box17503_14_gram1773_leftRows.map Grid.ofRows
private theorem box17503_14_gram1773_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1773_run8 0 0 8 10 (-71218503672276) false = box17503_14_gram1773_left := by decide +kernel

private def box17503_14_gram1773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1773_run8 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1773_right : Option (Grid 11) := box17503_14_gram1773_rightRows.map Grid.ofRows
private theorem box17503_14_gram1773_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1773_run8 0 0 8 10 (-71218503672276) true = box17503_14_gram1773_right := by decide +kernel

private def box17503_14_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1773_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a853a891a851a8a94384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1774_run0 : Option (Grid 11) := box17503_14_gram1774_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1774_run0_eq : (box17503_14_gram1773_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a853a891a851a8a94384a1a381a081)) = box17503_14_gram1774_run0 := by decide +kernel

private def box17503_14_gram1774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1774_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a88295a94354a192a14381a25121a095a8))).map Grid.toRows)
private def box17503_14_gram1774_run8 : Option (Grid 11) := box17503_14_gram1774_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1774_run8_eq : (box17503_14_gram1774_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a88295a94354a192a14381a25121a095a8)) = box17503_14_gram1774_run8 := by decide +kernel

private def box17503_14_gram1774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1774_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a8))).map Grid.toRows)
private def box17503_14_gram1774_run16 : Option (Grid 11) := box17503_14_gram1774_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1774_run16_eq : (box17503_14_gram1774_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a8)) = box17503_14_gram1774_run16 := by decide +kernel

private def box17503_14_gram1774_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1774_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a251))).map Grid.toRows)
private def box17503_14_gram1774_run24 : Option (Grid 11) := box17503_14_gram1774_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1774_run24_eq : (box17503_14_gram1774_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a251)) = box17503_14_gram1774_run24 := by decide +kernel

private def box17503_14_gram1774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1774_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a251))).map Grid.toRows)
private def box17503_14_gram1774_run32 : Option (Grid 11) := box17503_14_gram1774_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1774_run32_eq : (box17503_14_gram1774_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a251)) = box17503_14_gram1774_run32 := by decide +kernel

private def box17503_14_gram1774_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1774_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a84296))).map Grid.toRows)
private def box17503_14_gram1774_run40 : Option (Grid 11) := box17503_14_gram1774_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1774_run40_eq : (box17503_14_gram1774_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a84296)) = box17503_14_gram1774_run40 := by decide +kernel

private def box17503_14_gram1774_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1774_run40.bind (run row17503Orientation.signs 4 0x321021a432944293))).map Grid.toRows)
private def box17503_14_gram1774_run48 : Option (Grid 11) := box17503_14_gram1774_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1774_run48_eq : (box17503_14_gram1774_run40.bind (run row17503Orientation.signs 4 0x321021a432944293)) = box17503_14_gram1774_run48 := by decide +kernel

private theorem box17503_14_gram1774_run : box17503_14_gram1773_left.bind (run row17503Orientation.signs 52 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a853a891a851a8a94384a1a381a081) = box17503_14_gram1774_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a853a891a851a8a94384a1a381a081 box17503_14_gram1774_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a88295a94354a192a14381a25121a095a8 box17503_14_gram1774_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a8 box17503_14_gram1774_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a251 box17503_14_gram1774_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a251 box17503_14_gram1774_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a43294429392a142a1a2512130321093a832a84296 box17503_14_gram1774_run40_eq (box17503_14_gram1774_run48_eq))))))

def box17503_14_gram1774 : Tree 11 := .close 52 0x321021a43294429392a142a1a2512130321093a832a8429682a5a25142512130321032a882a5a2512130321064a932a882a5829592a1a25121a095a8a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a853a891a851a8a94384a1a381a081
private theorem box17503_14_gram1774_checked : box17503_14_gram1774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1773_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1774_run (by decide +kernel)

private def box17503_14_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1773_right.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1775_run0 : Option (Grid 11) := box17503_14_gram1775_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1775_run0_eq : (box17503_14_gram1773_right.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a8a94384a140a1a381a081)) = box17503_14_gram1775_run0 := by decide +kernel

private def box17503_14_gram1775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1775_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943504354a192a14381a25121a095a893a8))).map Grid.toRows)
private def box17503_14_gram1775_run8 : Option (Grid 11) := box17503_14_gram1775_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1775_run8_eq : (box17503_14_gram1775_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943504354a192a14381a25121a095a893a8)) = box17503_14_gram1775_run8 := by decide +kernel

private def box17503_14_gram1775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1775_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943))).map Grid.toRows)
private def box17503_14_gram1775_run16 : Option (Grid 11) := box17503_14_gram1775_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1775_run16_eq : (box17503_14_gram1775_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943)) = box17503_14_gram1775_run16 := by decide +kernel

private def box17503_14_gram1775_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1775_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285))).map Grid.toRows)
private def box17503_14_gram1775_run24 : Option (Grid 11) := box17503_14_gram1775_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1775_run24_eq : (box17503_14_gram1775_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285)) = box17503_14_gram1775_run24 := by decide +kernel

private def box17503_14_gram1775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1775_run24.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043))).map Grid.toRows)
private def box17503_14_gram1775_run32 : Option (Grid 11) := box17503_14_gram1775_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1775_run32_eq : (box17503_14_gram1775_run24.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043)) = box17503_14_gram1775_run32 := by decide +kernel

private def box17503_14_gram1775_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1775_run32.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a9))).map Grid.toRows)
private def box17503_14_gram1775_run40 : Option (Grid 11) := box17503_14_gram1775_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1775_run40_eq : (box17503_14_gram1775_run32.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a9)) = box17503_14_gram1775_run40 := by decide +kernel

private def box17503_14_gram1775_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1775_run40.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943))).map Grid.toRows)
private def box17503_14_gram1775_run48 : Option (Grid 11) := box17503_14_gram1775_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1775_run48_eq : (box17503_14_gram1775_run40.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943)) = box17503_14_gram1775_run48 := by decide +kernel

private def box17503_14_gram1775_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1775_run48.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184909180))).map Grid.toRows)
private def box17503_14_gram1775_run56 : Option (Grid 11) := box17503_14_gram1775_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1775_run56_eq : (box17503_14_gram1775_run48.bind (run row17503Orientation.signs 8 0x321021a43254429392a14381a25184909180)) = box17503_14_gram1775_run56 := by decide +kernel

private def box17503_14_gram1775_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1775_run56.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_14_gram1775_run64 : Option (Grid 11) := box17503_14_gram1775_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1775_run64_eq : (box17503_14_gram1775_run56.bind (run row17503Orientation.signs 1 0x3210)) = box17503_14_gram1775_run64 := by decide +kernel

private theorem box17503_14_gram1775_run : box17503_14_gram1773_right.bind (run row17503Orientation.signs 65 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a8a94384a140a1a381a081) = box17503_14_gram1775_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a8a94384a140a1a381a081 box17503_14_gram1775_run0_eq (run_from_eq row17503Orientation.signs 8 49 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943504354a192a14381a25121a095a893a8 box17503_14_gram1775_run8_eq (run_from_eq row17503Orientation.signs 8 41 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943 box17503_14_gram1775_run16_eq (run_from_eq row17503Orientation.signs 8 33 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285 box17503_14_gram1775_run24_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043 box17503_14_gram1775_run32_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a9 box17503_14_gram1775_run40_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943 box17503_14_gram1775_run48_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a43254429392a14381a25184909180 box17503_14_gram1775_run56_eq (box17503_14_gram1775_run64_eq))))))))

def box17503_14_gram1775 : Tree 11 := .close 65 0x321021a43254429392a14381a251849091802130321093a832a8429682a58295a943905292a1a251502191802130321064a995a893a832a882a58295a285a9439043905292a1a25121a095a893a88295a285a94392a1a25121a095a893a88295a943504354a192a14381a25121a095a893a853a891a851a8a94384a140a1a381a081
private theorem box17503_14_gram1775_checked : box17503_14_gram1775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1773_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1775_run (by decide +kernel)

def box17503_14_gram1773 : Tree 11 := .split 10 0x93a84381a251a94191a851a891a451a484a1a381 8 10 (-71218503672276) box17503_14_gram1774 box17503_14_gram1775
private theorem box17503_14_gram1773_checked : box17503_14_gram1773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1767_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1773_run box17503_14_gram1773_left_eq box17503_14_gram1773_right_eq box17503_14_gram1774_checked box17503_14_gram1775_checked

def box17503_14_gram1767 : Tree 11 := .split 9 0x9031954354a1438153a851a884a1a3818031 1 10 (132860030457040) box17503_14_gram1768 box17503_14_gram1773
private theorem box17503_14_gram1767_checked : box17503_14_gram1767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1766_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1767_run box17503_14_gram1767_left_eq box17503_14_gram1767_right_eq box17503_14_gram1768_checked box17503_14_gram1773_checked

private def box17503_14_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1766_right.bind (run row17503Orientation.signs 8 0x954354a1938153a891a851a850a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram1776_run0 : Option (Grid 11) := box17503_14_gram1776_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1776_run0_eq : (box17503_14_gram1766_right.bind (run row17503Orientation.signs 8 0x954354a1938153a891a851a850a1a3814381a0818031)) = box17503_14_gram1776_run0 := by decide +kernel

private def box17503_14_gram1776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1776_run0.bind (run row17503Orientation.signs 3 0x954354a19381))).map Grid.toRows)
private def box17503_14_gram1776_run8 : Option (Grid 11) := box17503_14_gram1776_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1776_run8_eq : (box17503_14_gram1776_run0.bind (run row17503Orientation.signs 3 0x954354a19381)) = box17503_14_gram1776_run8 := by decide +kernel

private theorem box17503_14_gram1776_run : box17503_14_gram1766_right.bind (run row17503Orientation.signs 11 0x954354a1938153a891a851a850a1a3814381a0818031) = box17503_14_gram1776_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a1938153a891a851a850a1a3814381a0818031 box17503_14_gram1776_run0_eq (box17503_14_gram1776_run8_eq)

private def box17503_14_gram1776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1776_run8 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram1776_left : Option (Grid 11) := box17503_14_gram1776_leftRows.map Grid.ofRows
private theorem box17503_14_gram1776_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1776_run8 0 0 1 10 (132860030457040) false = box17503_14_gram1776_left := by decide +kernel

private def box17503_14_gram1776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1776_run8 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram1776_right : Option (Grid 11) := box17503_14_gram1776_rightRows.map Grid.ofRows
private theorem box17503_14_gram1776_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1776_run8 0 0 1 10 (132860030457040) true = box17503_14_gram1776_right := by decide +kernel

private def box17503_14_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1776_left.bind (run row17503Orientation.signs 4 0x54a151a8a941a031))).map Grid.toRows)
private def box17503_14_gram1777_run0 : Option (Grid 11) := box17503_14_gram1777_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1777_run0_eq : (box17503_14_gram1776_left.bind (run row17503Orientation.signs 4 0x54a151a8a941a031)) = box17503_14_gram1777_run0 := by decide +kernel

private theorem box17503_14_gram1777_run : box17503_14_gram1776_left.bind (run row17503Orientation.signs 4 0x54a151a8a941a031) = box17503_14_gram1777_run0 :=
  box17503_14_gram1777_run0_eq

private def box17503_14_gram1777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1777_run0 0 0 8 10 (-71218503672276) false).map Grid.toRows)
private def box17503_14_gram1777_left : Option (Grid 11) := box17503_14_gram1777_leftRows.map Grid.ofRows
private theorem box17503_14_gram1777_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1777_run0 0 0 8 10 (-71218503672276) false = box17503_14_gram1777_left := by decide +kernel

private def box17503_14_gram1777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1777_run0 0 0 8 10 (-71218503672276) true).map Grid.toRows)
private def box17503_14_gram1777_right : Option (Grid 11) := box17503_14_gram1777_rightRows.map Grid.ofRows
private theorem box17503_14_gram1777_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1777_run0 0 0 8 10 (-71218503672276) true = box17503_14_gram1777_right := by decide +kernel

private def box17503_14_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1777_left.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a94354a192a14351a2515031215095a893a853a891a851a850a887a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1778_run0 : Option (Grid 11) := box17503_14_gram1778_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1778_run0_eq : (box17503_14_gram1777_left.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a94354a192a14351a2515031215095a893a853a891a851a850a887a140a1a381a081)) = box17503_14_gram1778_run0 := by decide +kernel

private def box17503_14_gram1778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1778_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a94354a192a14351a2515031215095a893a8))).map Grid.toRows)
private def box17503_14_gram1778_run8 : Option (Grid 11) := box17503_14_gram1778_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1778_run8_eq : (box17503_14_gram1778_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a94354a192a14351a2515031215095a893a8)) = box17503_14_gram1778_run8 := by decide +kernel

private def box17503_14_gram1778_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1778_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a943))).map Grid.toRows)
private def box17503_14_gram1778_run16 : Option (Grid 11) := box17503_14_gram1778_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1778_run16_eq : (box17503_14_gram1778_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a943)) = box17503_14_gram1778_run16 := by decide +kernel

private def box17503_14_gram1778_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1778_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351))).map Grid.toRows)
private def box17503_14_gram1778_run24 : Option (Grid 11) := box17503_14_gram1778_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1778_run24_eq : (box17503_14_gram1778_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351)) = box17503_14_gram1778_run24 := by decide +kernel

private def box17503_14_gram1778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1778_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a86598))).map Grid.toRows)
private def box17503_14_gram1778_run32 : Option (Grid 11) := box17503_14_gram1778_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1778_run32_eq : (box17503_14_gram1778_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a86598)) = box17503_14_gram1778_run32 := by decide +kernel

private def box17503_14_gram1778_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1778_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a28561946052))).map Grid.toRows)
private def box17503_14_gram1778_run40 : Option (Grid 11) := box17503_14_gram1778_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1778_run40_eq : (box17503_14_gram1778_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a28561946052)) = box17503_14_gram1778_run40 := by decide +kernel

private def box17503_14_gram1778_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1778_run40.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a8))).map Grid.toRows)
private def box17503_14_gram1778_run48 : Option (Grid 11) := box17503_14_gram1778_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1778_run48_eq : (box17503_14_gram1778_run40.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a8)) = box17503_14_gram1778_run48 := by decide +kernel

private def box17503_14_gram1778_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1778_run48.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a24165219180213061203210325461544293904390526052))).map Grid.toRows)
private def box17503_14_gram1778_run56 : Option (Grid 11) := box17503_14_gram1778_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1778_run56_eq : (box17503_14_gram1778_run48.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a24165219180213061203210325461544293904390526052)) = box17503_14_gram1778_run56 := by decide +kernel

private def box17503_14_gram1778_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1778_run56.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130))).map Grid.toRows)
private def box17503_14_gram1778_run64 : Option (Grid 11) := box17503_14_gram1778_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1778_run64_eq : (box17503_14_gram1778_run56.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130)) = box17503_14_gram1778_run64 := by decide +kernel

private def box17503_14_gram1778_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1778_run64.bind (run row17503Orientation.signs 3 0x964292a142a1))).map Grid.toRows)
private def box17503_14_gram1778_run72 : Option (Grid 11) := box17503_14_gram1778_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1778_run72_eq : (box17503_14_gram1778_run64.bind (run row17503Orientation.signs 3 0x964292a142a1)) = box17503_14_gram1778_run72 := by decide +kernel

private theorem box17503_14_gram1778_run : box17503_14_gram1777_left.bind (run row17503Orientation.signs 75 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a94354a192a14351a2515031215095a893a853a891a851a850a887a140a1a381a081) = box17503_14_gram1778_run72 :=
  run_from_eq row17503Orientation.signs 8 67 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a94354a192a14351a2515031215095a893a853a891a851a850a887a140a1a381a081 box17503_14_gram1778_run0_eq (run_from_eq row17503Orientation.signs 8 59 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a94354a192a14351a2515031215095a893a8 box17503_14_gram1778_run8_eq (run_from_eq row17503Orientation.signs 8 51 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a943 box17503_14_gram1778_run16_eq (run_from_eq row17503Orientation.signs 8 43 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351 box17503_14_gram1778_run24_eq (run_from_eq row17503Orientation.signs 8 35 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a86598 box17503_14_gram1778_run32_eq (run_from_eq row17503Orientation.signs 8 27 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a28561946052 box17503_14_gram1778_run40_eq (run_from_eq row17503Orientation.signs 8 19 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a8 box17503_14_gram1778_run48_eq (run_from_eq row17503Orientation.signs 8 11 0x964292a142a1a2916451a251a941a24165219180213061203210325461544293904390526052 box17503_14_gram1778_run56_eq (run_from_eq row17503Orientation.signs 8 3 0x964292a142a1a2916451a251a941a241652191802130 box17503_14_gram1778_run64_eq (box17503_14_gram1778_run72_eq)))))))))

def box17503_14_gram1778 : Tree 11 := .close 75 0x964292a142a1a2916451a251a941a2416521918021306120321032546154429390439052605292a132516521502121306120321093a832a86598429682a58295a2856194605292a1a2512130321064a995a832a8659886a782a58295a285a943924350434351a25142514031215095a893a88295a94354a192a14351a2515031215095a893a853a891a851a850a887a140a1a381a081
private theorem box17503_14_gram1778_checked : box17503_14_gram1778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1777_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1778_run (by decide +kernel)

private def box17503_14_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1777_right.bind (run row17503Orientation.signs 8 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251215095a893a853a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1779_run0 : Option (Grid 11) := box17503_14_gram1779_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1779_run0_eq : (box17503_14_gram1777_right.bind (run row17503Orientation.signs 8 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251215095a893a853a851a850a884a1a381a081)) = box17503_14_gram1779_run0 := by decide +kernel

private def box17503_14_gram1779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1779_run0.bind (run row17503Orientation.signs 8 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a25142512150))).map Grid.toRows)
private def box17503_14_gram1779_run8 : Option (Grid 11) := box17503_14_gram1779_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1779_run8_eq : (box17503_14_gram1779_run0.bind (run row17503Orientation.signs 8 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a25142512150)) = box17503_14_gram1779_run8 := by decide +kernel

private def box17503_14_gram1779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1779_run8.bind (run row17503Orientation.signs 8 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295))).map Grid.toRows)
private def box17503_14_gram1779_run16 : Option (Grid 11) := box17503_14_gram1779_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1779_run16_eq : (box17503_14_gram1779_run8.bind (run row17503Orientation.signs 8 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295)) = box17503_14_gram1779_run16 := by decide +kernel

private def box17503_14_gram1779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1779_run16.bind (run row17503Orientation.signs 8 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a943))).map Grid.toRows)
private def box17503_14_gram1779_run24 : Option (Grid 11) := box17503_14_gram1779_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1779_run24_eq : (box17503_14_gram1779_run16.bind (run row17503Orientation.signs 8 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a943)) = box17503_14_gram1779_run24 := by decide +kernel

private def box17503_14_gram1779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1779_run24.bind (run row17503Orientation.signs 7 0x8295a285a25121a095a88295a285))).map Grid.toRows)
private def box17503_14_gram1779_run32 : Option (Grid 11) := box17503_14_gram1779_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1779_run32_eq : (box17503_14_gram1779_run24.bind (run row17503Orientation.signs 7 0x8295a285a25121a095a88295a285)) = box17503_14_gram1779_run32 := by decide +kernel

private theorem box17503_14_gram1779_run : box17503_14_gram1777_right.bind (run row17503Orientation.signs 39 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251215095a893a853a851a850a884a1a381a081) = box17503_14_gram1779_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251215095a893a853a851a850a884a1a381a081 box17503_14_gram1779_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a25142512150 box17503_14_gram1779_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295 box17503_14_gram1779_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a943 box17503_14_gram1779_run24_eq (box17503_14_gram1779_run32_eq))))

private def box17503_14_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1779_run32 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1779_left : Option (Grid 11) := box17503_14_gram1779_leftRows.map Grid.ofRows
private theorem box17503_14_gram1779_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1779_run32 0 0 1 8 (194676495040075) false = box17503_14_gram1779_left := by decide +kernel

private def box17503_14_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1779_run32 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1779_right : Option (Grid 11) := box17503_14_gram1779_rightRows.map Grid.ofRows
private theorem box17503_14_gram1779_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1779_run32 0 0 1 8 (194676495040075) true = box17503_14_gram1779_right := by decide +kernel

private def box17503_14_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1779_left.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a25121a0321093a853a851a8a943a3814381a08142518031))).map Grid.toRows)
private def box17503_14_gram1780_run0 : Option (Grid 11) := box17503_14_gram1780_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1780_run0_eq : (box17503_14_gram1779_left.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a25121a0321093a853a851a8a943a3814381a08142518031)) = box17503_14_gram1780_run0 := by decide +kernel

private def box17503_14_gram1780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1780_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a25121a0321093a8))).map Grid.toRows)
private def box17503_14_gram1780_run8 : Option (Grid 11) := box17503_14_gram1780_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1780_run8_eq : (box17503_14_gram1780_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a25121a0321093a8)) = box17503_14_gram1780_run8 := by decide +kernel

private def box17503_14_gram1780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1780_run8.bind (run row17503Orientation.signs 2 0x32103254))).map Grid.toRows)
private def box17503_14_gram1780_run16 : Option (Grid 11) := box17503_14_gram1780_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1780_run16_eq : (box17503_14_gram1780_run8.bind (run row17503Orientation.signs 2 0x32103254)) = box17503_14_gram1780_run16 := by decide +kernel

private theorem box17503_14_gram1780_run : box17503_14_gram1779_left.bind (run row17503Orientation.signs 18 0x321032542154429392a14351a25121a0321093a853a851a8a943a3814381a08142518031) = box17503_14_gram1780_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321032542154429392a14351a25121a0321093a853a851a8a943a3814381a08142518031 box17503_14_gram1780_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321032542154429392a14351a25121a0321093a8 box17503_14_gram1780_run8_eq (box17503_14_gram1780_run16_eq))

def box17503_14_gram1780 : Tree 11 := .close 18 0x321032542154429392a14351a25121a0321093a853a851a8a943a3814381a08142518031
private theorem box17503_14_gram1780_checked : box17503_14_gram1780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1779_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1780_run (by decide +kernel)

private def box17503_14_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1779_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425132512130321093a853a832a851a882a5a943a3814381a25121a0))).map Grid.toRows)
private def box17503_14_gram1781_run0 : Option (Grid 11) := box17503_14_gram1781_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1781_run0_eq : (box17503_14_gram1779_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425132512130321093a853a832a851a882a5a943a3814381a25121a0)) = box17503_14_gram1781_run0 := by decide +kernel

private def box17503_14_gram1781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1781_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425132512130321093a853a8))).map Grid.toRows)
private def box17503_14_gram1781_run8 : Option (Grid 11) := box17503_14_gram1781_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1781_run8_eq : (box17503_14_gram1781_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425132512130321093a853a8)) = box17503_14_gram1781_run8 := by decide +kernel

private def box17503_14_gram1781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1781_run8.bind (run row17503Orientation.signs 6 0x321032542154429354a192a1))).map Grid.toRows)
private def box17503_14_gram1781_run16 : Option (Grid 11) := box17503_14_gram1781_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1781_run16_eq : (box17503_14_gram1781_run8.bind (run row17503Orientation.signs 6 0x321032542154429354a192a1)) = box17503_14_gram1781_run16 := by decide +kernel

private theorem box17503_14_gram1781_run : box17503_14_gram1779_right.bind (run row17503Orientation.signs 22 0x321032542154429354a192a14351a251425132512130321093a853a832a851a882a5a943a3814381a25121a0) = box17503_14_gram1781_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032542154429354a192a14351a251425132512130321093a853a832a851a882a5a943a3814381a25121a0 box17503_14_gram1781_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032542154429354a192a14351a251425132512130321093a853a8 box17503_14_gram1781_run8_eq (box17503_14_gram1781_run16_eq))

def box17503_14_gram1781 : Tree 11 := .close 22 0x321032542154429354a192a14351a251425132512130321093a853a832a851a882a5a943a3814381a25121a0
private theorem box17503_14_gram1781_checked : box17503_14_gram1781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1779_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1781_run (by decide +kernel)

def box17503_14_gram1779 : Tree 11 := .split 39 0x8295a285a25121a095a88295a285a943a25121a095a893a88295a285a94392434351a251425121a095a893a88295a943924354a192a14351a2514251215095a893a853a851a850a884a1a381a081 1 8 (194676495040075) box17503_14_gram1780 box17503_14_gram1781
private theorem box17503_14_gram1779_checked : box17503_14_gram1779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1777_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1779_run box17503_14_gram1779_left_eq box17503_14_gram1779_right_eq box17503_14_gram1780_checked box17503_14_gram1781_checked

def box17503_14_gram1777 : Tree 11 := .split 4 0x54a151a8a941a031 8 10 (-71218503672276) box17503_14_gram1778 box17503_14_gram1779
private theorem box17503_14_gram1777_checked : box17503_14_gram1777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1776_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1777_run box17503_14_gram1777_left_eq box17503_14_gram1777_right_eq box17503_14_gram1778_checked box17503_14_gram1779_checked

private def box17503_14_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1776_right.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a9419031215095a893a853a891a861a851a850a891a451a487a1a381a081a941a031))).map Grid.toRows)
private def box17503_14_gram1782_run0 : Option (Grid 11) := box17503_14_gram1782_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1782_run0_eq : (box17503_14_gram1776_right.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a9419031215095a893a853a891a861a851a850a891a451a487a1a381a081a941a031)) = box17503_14_gram1782_run0 := by decide +kernel

private def box17503_14_gram1782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1782_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a9419031215095a893a853a891a861a851a8))).map Grid.toRows)
private def box17503_14_gram1782_run8 : Option (Grid 11) := box17503_14_gram1782_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1782_run8_eq : (box17503_14_gram1782_run0.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a9419031215095a893a853a891a861a851a8)) = box17503_14_gram1782_run8 := by decide +kernel

private def box17503_14_gram1782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1782_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a941))).map Grid.toRows)
private def box17503_14_gram1782_run16 : Option (Grid 11) := box17503_14_gram1782_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1782_run16_eq : (box17503_14_gram1782_run8.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a941)) = box17503_14_gram1782_run16 := by decide +kernel

private def box17503_14_gram1782_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1782_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a9))).map Grid.toRows)
private def box17503_14_gram1782_run24 : Option (Grid 11) := box17503_14_gram1782_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1782_run24_eq : (box17503_14_gram1782_run16.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a9)) = box17503_14_gram1782_run24 := by decide +kernel

private def box17503_14_gram1782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1782_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295))).map Grid.toRows)
private def box17503_14_gram1782_run32 : Option (Grid 11) := box17503_14_gram1782_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1782_run32_eq : (box17503_14_gram1782_run24.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295)) = box17503_14_gram1782_run32 := by decide +kernel

private def box17503_14_gram1782_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1782_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a251))).map Grid.toRows)
private def box17503_14_gram1782_run40 : Option (Grid 11) := box17503_14_gram1782_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1782_run40_eq : (box17503_14_gram1782_run32.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a251)) = box17503_14_gram1782_run40 := by decide +kernel

private def box17503_14_gram1782_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1782_run40.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a59052))).map Grid.toRows)
private def box17503_14_gram1782_run48 : Option (Grid 11) := box17503_14_gram1782_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1782_run48_eq : (box17503_14_gram1782_run40.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a59052)) = box17503_14_gram1782_run48 := by decide +kernel

private def box17503_14_gram1782_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1782_run48.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a164516521))).map Grid.toRows)
private def box17503_14_gram1782_run56 : Option (Grid 11) := box17503_14_gram1782_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1782_run56_eq : (box17503_14_gram1782_run48.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a164516521)) = box17503_14_gram1782_run56 := by decide +kernel

private def box17503_14_gram1782_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1782_run56.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a24165219180213061203210))).map Grid.toRows)
private def box17503_14_gram1782_run64 : Option (Grid 11) := box17503_14_gram1782_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1782_run64_eq : (box17503_14_gram1782_run56.bind (run row17503Orientation.signs 8 0x964292a142a1a2916451a251a941a24165219180213061203210)) = box17503_14_gram1782_run64 := by decide +kernel

private def box17503_14_gram1782_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1782_run64.bind (run row17503Orientation.signs 5 0x964292a142a1a2916451))).map Grid.toRows)
private def box17503_14_gram1782_run72 : Option (Grid 11) := box17503_14_gram1782_run72Rows.map Grid.ofRows
private theorem box17503_14_gram1782_run72_eq : (box17503_14_gram1782_run64.bind (run row17503Orientation.signs 5 0x964292a142a1a2916451)) = box17503_14_gram1782_run72 := by decide +kernel

private theorem box17503_14_gram1782_run : box17503_14_gram1776_right.bind (run row17503Orientation.signs 77 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a9419031215095a893a853a891a861a851a850a891a451a487a1a381a081a941a031) = box17503_14_gram1782_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a9419031215095a893a853a891a861a851a850a891a451a487a1a381a081a941a031 box17503_14_gram1782_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a9419031215095a893a853a891a861a851a8 box17503_14_gram1782_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a941 box17503_14_gram1782_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a9 box17503_14_gram1782_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295 box17503_14_gram1782_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a251 box17503_14_gram1782_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a59052 box17503_14_gram1782_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a164516521 box17503_14_gram1782_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x964292a142a1a2916451a251a941a24165219180213061203210 box17503_14_gram1782_run64_eq (box17503_14_gram1782_run72_eq)))))))))

def box17503_14_gram1782 : Tree 11 := .close 77 0x964292a142a1a2916451a251a941a241652191802130612032106194325442939052605292a16451652150212130321032a85098429682a5905292a1a25150212130321032a882a5a25121a0a285a25121a0659886a7a6978295a285619492434351a251425121a064a997a895a893a8829554a192a1a251a9419031215095a893a853a891a861a851a850a891a451a487a1a381a081a941a031
private theorem box17503_14_gram1782_checked : box17503_14_gram1782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1776_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1782_run (by decide +kernel)

def box17503_14_gram1776 : Tree 11 := .split 11 0x954354a1938153a891a851a850a1a3814381a0818031 1 10 (132860030457040) box17503_14_gram1777 box17503_14_gram1782
private theorem box17503_14_gram1776_checked : box17503_14_gram1776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1766_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1776_run box17503_14_gram1776_left_eq box17503_14_gram1776_right_eq box17503_14_gram1777_checked box17503_14_gram1782_checked

def box17503_14_gram1766 : Tree 11 := .split 0 0x0 1 8 (188687280159868) box17503_14_gram1767 box17503_14_gram1776
theorem box17503_14_gram1766_checked : box17503_14_gram1766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1765_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1766_run box17503_14_gram1766_left_eq box17503_14_gram1766_right_eq box17503_14_gram1767_checked box17503_14_gram1776_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
