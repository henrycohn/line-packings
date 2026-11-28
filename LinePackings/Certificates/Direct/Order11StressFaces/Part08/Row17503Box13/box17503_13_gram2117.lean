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
private def box17503_13_gram2117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2103_right.bind (run row17503Orientation.signs 8 0x51a454a1a37151a4718387a184a1a031))).map Grid.toRows)
private def box17503_13_gram2117_run0 : Option (Grid 11) := box17503_13_gram2117_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2117_run0_eq : (box17503_13_gram2103_right.bind (run row17503Orientation.signs 8 0x51a454a1a37151a4718387a184a1a031)) = box17503_13_gram2117_run0 := by decide +kernel

private theorem box17503_13_gram2117_run : box17503_13_gram2103_right.bind (run row17503Orientation.signs 8 0x51a454a1a37151a4718387a184a1a031) = box17503_13_gram2117_run0 :=
  box17503_13_gram2117_run0_eq

private def box17503_13_gram2117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2117_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram2117_left : Option (Grid 11) := box17503_13_gram2117_leftRows.map Grid.ofRows
private theorem box17503_13_gram2117_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2117_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram2117_left := by decide +kernel

private def box17503_13_gram2117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2117_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram2117_right : Option (Grid 11) := box17503_13_gram2117_rightRows.map Grid.ofRows
private theorem box17503_13_gram2117_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2117_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram2117_right := by decide +kernel

private def box17503_13_gram2118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2117_left.bind (run row17503Orientation.signs 8 0x53a893a851a454a1a371a94151a4954354a19381438153a891a851a891a4718387a184a150a140a1a981a081))).map Grid.toRows)
private def box17503_13_gram2118_run0 : Option (Grid 11) := box17503_13_gram2118_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2118_run0_eq : (box17503_13_gram2117_left.bind (run row17503Orientation.signs 8 0x53a893a851a454a1a371a94151a4954354a19381438153a891a851a891a4718387a184a150a140a1a981a081)) = box17503_13_gram2118_run0 := by decide +kernel

private def box17503_13_gram2118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2118_run0.bind (run row17503Orientation.signs 8 0x53a893a851a454a1a371a94151a4954354a19381438153a891a851a8))).map Grid.toRows)
private def box17503_13_gram2118_run8 : Option (Grid 11) := box17503_13_gram2118_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2118_run8_eq : (box17503_13_gram2118_run0.bind (run row17503Orientation.signs 8 0x53a893a851a454a1a371a94151a4954354a19381438153a891a851a8)) = box17503_13_gram2118_run8 := by decide +kernel

private def box17503_13_gram2118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2118_run8.bind (run row17503Orientation.signs 6 0x53a893a851a454a1a371a941))).map Grid.toRows)
private def box17503_13_gram2118_run16 : Option (Grid 11) := box17503_13_gram2118_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2118_run16_eq : (box17503_13_gram2118_run8.bind (run row17503Orientation.signs 6 0x53a893a851a454a1a371a941)) = box17503_13_gram2118_run16 := by decide +kernel

private theorem box17503_13_gram2118_run : box17503_13_gram2117_left.bind (run row17503Orientation.signs 22 0x53a893a851a454a1a371a94151a4954354a19381438153a891a851a891a4718387a184a150a140a1a981a081) = box17503_13_gram2118_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x53a893a851a454a1a371a94151a4954354a19381438153a891a851a891a4718387a184a150a140a1a981a081 box17503_13_gram2118_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x53a893a851a454a1a371a94151a4954354a19381438153a891a851a8 box17503_13_gram2118_run8_eq (box17503_13_gram2118_run16_eq))

private def box17503_13_gram2118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2118_run16 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2118_left : Option (Grid 11) := box17503_13_gram2118_leftRows.map Grid.ofRows
private theorem box17503_13_gram2118_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2118_run16 0 0 1 8 (164169362333132) false = box17503_13_gram2118_left := by decide +kernel

private def box17503_13_gram2118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2118_run16 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2118_right : Option (Grid 11) := box17503_13_gram2118_rightRows.map Grid.ofRows
private theorem box17503_13_gram2118_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2118_run16 0 0 1 8 (164169362333132) true = box17503_13_gram2118_right := by decide +kernel

private def box17503_13_gram2119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2118_left.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a197814381215053a851a850a886a791a487a384a3718384a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram2119_run0 : Option (Grid 11) := box17503_13_gram2119_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2119_run0_eq : (box17503_13_gram2118_left.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a197814381215053a851a850a886a791a487a384a3718384a1a3814381a0818031)) = box17503_13_gram2119_run0 := by decide +kernel

private def box17503_13_gram2119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2119_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a197814381215053a851a850a886a791a4))).map Grid.toRows)
private def box17503_13_gram2119_run8 : Option (Grid 11) := box17503_13_gram2119_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2119_run8_eq : (box17503_13_gram2119_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a197814381215053a851a850a886a791a4)) = box17503_13_gram2119_run8 := by decide +kernel

private def box17503_13_gram2119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2119_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a1))).map Grid.toRows)
private def box17503_13_gram2119_run16 : Option (Grid 11) := box17503_13_gram2119_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2119_run16_eq : (box17503_13_gram2119_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a1)) = box17503_13_gram2119_run16 := by decide +kernel

private def box17503_13_gram2119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2119_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a25142516480))).map Grid.toRows)
private def box17503_13_gram2119_run24 : Option (Grid 11) := box17503_13_gram2119_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2119_run24_eq : (box17503_13_gram2119_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a25142516480)) = box17503_13_gram2119_run24 := by decide +kernel

private def box17503_13_gram2119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2119_run24.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a46084))).map Grid.toRows)
private def box17503_13_gram2119_run32 : Option (Grid 11) := box17503_13_gram2119_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2119_run32_eq : (box17503_13_gram2119_run24.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a46084)) = box17503_13_gram2119_run32 := by decide +kernel

private def box17503_13_gram2119_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2119_run32.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a9439243438142516480))).map Grid.toRows)
private def box17503_13_gram2119_run40 : Option (Grid 11) := box17503_13_gram2119_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2119_run40_eq : (box17503_13_gram2119_run32.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a9439243438142516480)) = box17503_13_gram2119_run40 := by decide +kernel

private def box17503_13_gram2119_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2119_run40.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a943924343813240))).map Grid.toRows)
private def box17503_13_gram2119_run48 : Option (Grid 11) := box17503_13_gram2119_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2119_run48_eq : (box17503_13_gram2119_run40.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a943924343813240)) = box17503_13_gram2119_run48 := by decide +kernel

private def box17503_13_gram2119_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2119_run48.bind (run row17503Orientation.signs 6 0x321032a882a5a28521a482a3))).map Grid.toRows)
private def box17503_13_gram2119_run56 : Option (Grid 11) := box17503_13_gram2119_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2119_run56_eq : (box17503_13_gram2119_run48.bind (run row17503Orientation.signs 6 0x321032a882a5a28521a482a3)) = box17503_13_gram2119_run56 := by decide +kernel

private theorem box17503_13_gram2119_run : box17503_13_gram2118_left.bind (run row17503Orientation.signs 62 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a197814381215053a851a850a886a791a487a384a3718384a1a3814381a0818031) = box17503_13_gram2119_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a197814381215053a851a850a886a791a487a384a3718384a1a3814381a0818031 box17503_13_gram2119_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a197814381215053a851a850a886a791a4 box17503_13_gram2119_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a1 box17503_13_gram2119_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a25142516480 box17503_13_gram2119_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a46084 box17503_13_gram2119_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a9439243438142516480 box17503_13_gram2119_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a882a5a28521a482a3a2934293a2534253a943924343813240 box17503_13_gram2119_run48_eq (box17503_13_gram2119_run56_eq)))))))

def box17503_13_gram2119 : Tree 11 := .close 62 0x321032a882a5a28521a482a3a2934293a2534253a94392434381324093a8429684a3a94392434381425164802150324093a886a7a697429651a4608484a392a3a94354a14381a251425164802150321093a851a484a3a943605254a197814381215053a851a850a886a791a487a384a3718384a1a3814381a0818031
private theorem box17503_13_gram2119_checked : box17503_13_gram2119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2118_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2119_run (by decide +kernel)

private def box17503_13_gram2120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2118_right.bind (run row17503Orientation.signs 8 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a886a791a451a487a384a354a3a943605287a184a150a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram2120_run0 : Option (Grid 11) := box17503_13_gram2120_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2120_run0_eq : (box17503_13_gram2118_right.bind (run row17503Orientation.signs 8 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a886a791a451a487a384a354a3a943605287a184a150a1a3814381a08184318031)) = box17503_13_gram2120_run0 := by decide +kernel

private def box17503_13_gram2120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2120_run0.bind (run row17503Orientation.signs 8 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a886a791a451a487a384a354a3a9436052))).map Grid.toRows)
private def box17503_13_gram2120_run8 : Option (Grid 11) := box17503_13_gram2120_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2120_run8_eq : (box17503_13_gram2120_run0.bind (run row17503Orientation.signs 8 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a886a791a451a487a384a354a3a9436052)) = box17503_13_gram2120_run8 := by decide +kernel

private def box17503_13_gram2120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2120_run8.bind (run row17503Orientation.signs 8 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a8))).map Grid.toRows)
private def box17503_13_gram2120_run16 : Option (Grid 11) := box17503_13_gram2120_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2120_run16_eq : (box17503_13_gram2120_run8.bind (run row17503Orientation.signs 8 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a8)) = box17503_13_gram2120_run16 := by decide +kernel

private def box17503_13_gram2120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2120_run16.bind (run row17503Orientation.signs 8 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a2514251))).map Grid.toRows)
private def box17503_13_gram2120_run24 : Option (Grid 11) := box17503_13_gram2120_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2120_run24_eq : (box17503_13_gram2120_run16.bind (run row17503Orientation.signs 8 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a2514251)) = box17503_13_gram2120_run24 := by decide +kernel

private def box17503_13_gram2120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2120_run24.bind (run row17503Orientation.signs 8 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a46194))).map Grid.toRows)
private def box17503_13_gram2120_run32 : Option (Grid 11) := box17503_13_gram2120_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2120_run32_eq : (box17503_13_gram2120_run24.bind (run row17503Orientation.signs 8 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a46194)) = box17503_13_gram2120_run32 := by decide +kernel

private def box17503_13_gram2120_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2120_run32.bind (run row17503Orientation.signs 8 0x205454a34293509250429271726143519031324021303210))).map Grid.toRows)
private def box17503_13_gram2120_run40 : Option (Grid 11) := box17503_13_gram2120_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2120_run40_eq : (box17503_13_gram2120_run32.bind (run row17503Orientation.signs 8 0x205454a34293509250429271726143519031324021303210)) = box17503_13_gram2120_run40 := by decide +kernel

private def box17503_13_gram2120_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2120_run40.bind (run row17503Orientation.signs 4 0x205454a342935092))).map Grid.toRows)
private def box17503_13_gram2120_run48 : Option (Grid 11) := box17503_13_gram2120_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2120_run48_eq : (box17503_13_gram2120_run40.bind (run row17503Orientation.signs 4 0x205454a342935092)) = box17503_13_gram2120_run48 := by decide +kernel

private theorem box17503_13_gram2120_run : box17503_13_gram2118_right.bind (run row17503Orientation.signs 52 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a886a791a451a487a384a354a3a943605287a184a150a1a3814381a08184318031) = box17503_13_gram2120_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a886a791a451a487a384a354a3a943605287a184a150a1a3814381a08184318031 box17503_13_gram2120_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a886a791a451a487a384a354a3a9436052 box17503_13_gram2120_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a8 box17503_13_gram2120_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a2514251 box17503_13_gram2120_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a46194 box17503_13_gram2120_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x205454a34293509250429271726143519031324021303210 box17503_13_gram2120_run40_eq (box17503_13_gram2120_run48_eq))))))

def box17503_13_gram2120 : Tree 11 := .close 52 0x205454a3429350925042927172614351903132402130321032a997a895a893a85198429691a4619454a392a37183a94393814351a251425164802150a31053a891a861a851a850a886a791a451a487a384a354a3a943605287a184a150a1a3814381a08184318031
private theorem box17503_13_gram2120_checked : box17503_13_gram2120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2118_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2120_run (by decide +kernel)

def box17503_13_gram2118 : Tree 11 := .split 22 0x53a893a851a454a1a371a94151a4954354a19381438153a891a851a891a4718387a184a150a140a1a981a081 1 8 (164169362333132) box17503_13_gram2119 box17503_13_gram2120
private theorem box17503_13_gram2118_checked : box17503_13_gram2118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2117_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2118_run box17503_13_gram2118_left_eq box17503_13_gram2118_right_eq box17503_13_gram2119_checked box17503_13_gram2120_checked

private def box17503_13_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2117_right.bind (run row17503Orientation.signs 8 0x903193a884a554a1a94191a451a454a1a941503153a891a851a8))).map Grid.toRows)
private def box17503_13_gram2121_run0 : Option (Grid 11) := box17503_13_gram2121_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2121_run0_eq : (box17503_13_gram2117_right.bind (run row17503Orientation.signs 8 0x903193a884a554a1a94191a451a454a1a941503153a891a851a8)) = box17503_13_gram2121_run0 := by decide +kernel

private def box17503_13_gram2121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2121_run0.bind (run row17503Orientation.signs 5 0x903193a884a554a1a941))).map Grid.toRows)
private def box17503_13_gram2121_run8 : Option (Grid 11) := box17503_13_gram2121_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2121_run8_eq : (box17503_13_gram2121_run0.bind (run row17503Orientation.signs 5 0x903193a884a554a1a941)) = box17503_13_gram2121_run8 := by decide +kernel

private theorem box17503_13_gram2121_run : box17503_13_gram2117_right.bind (run row17503Orientation.signs 13 0x903193a884a554a1a94191a451a454a1a941503153a891a851a8) = box17503_13_gram2121_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x903193a884a554a1a94191a451a454a1a941503153a891a851a8 box17503_13_gram2121_run0_eq (box17503_13_gram2121_run8_eq)

private def box17503_13_gram2121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2121_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2121_left : Option (Grid 11) := box17503_13_gram2121_leftRows.map Grid.ofRows
private theorem box17503_13_gram2121_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2121_run8 0 0 1 8 (164169362333132) false = box17503_13_gram2121_left := by decide +kernel

private def box17503_13_gram2121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2121_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2121_right : Option (Grid 11) := box17503_13_gram2121_rightRows.map Grid.ofRows
private theorem box17503_13_gram2121_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2121_run8 0 0 1 8 (164169362333132) true = box17503_13_gram2121_right := by decide +kernel

private def box17503_13_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2121_left.bind (run row17503Orientation.signs 8 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183a94360524381a251215093a851a850a887a3a943954384a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram2122_run0 : Option (Grid 11) := box17503_13_gram2122_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2122_run0_eq : (box17503_13_gram2121_left.bind (run row17503Orientation.signs 8 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183a94360524381a251215093a851a850a887a3a943954384a1a3814381a0818031)) = box17503_13_gram2122_run0 := by decide +kernel

private def box17503_13_gram2122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2122_run0.bind (run row17503Orientation.signs 8 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183a94360524381a251215093a851a850a8))).map Grid.toRows)
private def box17503_13_gram2122_run8 : Option (Grid 11) := box17503_13_gram2122_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2122_run8_eq : (box17503_13_gram2122_run0.bind (run row17503Orientation.signs 8 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183a94360524381a251215093a851a850a8)) = box17503_13_gram2122_run8 := by decide +kernel

private def box17503_13_gram2122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2122_run8.bind (run row17503Orientation.signs 8 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183))).map Grid.toRows)
private def box17503_13_gram2122_run16 : Option (Grid 11) := box17503_13_gram2122_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2122_run16_eq : (box17503_13_gram2122_run8.bind (run row17503Orientation.signs 8 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183)) = box17503_13_gram2122_run16 := by decide +kernel

private def box17503_13_gram2122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2122_run16.bind (run row17503Orientation.signs 8 0x918090529081a285928582a08295a28595a88295928591a451a4))).map Grid.toRows)
private def box17503_13_gram2122_run24 : Option (Grid 11) := box17503_13_gram2122_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2122_run24_eq : (box17503_13_gram2122_run16.bind (run row17503Orientation.signs 8 0x918090529081a285928582a08295a28595a88295928591a451a4)) = box17503_13_gram2122_run24 := by decide +kernel

private def box17503_13_gram2122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2122_run24.bind (run row17503Orientation.signs 5 0x918090529081a2859285))).map Grid.toRows)
private def box17503_13_gram2122_run32 : Option (Grid 11) := box17503_13_gram2122_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2122_run32_eq : (box17503_13_gram2122_run24.bind (run row17503Orientation.signs 5 0x918090529081a2859285)) = box17503_13_gram2122_run32 := by decide +kernel

private theorem box17503_13_gram2122_run : box17503_13_gram2121_left.bind (run row17503Orientation.signs 37 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183a94360524381a251215093a851a850a887a3a943954384a1a3814381a0818031) = box17503_13_gram2122_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183a94360524381a251215093a851a850a887a3a943954384a1a3814381a0818031 box17503_13_gram2122_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183a94360524381a251215093a851a850a8 box17503_13_gram2122_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183 box17503_13_gram2122_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x918090529081a285928582a08295a28595a88295928591a451a4 box17503_13_gram2122_run24_eq (box17503_13_gram2122_run32_eq))))

private def box17503_13_gram2122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2122_run32 0 0 1 10 (169291329480318) false).map Grid.toRows)
private def box17503_13_gram2122_left : Option (Grid 11) := box17503_13_gram2122_leftRows.map Grid.ofRows
private theorem box17503_13_gram2122_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2122_run32 0 0 1 10 (169291329480318) false = box17503_13_gram2122_left := by decide +kernel

private def box17503_13_gram2122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2122_run32 0 0 1 10 (169291329480318) true).map Grid.toRows)
private def box17503_13_gram2122_right : Option (Grid 11) := box17503_13_gram2122_rightRows.map Grid.ofRows
private theorem box17503_13_gram2122_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2122_run32 0 0 1 10 (169291329480318) true = box17503_13_gram2122_right := by decide +kernel

private def box17503_13_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2122_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a2802130321095a832a88295a28591a4a943438182a08490215095a893a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram2123_run0 : Option (Grid 11) := box17503_13_gram2123_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2123_run0_eq : (box17503_13_gram2122_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a2802130321095a832a88295a28591a4a943438182a08490215095a893a851a850a8a94384a140a1a381a081a251)) = box17503_13_gram2123_run0 := by decide +kernel

private def box17503_13_gram2123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2123_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a2802130321095a832a88295a28591a4a943438182a08490215095a893a8))).map Grid.toRows)
private def box17503_13_gram2123_run8 : Option (Grid 11) := box17503_13_gram2123_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2123_run8_eq : (box17503_13_gram2123_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a2802130321095a832a88295a28591a4a943438182a08490215095a893a8)) = box17503_13_gram2123_run8 := by decide +kernel

private def box17503_13_gram2123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2123_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a2802130321095a832a88295a285))).map Grid.toRows)
private def box17503_13_gram2123_run16 : Option (Grid 11) := box17503_13_gram2123_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2123_run16_eq : (box17503_13_gram2123_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a2802130321095a832a88295a285)) = box17503_13_gram2123_run16 := by decide +kernel

private def box17503_13_gram2123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2123_run16.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_13_gram2123_run24 : Option (Grid 11) := box17503_13_gram2123_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2123_run24_eq : (box17503_13_gram2123_run16.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_13_gram2123_run24 := by decide +kernel

private theorem box17503_13_gram2123_run : box17503_13_gram2122_left.bind (run row17503Orientation.signs 27 0x809490a2905292a1a2802130321095a832a88295a28591a4a943438182a08490215095a893a851a850a8a94384a140a1a381a081a251) = box17503_13_gram2123_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a1a2802130321095a832a88295a28591a4a943438182a08490215095a893a851a850a8a94384a140a1a381a081a251 box17503_13_gram2123_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a2802130321095a832a88295a28591a4a943438182a08490215095a893a8 box17503_13_gram2123_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a2802130321095a832a88295a285 box17503_13_gram2123_run16_eq (box17503_13_gram2123_run24_eq)))

def box17503_13_gram2123 : Tree 11 := .close 27 0x809490a2905292a1a2802130321095a832a88295a28591a4a943438182a08490215095a893a851a850a8a94384a140a1a381a081a251
private theorem box17503_13_gram2123_checked : box17503_13_gram2123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2122_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2123_run (by decide +kernel)

private def box17503_13_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2122_right.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a850a886a7a69791a451a487a37183a94397a187a184a140a1a381a081a251a031))).map Grid.toRows)
private def box17503_13_gram2124_run0 : Option (Grid 11) := box17503_13_gram2124_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2124_run0_eq : (box17503_13_gram2122_right.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a850a886a7a69791a451a487a37183a94397a187a184a140a1a381a081a251a031)) = box17503_13_gram2124_run0 := by decide +kernel

private def box17503_13_gram2124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2124_run0.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a850a886a7a69791a451a487a37183a943))).map Grid.toRows)
private def box17503_13_gram2124_run8 : Option (Grid 11) := box17503_13_gram2124_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2124_run8_eq : (box17503_13_gram2124_run0.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a850a886a7a69791a451a487a37183a943)) = box17503_13_gram2124_run8 := by decide +kernel

private def box17503_13_gram2124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2124_run8.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a8))).map Grid.toRows)
private def box17503_13_gram2124_run16 : Option (Grid 11) := box17503_13_gram2124_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2124_run16_eq : (box17503_13_gram2124_run8.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a8)) = box17503_13_gram2124_run16 := by decide +kernel

private def box17503_13_gram2124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2124_run16.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a0))).map Grid.toRows)
private def box17503_13_gram2124_run24 : Option (Grid 11) := box17503_13_gram2124_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2124_run24_eq : (box17503_13_gram2124_run16.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a0)) = box17503_13_gram2124_run24 := by decide +kernel

private def box17503_13_gram2124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2124_run24.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a2859285))).map Grid.toRows)
private def box17503_13_gram2124_run32 : Option (Grid 11) := box17503_13_gram2124_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2124_run32_eq : (box17503_13_gram2124_run24.bind (run row17503Orientation.signs 8 0xa291a241a921a2809180218082404230213032a842968295a2859285)) = box17503_13_gram2124_run32 := by decide +kernel

private def box17503_13_gram2124_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2124_run32.bind (run row17503Orientation.signs 6 0xa291a241a921a28091802180))).map Grid.toRows)
private def box17503_13_gram2124_run40 : Option (Grid 11) := box17503_13_gram2124_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2124_run40_eq : (box17503_13_gram2124_run32.bind (run row17503Orientation.signs 6 0xa291a241a921a28091802180)) = box17503_13_gram2124_run40 := by decide +kernel

private theorem box17503_13_gram2124_run : box17503_13_gram2122_right.bind (run row17503Orientation.signs 46 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a850a886a7a69791a451a487a37183a94397a187a184a140a1a381a081a251a031) = box17503_13_gram2124_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a850a886a7a69791a451a487a37183a94397a187a184a140a1a381a081a251a031 box17503_13_gram2124_run0_eq (run_from_eq row17503Orientation.signs 8 30 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a850a886a7a69791a451a487a37183a943 box17503_13_gram2124_run8_eq (run_from_eq row17503Orientation.signs 8 22 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a8 box17503_13_gram2124_run16_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a0 box17503_13_gram2124_run24_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a241a921a2809180218082404230213032a842968295a2859285 box17503_13_gram2124_run32_eq (box17503_13_gram2124_run40_eq)))))

def box17503_13_gram2124 : Tree 11 := .close 46 0xa291a241a921a2809180218082404230213032a842968295a285928591a4a9439052438192717251425182a06480215064a997a895a875a893a851a850a886a7a69791a451a487a37183a94397a187a184a140a1a381a081a251a031
private theorem box17503_13_gram2124_checked : box17503_13_gram2124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2122_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2124_run (by decide +kernel)

def box17503_13_gram2122 : Tree 11 := .split 37 0x918090529081a285928582a08295a28595a88295928591a451a4a94354a182a0215095a893a851a47183a94360524381a251215093a851a850a887a3a943954384a1a3814381a0818031 1 10 (169291329480318) box17503_13_gram2123 box17503_13_gram2124
private theorem box17503_13_gram2122_checked : box17503_13_gram2122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2121_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2122_run box17503_13_gram2122_left_eq box17503_13_gram2122_right_eq box17503_13_gram2123_checked box17503_13_gram2124_checked

private def box17503_13_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2121_right.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1438193a891a851a850a887a395a384a3a94387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram2125_run0 : Option (Grid 11) := box17503_13_gram2125_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2125_run0_eq : (box17503_13_gram2121_right.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1438193a891a851a850a887a395a384a3a94387a184a140a1a3814381a0818031)) = box17503_13_gram2125_run0 := by decide +kernel

private def box17503_13_gram2125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2125_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1438193a891a851a850a887a395a384a3))).map Grid.toRows)
private def box17503_13_gram2125_run8 : Option (Grid 11) := box17503_13_gram2125_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2125_run8_eq : (box17503_13_gram2125_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1438193a891a851a850a887a395a384a3)) = box17503_13_gram2125_run8 := by decide +kernel

private def box17503_13_gram2125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2125_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1))).map Grid.toRows)
private def box17503_13_gram2125_run16 : Option (Grid 11) := box17503_13_gram2125_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2125_run16_eq : (box17503_13_gram2125_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1)) = box17503_13_gram2125_run16 := by decide +kernel

private def box17503_13_gram2125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2125_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a9))).map Grid.toRows)
private def box17503_13_gram2125_run24 : Option (Grid 11) := box17503_13_gram2125_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2125_run24_eq : (box17503_13_gram2125_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a9)) = box17503_13_gram2125_run24 := by decide +kernel

private def box17503_13_gram2125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2125_run24.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7))).map Grid.toRows)
private def box17503_13_gram2125_run32 : Option (Grid 11) := box17503_13_gram2125_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2125_run32_eq : (box17503_13_gram2125_run24.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7)) = box17503_13_gram2125_run32 := by decide +kernel

private def box17503_13_gram2125_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2125_run32.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a285))).map Grid.toRows)
private def box17503_13_gram2125_run40 : Option (Grid 11) := box17503_13_gram2125_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2125_run40_eq : (box17503_13_gram2125_run32.bind (run row17503Orientation.signs 8 0x321032942194429392a14381a25142512130321093a832a8429684a5a285)) = box17503_13_gram2125_run40 := by decide +kernel

private def box17503_13_gram2125_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2125_run40.bind (run row17503Orientation.signs 7 0x321032942194429392a14381a251))).map Grid.toRows)
private def box17503_13_gram2125_run48 : Option (Grid 11) := box17503_13_gram2125_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2125_run48_eq : (box17503_13_gram2125_run40.bind (run row17503Orientation.signs 7 0x321032942194429392a14381a251)) = box17503_13_gram2125_run48 := by decide +kernel

private theorem box17503_13_gram2125_run : box17503_13_gram2121_right.bind (run row17503Orientation.signs 55 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1438193a891a851a850a887a395a384a3a94387a184a140a1a3814381a0818031) = box17503_13_gram2125_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1438193a891a851a850a887a395a384a3a94387a184a140a1a3814381a0818031 box17503_13_gram2125_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1438193a891a851a850a887a395a384a3 box17503_13_gram2125_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1 box17503_13_gram2125_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a9 box17503_13_gram2125_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7 box17503_13_gram2125_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x321032942194429392a14381a25142512130321093a832a8429684a5a285 box17503_13_gram2125_run40_eq (box17503_13_gram2125_run48_eq))))))

def box17503_13_gram2125 : Tree 11 := .close 55 0x321032942194429392a14381a25142512130321093a832a8429684a5a28591a492a3a25164802130321032a886a7a69782a582959271a2517251215064a997a895a851a47183a943605275a154a1438193a891a851a850a887a395a384a3a94387a184a140a1a3814381a0818031
private theorem box17503_13_gram2125_checked : box17503_13_gram2125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2121_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2125_run (by decide +kernel)

def box17503_13_gram2121 : Tree 11 := .split 13 0x903193a884a554a1a94191a451a454a1a941503153a891a851a8 1 8 (164169362333132) box17503_13_gram2122 box17503_13_gram2125
private theorem box17503_13_gram2121_checked : box17503_13_gram2121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2117_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2121_run box17503_13_gram2121_left_eq box17503_13_gram2121_right_eq box17503_13_gram2122_checked box17503_13_gram2125_checked

def box17503_13_gram2117 : Tree 11 := .split 8 0x51a454a1a37151a4718387a184a1a031 8 10 (-64079977208828) box17503_13_gram2118 box17503_13_gram2121
theorem box17503_13_gram2117_checked : box17503_13_gram2117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2103_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2117_run box17503_13_gram2117_left_eq box17503_13_gram2117_right_eq box17503_13_gram2118_checked box17503_13_gram2121_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
