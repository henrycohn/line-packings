module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1378_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_7_gram1442_run0 : Option (Grid 11) := box17503_7_gram1442_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1442_run0_eq : (box17503_7_gram1378_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_7_gram1442_run0 := by decide +kernel

private theorem box17503_7_gram1442_run : box17503_7_gram1378_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_7_gram1442_run0 :=
  box17503_7_gram1442_run0_eq

private def box17503_7_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1442_run0 0 0 8 10 (-20257553397647) false).map Grid.toRows)
private def box17503_7_gram1442_left : Option (Grid 11) := box17503_7_gram1442_leftRows.map Grid.ofRows
private theorem box17503_7_gram1442_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1442_run0 0 0 8 10 (-20257553397647) false = box17503_7_gram1442_left := by decide +kernel

private def box17503_7_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1442_run0 0 0 8 10 (-20257553397647) true).map Grid.toRows)
private def box17503_7_gram1442_right : Option (Grid 11) := box17503_7_gram1442_rightRows.map Grid.ofRows
private theorem box17503_7_gram1442_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1442_run0 0 0 8 10 (-20257553397647) true = box17503_7_gram1442_right := by decide +kernel

private theorem box17503_7_gram1443_run : box17503_7_gram1442_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1442_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1442_left

private def box17503_7_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1442_left 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1443_left : Option (Grid 11) := box17503_7_gram1443_leftRows.map Grid.ofRows
private theorem box17503_7_gram1443_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1442_left 0 0 1 8 (173097215861337) false = box17503_7_gram1443_left := by decide +kernel

private def box17503_7_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1442_left 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1443_right : Option (Grid 11) := box17503_7_gram1443_rightRows.map Grid.ofRows
private theorem box17503_7_gram1443_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1442_left 0 0 1 8 (173097215861337) true = box17503_7_gram1443_right := by decide +kernel

private def box17503_7_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1443_left.bind (run row17503Orientation.signs 2 0x51a48031))).map Grid.toRows)
private def box17503_7_gram1444_run0 : Option (Grid 11) := box17503_7_gram1444_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1444_run0_eq : (box17503_7_gram1443_left.bind (run row17503Orientation.signs 2 0x51a48031)) = box17503_7_gram1444_run0 := by decide +kernel

private theorem box17503_7_gram1444_run : box17503_7_gram1443_left.bind (run row17503Orientation.signs 2 0x51a48031) = box17503_7_gram1444_run0 :=
  box17503_7_gram1444_run0_eq

private def box17503_7_gram1444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1444_run0 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1444_left : Option (Grid 11) := box17503_7_gram1444_leftRows.map Grid.ofRows
private theorem box17503_7_gram1444_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1444_run0 0 0 1 10 (184985290096838) false = box17503_7_gram1444_left := by decide +kernel

private def box17503_7_gram1444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1444_run0 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1444_right : Option (Grid 11) := box17503_7_gram1444_rightRows.map Grid.ofRows
private theorem box17503_7_gram1444_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1444_run0 0 0 1 10 (184985290096838) true = box17503_7_gram1444_right := by decide +kernel

private def box17503_7_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1444_left.bind (run row17503Orientation.signs 8 0x84a5918354a1938151a891a451a4918354a19381a371))).map Grid.toRows)
private def box17503_7_gram1445_run0 : Option (Grid 11) := box17503_7_gram1445_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1445_run0_eq : (box17503_7_gram1444_left.bind (run row17503Orientation.signs 8 0x84a5918354a1938151a891a451a4918354a19381a371)) = box17503_7_gram1445_run0 := by decide +kernel

private def box17503_7_gram1445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1445_run0.bind (run row17503Orientation.signs 3 0x84a5918354a1))).map Grid.toRows)
private def box17503_7_gram1445_run8 : Option (Grid 11) := box17503_7_gram1445_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1445_run8_eq : (box17503_7_gram1445_run0.bind (run row17503Orientation.signs 3 0x84a5918354a1)) = box17503_7_gram1445_run8 := by decide +kernel

private theorem box17503_7_gram1445_run : box17503_7_gram1444_left.bind (run row17503Orientation.signs 11 0x84a5918354a1938151a891a451a4918354a19381a371) = box17503_7_gram1445_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x84a5918354a1938151a891a451a4918354a19381a371 box17503_7_gram1445_run0_eq (box17503_7_gram1445_run8_eq)

private def box17503_7_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1445_run8 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1445_left : Option (Grid 11) := box17503_7_gram1445_leftRows.map Grid.ofRows
private theorem box17503_7_gram1445_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1445_run8 0 0 8 10 (-32928917759124) false = box17503_7_gram1445_left := by decide +kernel

private def box17503_7_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1445_run8 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1445_right : Option (Grid 11) := box17503_7_gram1445_rightRows.map Grid.ofRows
private theorem box17503_7_gram1445_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1445_run8 0 0 8 10 (-32928917759124) true = box17503_7_gram1445_right := by decide +kernel

private def box17503_7_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1445_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a25151a454a151a454a151a454a1a94191a451a4a94153a891a851a891a487a3a381a941))).map Grid.toRows)
private def box17503_7_gram1446_run0 : Option (Grid 11) := box17503_7_gram1446_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1446_run0_eq : (box17503_7_gram1445_left.bind (run row17503Orientation.signs 8 0x93a851a454a1a25151a454a151a454a151a454a1a94191a451a4a94153a891a851a891a487a3a381a941)) = box17503_7_gram1446_run0 := by decide +kernel

private def box17503_7_gram1446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1446_run0.bind (run row17503Orientation.signs 8 0x93a851a454a1a25151a454a151a454a151a454a1a94191a451a4))).map Grid.toRows)
private def box17503_7_gram1446_run8 : Option (Grid 11) := box17503_7_gram1446_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1446_run8_eq : (box17503_7_gram1446_run0.bind (run row17503Orientation.signs 8 0x93a851a454a1a25151a454a151a454a151a454a1a94191a451a4)) = box17503_7_gram1446_run8 := by decide +kernel

private def box17503_7_gram1446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1446_run8.bind (run row17503Orientation.signs 5 0x93a851a454a1a25151a4))).map Grid.toRows)
private def box17503_7_gram1446_run16 : Option (Grid 11) := box17503_7_gram1446_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1446_run16_eq : (box17503_7_gram1446_run8.bind (run row17503Orientation.signs 5 0x93a851a454a1a25151a4)) = box17503_7_gram1446_run16 := by decide +kernel

private theorem box17503_7_gram1446_run : box17503_7_gram1445_left.bind (run row17503Orientation.signs 21 0x93a851a454a1a25151a454a151a454a151a454a1a94191a451a4a94153a891a851a891a487a3a381a941) = box17503_7_gram1446_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a851a454a1a25151a454a151a454a151a454a1a94191a451a4a94153a891a851a891a487a3a381a941 box17503_7_gram1446_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a851a454a1a25151a454a151a454a151a454a1a94191a451a4 box17503_7_gram1446_run8_eq (box17503_7_gram1446_run16_eq))

private def box17503_7_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1446_run16 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1446_left : Option (Grid 11) := box17503_7_gram1446_leftRows.map Grid.ofRows
private theorem box17503_7_gram1446_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1446_run16 0 0 1 8 (160817496562848) false = box17503_7_gram1446_left := by decide +kernel

private def box17503_7_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1446_run16 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1446_right : Option (Grid 11) := box17503_7_gram1446_rightRows.map Grid.ofRows
private theorem box17503_7_gram1446_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1446_run16 0 0 1 8 (160817496562848) true = box17503_7_gram1446_right := by decide +kernel

private def box17503_7_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1446_left.bind (run row17503Orientation.signs 8 0x312032a921988295a285928582a095a893a8a28591a4a293a9439543438182a093a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1447_run0 : Option (Grid 11) := box17503_7_gram1447_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1447_run0_eq : (box17503_7_gram1446_left.bind (run row17503Orientation.signs 8 0x312032a921988295a285928582a095a893a8a28591a4a293a9439543438182a093a8a94384a1a3814381a0818031)) = box17503_7_gram1447_run0 := by decide +kernel

private def box17503_7_gram1447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1447_run0.bind (run row17503Orientation.signs 8 0x312032a921988295a285928582a095a893a8a28591a4a293a94395434381))).map Grid.toRows)
private def box17503_7_gram1447_run8 : Option (Grid 11) := box17503_7_gram1447_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1447_run8_eq : (box17503_7_gram1447_run0.bind (run row17503Orientation.signs 8 0x312032a921988295a285928582a095a893a8a28591a4a293a94395434381)) = box17503_7_gram1447_run8 := by decide +kernel

private def box17503_7_gram1447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1447_run8.bind (run row17503Orientation.signs 7 0x312032a921988295a285928582a0))).map Grid.toRows)
private def box17503_7_gram1447_run16 : Option (Grid 11) := box17503_7_gram1447_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1447_run16_eq : (box17503_7_gram1447_run8.bind (run row17503Orientation.signs 7 0x312032a921988295a285928582a0)) = box17503_7_gram1447_run16 := by decide +kernel

private theorem box17503_7_gram1447_run : box17503_7_gram1446_left.bind (run row17503Orientation.signs 23 0x312032a921988295a285928582a095a893a8a28591a4a293a9439543438182a093a8a94384a1a3814381a0818031) = box17503_7_gram1447_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921988295a285928582a095a893a8a28591a4a293a9439543438182a093a8a94384a1a3814381a0818031 box17503_7_gram1447_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921988295a285928582a095a893a8a28591a4a293a94395434381 box17503_7_gram1447_run8_eq (box17503_7_gram1447_run16_eq))

def box17503_7_gram1447 : Tree 11 := .close 23 0x312032a921988295a285928582a095a893a8a28591a4a293a9439543438182a093a8a94384a1a3814381a0818031
private theorem box17503_7_gram1447_checked : box17503_7_gram1447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1446_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1447_run (by decide +kernel)

private def box17503_7_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1446_right.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a893a851a850a891a487a37183a083a943954387a184a1a3814381a08150818031))).map Grid.toRows)
private def box17503_7_gram1448_run0 : Option (Grid 11) := box17503_7_gram1448_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1448_run0_eq : (box17503_7_gram1446_right.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a893a851a850a891a487a37183a083a943954387a184a1a3814381a08150818031)) = box17503_7_gram1448_run0 := by decide +kernel

private def box17503_7_gram1448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1448_run0.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a893a851a850a891a487a37183a083a943))).map Grid.toRows)
private def box17503_7_gram1448_run8 : Option (Grid 11) := box17503_7_gram1448_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1448_run8_eq : (box17503_7_gram1448_run0.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a893a851a850a891a487a37183a083a943)) = box17503_7_gram1448_run8 := by decide +kernel

private def box17503_7_gram1448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1448_run8.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a8))).map Grid.toRows)
private def box17503_7_gram1448_run16 : Option (Grid 11) := box17503_7_gram1448_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1448_run16_eq : (box17503_7_gram1448_run8.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a8)) = box17503_7_gram1448_run16 := by decide +kernel

private def box17503_7_gram1448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1448_run16.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271))).map Grid.toRows)
private def box17503_7_gram1448_run24 : Option (Grid 11) := box17503_7_gram1448_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1448_run24_eq : (box17503_7_gram1448_run16.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271)) = box17503_7_gram1448_run24 := by decide +kernel

private def box17503_7_gram1448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1448_run24.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251425190318490918091302130321032a9))).map Grid.toRows)
private def box17503_7_gram1448_run32 : Option (Grid 11) := box17503_7_gram1448_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1448_run32_eq : (box17503_7_gram1448_run24.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251425190318490918091302130321032a9)) = box17503_7_gram1448_run32 := by decide +kernel

private def box17503_7_gram1448_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1448_run32.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251))).map Grid.toRows)
private def box17503_7_gram1448_run40 : Option (Grid 11) := box17503_7_gram1448_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1448_run40_eq : (box17503_7_gram1448_run32.bind (run row17503Orientation.signs 8 0x2054429392435092905254a192a14381a251)) = box17503_7_gram1448_run40 := by decide +kernel

private def box17503_7_gram1448_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1448_run40.bind (run row17503Orientation.signs 1 0x2054))).map Grid.toRows)
private def box17503_7_gram1448_run48 : Option (Grid 11) := box17503_7_gram1448_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1448_run48_eq : (box17503_7_gram1448_run40.bind (run row17503Orientation.signs 1 0x2054)) = box17503_7_gram1448_run48 := by decide +kernel

private theorem box17503_7_gram1448_run : box17503_7_gram1446_right.bind (run row17503Orientation.signs 49 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a893a851a850a891a487a37183a083a943954387a184a1a3814381a08150818031) = box17503_7_gram1448_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a893a851a850a891a487a37183a083a943954387a184a1a3814381a08150818031 box17503_7_gram1448_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a893a851a850a891a487a37183a083a943 box17503_7_gram1448_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a8 box17503_7_gram1448_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271 box17503_7_gram1448_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x2054429392435092905254a192a14381a251425190318490918091302130321032a9 box17503_7_gram1448_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x2054429392435092905254a192a14381a251 box17503_7_gram1448_run40_eq (box17503_7_gram1448_run48_eq))))))

def box17503_7_gram1448 : Tree 11 := .close 49 0x2054429392435092905254a192a14381a251425190318490918091302130321032a993a842a5a293a943905240a143819271a251725192319031215097a895a875a893a851a850a891a487a37183a083a943954387a184a1a3814381a08150818031
private theorem box17503_7_gram1448_checked : box17503_7_gram1448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1446_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1448_run (by decide +kernel)

def box17503_7_gram1446 : Tree 11 := .split 21 0x93a851a454a1a25151a454a151a454a151a454a1a94191a451a4a94153a891a851a891a487a3a381a941 1 8 (160817496562848) box17503_7_gram1447 box17503_7_gram1448
private theorem box17503_7_gram1446_checked : box17503_7_gram1446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1445_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1446_run box17503_7_gram1446_left_eq box17503_7_gram1446_right_eq box17503_7_gram1447_checked box17503_7_gram1448_checked

private def box17503_7_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1445_right.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4918354a193a851a454a1a94191a451a4a94191a4a94191a451a884a19381a941))).map Grid.toRows)
private def box17503_7_gram1449_run0 : Option (Grid 11) := box17503_7_gram1449_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1449_run0_eq : (box17503_7_gram1445_right.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4918354a193a851a454a1a94191a451a4a94191a4a94191a451a884a19381a941)) = box17503_7_gram1449_run0 := by decide +kernel

private def box17503_7_gram1449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1449_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4918354a193a851a454a1a94191a451a4))).map Grid.toRows)
private def box17503_7_gram1449_run8 : Option (Grid 11) := box17503_7_gram1449_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1449_run8_eq : (box17503_7_gram1449_run0.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4918354a193a851a454a1a94191a451a4)) = box17503_7_gram1449_run8 := by decide +kernel

private def box17503_7_gram1449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1449_run8.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4))).map Grid.toRows)
private def box17503_7_gram1449_run16 : Option (Grid 11) := box17503_7_gram1449_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1449_run16_eq : (box17503_7_gram1449_run8.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4)) = box17503_7_gram1449_run16 := by decide +kernel

private def box17503_7_gram1449_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1449_run16.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a251a94191a4))).map Grid.toRows)
private def box17503_7_gram1449_run24 : Option (Grid 11) := box17503_7_gram1449_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1449_run24_eq : (box17503_7_gram1449_run16.bind (run row17503Orientation.signs 8 0x93a8a94191a49183a94193a891a4a251a94191a4)) = box17503_7_gram1449_run24 := by decide +kernel

private def box17503_7_gram1449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1449_run24.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_7_gram1449_run32 : Option (Grid 11) := box17503_7_gram1449_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1449_run32_eq : (box17503_7_gram1449_run24.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_7_gram1449_run32 := by decide +kernel

private theorem box17503_7_gram1449_run : box17503_7_gram1445_right.bind (run row17503Orientation.signs 34 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4918354a193a851a454a1a94191a451a4a94191a4a94191a451a884a19381a941) = box17503_7_gram1449_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4918354a193a851a454a1a94191a451a4a94191a4a94191a451a884a19381a941 box17503_7_gram1449_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4918354a193a851a454a1a94191a451a4 box17503_7_gram1449_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4 box17503_7_gram1449_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a94191a49183a94193a891a4a251a94191a4 box17503_7_gram1449_run24_eq (box17503_7_gram1449_run32_eq))))

private def box17503_7_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1449_run32 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1449_left : Option (Grid 11) := box17503_7_gram1449_leftRows.map Grid.ofRows
private theorem box17503_7_gram1449_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1449_run32 0 0 1 8 (160817496562848) false = box17503_7_gram1449_left := by decide +kernel

private def box17503_7_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1449_run32 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1449_right : Option (Grid 11) := box17503_7_gram1449_rightRows.map Grid.ofRows
private theorem box17503_7_gram1449_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1449_run32 0 0 1 8 (160817496562848) true = box17503_7_gram1449_right := by decide +kernel

private def box17503_7_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1449_left.bind (run row17503Orientation.signs 8 0x80944093905292a8a2859285954382a0a28582a093a853a850a8a94340a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_7_gram1450_run0 : Option (Grid 11) := box17503_7_gram1450_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1450_run0_eq : (box17503_7_gram1449_left.bind (run row17503Orientation.signs 8 0x80944093905292a8a2859285954382a0a28582a093a853a850a8a94340a1a3814381a081508190318031)) = box17503_7_gram1450_run0 := by decide +kernel

private def box17503_7_gram1450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1450_run0.bind (run row17503Orientation.signs 8 0x80944093905292a8a2859285954382a0a28582a093a853a850a8))).map Grid.toRows)
private def box17503_7_gram1450_run8 : Option (Grid 11) := box17503_7_gram1450_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1450_run8_eq : (box17503_7_gram1450_run0.bind (run row17503Orientation.signs 8 0x80944093905292a8a2859285954382a0a28582a093a853a850a8)) = box17503_7_gram1450_run8 := by decide +kernel

private def box17503_7_gram1450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1450_run8.bind (run row17503Orientation.signs 5 0x80944093905292a8a285))).map Grid.toRows)
private def box17503_7_gram1450_run16 : Option (Grid 11) := box17503_7_gram1450_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1450_run16_eq : (box17503_7_gram1450_run8.bind (run row17503Orientation.signs 5 0x80944093905292a8a285)) = box17503_7_gram1450_run16 := by decide +kernel

private theorem box17503_7_gram1450_run : box17503_7_gram1449_left.bind (run row17503Orientation.signs 21 0x80944093905292a8a2859285954382a0a28582a093a853a850a8a94340a1a3814381a081508190318031) = box17503_7_gram1450_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80944093905292a8a2859285954382a0a28582a093a853a850a8a94340a1a3814381a081508190318031 box17503_7_gram1450_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80944093905292a8a2859285954382a0a28582a093a853a850a8 box17503_7_gram1450_run8_eq (box17503_7_gram1450_run16_eq))

def box17503_7_gram1450 : Tree 11 := .close 21 0x80944093905292a8a2859285954382a0a28582a093a853a850a8a94340a1a3814381a081508190318031
private theorem box17503_7_gram1450_checked : box17503_7_gram1450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1449_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1450_run (by decide +kernel)

private def box17503_7_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1449_right.bind (run row17503Orientation.signs 8 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a14381a25182a093a853a851a850a8a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_7_gram1451_run0 : Option (Grid 11) := box17503_7_gram1451_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1451_run0_eq : (box17503_7_gram1449_right.bind (run row17503Orientation.signs 8 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a14381a25182a093a853a851a850a8a94384a140a1a3814381a081508190318031)) = box17503_7_gram1451_run0 := by decide +kernel

private def box17503_7_gram1451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1451_run0.bind (run row17503Orientation.signs 8 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a14381a25182a093a853a851a850a8a943))).map Grid.toRows)
private def box17503_7_gram1451_run8 : Option (Grid 11) := box17503_7_gram1451_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1451_run8_eq : (box17503_7_gram1451_run0.bind (run row17503Orientation.signs 8 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a14381a25182a093a853a851a850a8a943)) = box17503_7_gram1451_run8 := by decide +kernel

private def box17503_7_gram1451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1451_run8.bind (run row17503Orientation.signs 8 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a1))).map Grid.toRows)
private def box17503_7_gram1451_run16 : Option (Grid 11) := box17503_7_gram1451_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1451_run16_eq : (box17503_7_gram1451_run8.bind (run row17503Orientation.signs 8 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a1)) = box17503_7_gram1451_run16 := by decide +kernel

private def box17503_7_gram1451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1451_run16.bind (run row17503Orientation.signs 8 0x40939052438140815031849095205098928551a4905254a1503182a095a8))).map Grid.toRows)
private def box17503_7_gram1451_run24 : Option (Grid 11) := box17503_7_gram1451_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1451_run24_eq : (box17503_7_gram1451_run16.bind (run row17503Orientation.signs 8 0x40939052438140815031849095205098928551a4905254a1503182a095a8)) = box17503_7_gram1451_run24 := by decide +kernel

private def box17503_7_gram1451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1451_run24.bind (run row17503Orientation.signs 7 0x4093905243814081503184909520))).map Grid.toRows)
private def box17503_7_gram1451_run32 : Option (Grid 11) := box17503_7_gram1451_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1451_run32_eq : (box17503_7_gram1451_run24.bind (run row17503Orientation.signs 7 0x4093905243814081503184909520)) = box17503_7_gram1451_run32 := by decide +kernel

private theorem box17503_7_gram1451_run : box17503_7_gram1449_right.bind (run row17503Orientation.signs 39 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a14381a25182a093a853a851a850a8a94384a140a1a3814381a081508190318031) = box17503_7_gram1451_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a14381a25182a093a853a851a850a8a94384a140a1a3814381a081508190318031 box17503_7_gram1451_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a14381a25182a093a853a851a850a8a943 box17503_7_gram1451_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a1 box17503_7_gram1451_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x40939052438140815031849095205098928551a4905254a1503182a095a8 box17503_7_gram1451_run24_eq (box17503_7_gram1451_run32_eq))))

def box17503_7_gram1451 : Tree 11 := .close 39 0x40939052438140815031849095205098928551a4905254a1503182a095a893a890a8928551a4a293a943954354a14381a25182a093a853a851a850a8a94384a140a1a3814381a081508190318031
private theorem box17503_7_gram1451_checked : box17503_7_gram1451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1449_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1451_run (by decide +kernel)

def box17503_7_gram1449 : Tree 11 := .split 34 0x93a8a94191a49183a94193a891a4a251a94191a451a4918354a193a851a454a1a94151a4918354a193a851a454a1a94191a451a4a94191a4a94191a451a884a19381a941 1 8 (160817496562848) box17503_7_gram1450 box17503_7_gram1451
private theorem box17503_7_gram1449_checked : box17503_7_gram1449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1445_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1449_run box17503_7_gram1449_left_eq box17503_7_gram1449_right_eq box17503_7_gram1450_checked box17503_7_gram1451_checked

def box17503_7_gram1445 : Tree 11 := .split 11 0x84a5918354a1938151a891a451a4918354a19381a371 8 10 (-32928917759124) box17503_7_gram1446 box17503_7_gram1449
private theorem box17503_7_gram1445_checked : box17503_7_gram1445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1444_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1445_run box17503_7_gram1445_left_eq box17503_7_gram1445_right_eq box17503_7_gram1446_checked box17503_7_gram1449_checked

private def box17503_7_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1444_right.bind (run row17503Orientation.signs 8 0x84a551a4a94354a1508193a851a487a3a94354a193a851a454a193814381a371a94184a091a851a891a4718387a1a041a031))).map Grid.toRows)
private def box17503_7_gram1452_run0 : Option (Grid 11) := box17503_7_gram1452_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1452_run0_eq : (box17503_7_gram1444_right.bind (run row17503Orientation.signs 8 0x84a551a4a94354a1508193a851a487a3a94354a193a851a454a193814381a371a94184a091a851a891a4718387a1a041a031)) = box17503_7_gram1452_run0 := by decide +kernel

private def box17503_7_gram1452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1452_run0.bind (run row17503Orientation.signs 8 0x84a551a4a94354a1508193a851a487a3a94354a193a851a454a193814381a371a941))).map Grid.toRows)
private def box17503_7_gram1452_run8 : Option (Grid 11) := box17503_7_gram1452_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1452_run8_eq : (box17503_7_gram1452_run0.bind (run row17503Orientation.signs 8 0x84a551a4a94354a1508193a851a487a3a94354a193a851a454a193814381a371a941)) = box17503_7_gram1452_run8 := by decide +kernel

private def box17503_7_gram1452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1452_run8.bind (run row17503Orientation.signs 8 0x84a551a4a94354a1508193a851a487a3a943))).map Grid.toRows)
private def box17503_7_gram1452_run16 : Option (Grid 11) := box17503_7_gram1452_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1452_run16_eq : (box17503_7_gram1452_run8.bind (run row17503Orientation.signs 8 0x84a551a4a94354a1508193a851a487a3a943)) = box17503_7_gram1452_run16 := by decide +kernel

private def box17503_7_gram1452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1452_run16.bind (run row17503Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box17503_7_gram1452_run24 : Option (Grid 11) := box17503_7_gram1452_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1452_run24_eq : (box17503_7_gram1452_run16.bind (run row17503Orientation.signs 1 0x84a5)) = box17503_7_gram1452_run24 := by decide +kernel

private theorem box17503_7_gram1452_run : box17503_7_gram1444_right.bind (run row17503Orientation.signs 25 0x84a551a4a94354a1508193a851a487a3a94354a193a851a454a193814381a371a94184a091a851a891a4718387a1a041a031) = box17503_7_gram1452_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x84a551a4a94354a1508193a851a487a3a94354a193a851a454a193814381a371a94184a091a851a891a4718387a1a041a031 box17503_7_gram1452_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x84a551a4a94354a1508193a851a487a3a94354a193a851a454a193814381a371a941 box17503_7_gram1452_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x84a551a4a94354a1508193a851a487a3a943 box17503_7_gram1452_run16_eq (box17503_7_gram1452_run24_eq)))

private def box17503_7_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1452_run24 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1452_left : Option (Grid 11) := box17503_7_gram1452_leftRows.map Grid.ofRows
private theorem box17503_7_gram1452_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1452_run24 0 0 8 10 (-32928917759124) false = box17503_7_gram1452_left := by decide +kernel

private def box17503_7_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1452_run24 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1452_right : Option (Grid 11) := box17503_7_gram1452_rightRows.map Grid.ofRows
private theorem box17503_7_gram1452_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1452_run24 0 0 8 10 (-32928917759124) true = box17503_7_gram1452_right := by decide +kernel

private def box17503_7_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1452_left.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943954360524381a371a251215093a853a891a851a850a8718387a184a140a1a081))).map Grid.toRows)
private def box17503_7_gram1453_run0 : Option (Grid 11) := box17503_7_gram1453_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1453_run0_eq : (box17503_7_gram1452_left.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943954360524381a371a251215093a853a891a851a850a8718387a184a140a1a081)) = box17503_7_gram1453_run0 := by decide +kernel

private def box17503_7_gram1453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1453_run0.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943954360524381a371a251215093a853a8))).map Grid.toRows)
private def box17503_7_gram1453_run8 : Option (Grid 11) := box17503_7_gram1453_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1453_run8_eq : (box17503_7_gram1453_run0.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943954360524381a371a251215093a853a8)) = box17503_7_gram1453_run8 := by decide +kernel

private def box17503_7_gram1453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1453_run8.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943))).map Grid.toRows)
private def box17503_7_gram1453_run16 : Option (Grid 11) := box17503_7_gram1453_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1453_run16_eq : (box17503_7_gram1453_run8.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943)) = box17503_7_gram1453_run16 := by decide +kernel

private def box17503_7_gram1453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1453_run16.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a0))).map Grid.toRows)
private def box17503_7_gram1453_run24 : Option (Grid 11) := box17503_7_gram1453_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1453_run24_eq : (box17503_7_gram1453_run16.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a0)) = box17503_7_gram1453_run24 := by decide +kernel

private def box17503_7_gram1453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1453_run24.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a4))).map Grid.toRows)
private def box17503_7_gram1453_run32 : Option (Grid 11) := box17503_7_gram1453_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1453_run32_eq : (box17503_7_gram1453_run24.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a4)) = box17503_7_gram1453_run32 := by decide +kernel

private def box17503_7_gram1453_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1453_run32.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a9418490913021309520))).map Grid.toRows)
private def box17503_7_gram1453_run40 : Option (Grid 11) := box17503_7_gram1453_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1453_run40_eq : (box17503_7_gram1453_run32.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a391438192717261a2517251a9418490913021309520)) = box17503_7_gram1453_run40 := by decide +kernel

private def box17503_7_gram1453_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1453_run40.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a39143819271))).map Grid.toRows)
private def box17503_7_gram1453_run48 : Option (Grid 11) := box17503_7_gram1453_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1453_run48_eq : (box17503_7_gram1453_run40.bind (run row17503Orientation.signs 8 0x809484a3409390a2a0929052a39143819271)) = box17503_7_gram1453_run48 := by decide +kernel

private def box17503_7_gram1453_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1453_run48.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_7_gram1453_run56 : Option (Grid 11) := box17503_7_gram1453_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1453_run56_eq : (box17503_7_gram1453_run48.bind (run row17503Orientation.signs 1 0x8094)) = box17503_7_gram1453_run56 := by decide +kernel

private theorem box17503_7_gram1453_run : box17503_7_gram1452_left.bind (run row17503Orientation.signs 57 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943954360524381a371a251215093a853a891a851a850a8718387a184a140a1a081) = box17503_7_gram1453_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943954360524381a371a251215093a853a891a851a850a8718387a184a140a1a081 box17503_7_gram1453_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943954360524381a371a251215093a853a8 box17503_7_gram1453_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943 box17503_7_gram1453_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a0 box17503_7_gram1453_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a4 box17503_7_gram1453_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x809484a3409390a2a0929052a391438192717261a2517251a9418490913021309520 box17503_7_gram1453_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x809484a3409390a2a0929052a39143819271 box17503_7_gram1453_run48_eq (box17503_7_gram1453_run56_eq)))))))

def box17503_7_gram1453 : Tree 11 := .close 57 0x809484a3409390a2a0929052a391438192717261a2517251a94184909130213095206120321032a850988295a285928551a46194a293905254a192717251903182a064a997a895a875a893a891a4a293a943954360524381a371a251215093a853a891a851a850a8718387a184a140a1a081
private theorem box17503_7_gram1453_checked : box17503_7_gram1453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1452_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1453_run (by decide +kernel)

private def box17503_7_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1452_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0a28582a0a2937183a25193a851a487a3a94354a1a37151a4718354a151a887a3))).map Grid.toRows)
private def box17503_7_gram1454_run0 : Option (Grid 11) := box17503_7_gram1454_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1454_run0_eq : (box17503_7_gram1452_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0a28582a0a2937183a25193a851a487a3a94354a1a37151a4718354a151a887a3)) = box17503_7_gram1454_run0 := by decide +kernel

private def box17503_7_gram1454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1454_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0a28582a0a2937183a25193a851a487a3))).map Grid.toRows)
private def box17503_7_gram1454_run8 : Option (Grid 11) := box17503_7_gram1454_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1454_run8_eq : (box17503_7_gram1454_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0a28582a0a2937183a25193a851a487a3)) = box17503_7_gram1454_run8 := by decide +kernel

private def box17503_7_gram1454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1454_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1454_run16 : Option (Grid 11) := box17503_7_gram1454_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1454_run16_eq : (box17503_7_gram1454_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0)) = box17503_7_gram1454_run16 := by decide +kernel

private def box17503_7_gram1454_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1454_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a0))).map Grid.toRows)
private def box17503_7_gram1454_run24 : Option (Grid 11) := box17503_7_gram1454_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1454_run24_eq : (box17503_7_gram1454_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a0)) = box17503_7_gram1454_run24 := by decide +kernel

private def box17503_7_gram1454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1454_run24.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_7_gram1454_run32 : Option (Grid 11) := box17503_7_gram1454_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1454_run32_eq : (box17503_7_gram1454_run24.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_7_gram1454_run32 := by decide +kernel

private theorem box17503_7_gram1454_run : box17503_7_gram1452_right.bind (run row17503Orientation.signs 37 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0a28582a0a2937183a25193a851a487a3a94354a1a37151a4718354a151a887a3) = box17503_7_gram1454_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0a28582a0a2937183a25193a851a487a3a94354a1a37151a4718354a151a887a3 box17503_7_gram1454_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0a28582a0a2937183a25193a851a487a3 box17503_7_gram1454_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0 box17503_7_gram1454_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a0 box17503_7_gram1454_run24_eq (box17503_7_gram1454_run32_eq))))

private def box17503_7_gram1454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1454_run32 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1454_left : Option (Grid 11) := box17503_7_gram1454_leftRows.map Grid.ofRows
private theorem box17503_7_gram1454_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1454_run32 0 0 1 8 (160817496562848) false = box17503_7_gram1454_left := by decide +kernel

private def box17503_7_gram1454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1454_run32 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1454_right : Option (Grid 11) := box17503_7_gram1454_rightRows.map Grid.ofRows
private theorem box17503_7_gram1454_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1454_run32 0 0 1 8 (160817496562848) true = box17503_7_gram1454_right := by decide +kernel

private def box17503_7_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1454_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928582a0215095a893a850a8a28591a495a3a293a083a943a3814381a081803182a0))).map Grid.toRows)
private def box17503_7_gram1455_run0 : Option (Grid 11) := box17503_7_gram1455_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1455_run0_eq : (box17503_7_gram1454_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928582a0215095a893a850a8a28591a495a3a293a083a943a3814381a081803182a0)) = box17503_7_gram1455_run0 := by decide +kernel

private def box17503_7_gram1455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1455_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928582a0215095a893a850a8a28591a495a3))).map Grid.toRows)
private def box17503_7_gram1455_run8 : Option (Grid 11) := box17503_7_gram1455_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1455_run8_eq : (box17503_7_gram1455_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928582a0215095a893a850a8a28591a495a3)) = box17503_7_gram1455_run8 := by decide +kernel

private def box17503_7_gram1455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1455_run8.bind (run row17503Orientation.signs 6 0x321032a921988295a2859285))).map Grid.toRows)
private def box17503_7_gram1455_run16 : Option (Grid 11) := box17503_7_gram1455_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1455_run16_eq : (box17503_7_gram1455_run8.bind (run row17503Orientation.signs 6 0x321032a921988295a2859285)) = box17503_7_gram1455_run16 := by decide +kernel

private theorem box17503_7_gram1455_run : box17503_7_gram1454_left.bind (run row17503Orientation.signs 22 0x321032a921988295a285928582a0215095a893a850a8a28591a495a3a293a083a943a3814381a081803182a0) = box17503_7_gram1455_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921988295a285928582a0215095a893a850a8a28591a495a3a293a083a943a3814381a081803182a0 box17503_7_gram1455_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921988295a285928582a0215095a893a850a8a28591a495a3 box17503_7_gram1455_run8_eq (box17503_7_gram1455_run16_eq))

def box17503_7_gram1455 : Tree 11 := .close 22 0x321032a921988295a285928582a0215095a893a850a8a28591a495a3a293a083a943a3814381a081803182a0
private theorem box17503_7_gram1455_checked : box17503_7_gram1455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1454_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1455_run (by decide +kernel)

private def box17503_7_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1454_right.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943a381438182a0))).map Grid.toRows)
private def box17503_7_gram1456_run0 : Option (Grid 11) := box17503_7_gram1456_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1456_run0_eq : (box17503_7_gram1454_right.bind (run row17503Orientation.signs 8 0x312032a993a821a5a285a293a943a381438182a0)) = box17503_7_gram1456_run0 := by decide +kernel

private def box17503_7_gram1456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1456_run0.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_7_gram1456_run8 : Option (Grid 11) := box17503_7_gram1456_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1456_run8_eq : (box17503_7_gram1456_run0.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_7_gram1456_run8 := by decide +kernel

private theorem box17503_7_gram1456_run : box17503_7_gram1454_right.bind (run row17503Orientation.signs 10 0x312032a993a821a5a285a293a943a381438182a0) = box17503_7_gram1456_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x312032a993a821a5a285a293a943a381438182a0 box17503_7_gram1456_run0_eq (box17503_7_gram1456_run8_eq)

def box17503_7_gram1456 : Tree 11 := .close 10 0x312032a993a821a5a285a293a943a381438182a0
private theorem box17503_7_gram1456_checked : box17503_7_gram1456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1454_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1456_run (by decide +kernel)

def box17503_7_gram1454 : Tree 11 := .split 37 0xa28582a0a28582a0a28551a454a182a0a285a29382a0a28582a093a853a8a285a943a37182a0a28582a0a28582a0a2937183a25193a851a487a3a94354a1a37151a4718354a151a887a3 1 8 (160817496562848) box17503_7_gram1455 box17503_7_gram1456
private theorem box17503_7_gram1454_checked : box17503_7_gram1454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1452_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1454_run box17503_7_gram1454_left_eq box17503_7_gram1454_right_eq box17503_7_gram1455_checked box17503_7_gram1456_checked

def box17503_7_gram1452 : Tree 11 := .split 25 0x84a551a4a94354a1508193a851a487a3a94354a193a851a454a193814381a371a94184a091a851a891a4718387a1a041a031 8 10 (-32928917759124) box17503_7_gram1453 box17503_7_gram1454
private theorem box17503_7_gram1452_checked : box17503_7_gram1452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1444_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1452_run box17503_7_gram1452_left_eq box17503_7_gram1452_right_eq box17503_7_gram1453_checked box17503_7_gram1454_checked

def box17503_7_gram1444 : Tree 11 := .split 2 0x51a48031 1 10 (184985290096838) box17503_7_gram1445 box17503_7_gram1452
private theorem box17503_7_gram1444_checked : box17503_7_gram1444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1443_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1444_run box17503_7_gram1444_left_eq box17503_7_gram1444_right_eq box17503_7_gram1445_checked box17503_7_gram1452_checked

private def box17503_7_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1443_right.bind (run row17503Orientation.signs 4 0x51a454a1519851a4))).map Grid.toRows)
private def box17503_7_gram1457_run0 : Option (Grid 11) := box17503_7_gram1457_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1457_run0_eq : (box17503_7_gram1443_right.bind (run row17503Orientation.signs 4 0x51a454a1519851a4)) = box17503_7_gram1457_run0 := by decide +kernel

private theorem box17503_7_gram1457_run : box17503_7_gram1443_right.bind (run row17503Orientation.signs 4 0x51a454a1519851a4) = box17503_7_gram1457_run0 :=
  box17503_7_gram1457_run0_eq

private def box17503_7_gram1457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1457_run0 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1457_left : Option (Grid 11) := box17503_7_gram1457_leftRows.map Grid.ofRows
private theorem box17503_7_gram1457_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1457_run0 0 0 1 10 (184985290096838) false = box17503_7_gram1457_left := by decide +kernel

private def box17503_7_gram1457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1457_run0 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1457_right : Option (Grid 11) := box17503_7_gram1457_rightRows.map Grid.ofRows
private theorem box17503_7_gram1457_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1457_run0 0 0 1 10 (184985290096838) true = box17503_7_gram1457_right := by decide +kernel

private def box17503_7_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1457_left.bind (run row17503Orientation.signs 5 0x51a454a151a851a454a1))).map Grid.toRows)
private def box17503_7_gram1458_run0 : Option (Grid 11) := box17503_7_gram1458_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1458_run0_eq : (box17503_7_gram1457_left.bind (run row17503Orientation.signs 5 0x51a454a151a851a454a1)) = box17503_7_gram1458_run0 := by decide +kernel

private theorem box17503_7_gram1458_run : box17503_7_gram1457_left.bind (run row17503Orientation.signs 5 0x51a454a151a851a454a1) = box17503_7_gram1458_run0 :=
  box17503_7_gram1458_run0_eq

private def box17503_7_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1458_run0 0 0 8 10 (-32928917759124) false).map Grid.toRows)
private def box17503_7_gram1458_left : Option (Grid 11) := box17503_7_gram1458_leftRows.map Grid.ofRows
private theorem box17503_7_gram1458_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1458_run0 0 0 8 10 (-32928917759124) false = box17503_7_gram1458_left := by decide +kernel

private def box17503_7_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1458_run0 0 0 8 10 (-32928917759124) true).map Grid.toRows)
private def box17503_7_gram1458_right : Option (Grid 11) := box17503_7_gram1458_rightRows.map Grid.ofRows
private theorem box17503_7_gram1458_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1458_run0 0 0 8 10 (-32928917759124) true = box17503_7_gram1458_right := by decide +kernel

private def box17503_7_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1458_left.bind (run row17503Orientation.signs 4 0x108551a454a151a8))).map Grid.toRows)
private def box17503_7_gram1459_run0 : Option (Grid 11) := box17503_7_gram1459_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1459_run0_eq : (box17503_7_gram1458_left.bind (run row17503Orientation.signs 4 0x108551a454a151a8)) = box17503_7_gram1459_run0 := by decide +kernel

private theorem box17503_7_gram1459_run : box17503_7_gram1458_left.bind (run row17503Orientation.signs 4 0x108551a454a151a8) = box17503_7_gram1459_run0 :=
  box17503_7_gram1459_run0_eq

def box17503_7_gram1459 : Tree 11 := .close 4 0x108551a454a151a8
private theorem box17503_7_gram1459_checked : box17503_7_gram1459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1458_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1459_run (by decide +kernel)

private def box17503_7_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1458_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8))).map Grid.toRows)
private def box17503_7_gram1460_run0 : Option (Grid 11) := box17503_7_gram1460_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1460_run0_eq : (box17503_7_gram1458_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8)) = box17503_7_gram1460_run0 := by decide +kernel

private theorem box17503_7_gram1460_run : box17503_7_gram1458_right.bind (run row17503Orientation.signs 4 0x108551a454a151a8) = box17503_7_gram1460_run0 :=
  box17503_7_gram1460_run0_eq

def box17503_7_gram1460 : Tree 11 := .close 4 0x108551a454a151a8
private theorem box17503_7_gram1460_checked : box17503_7_gram1460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1458_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1460_run (by decide +kernel)

def box17503_7_gram1458 : Tree 11 := .split 5 0x51a454a151a851a454a1 8 10 (-32928917759124) box17503_7_gram1459 box17503_7_gram1460
private theorem box17503_7_gram1458_checked : box17503_7_gram1458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1457_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1458_run box17503_7_gram1458_left_eq box17503_7_gram1458_right_eq box17503_7_gram1459_checked box17503_7_gram1460_checked

private def box17503_7_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1457_right.bind (run row17503Orientation.signs 3 0x108551a454a1))).map Grid.toRows)
private def box17503_7_gram1461_run0 : Option (Grid 11) := box17503_7_gram1461_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1461_run0_eq : (box17503_7_gram1457_right.bind (run row17503Orientation.signs 3 0x108551a454a1)) = box17503_7_gram1461_run0 := by decide +kernel

private theorem box17503_7_gram1461_run : box17503_7_gram1457_right.bind (run row17503Orientation.signs 3 0x108551a454a1) = box17503_7_gram1461_run0 :=
  box17503_7_gram1461_run0_eq

def box17503_7_gram1461 : Tree 11 := .close 3 0x108551a454a1
private theorem box17503_7_gram1461_checked : box17503_7_gram1461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1457_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1461_run (by decide +kernel)

def box17503_7_gram1457 : Tree 11 := .split 4 0x51a454a1519851a4 1 10 (184985290096838) box17503_7_gram1458 box17503_7_gram1461
private theorem box17503_7_gram1457_checked : box17503_7_gram1457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1443_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1457_run box17503_7_gram1457_left_eq box17503_7_gram1457_right_eq box17503_7_gram1458_checked box17503_7_gram1461_checked

def box17503_7_gram1443 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram1444 box17503_7_gram1457
private theorem box17503_7_gram1443_checked : box17503_7_gram1443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1442_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1443_run box17503_7_gram1443_left_eq box17503_7_gram1443_right_eq box17503_7_gram1444_checked box17503_7_gram1457_checked

private def box17503_7_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1442_right.bind (run row17503Orientation.signs 8 0x51a484a554a151a454a151a4518353a8))).map Grid.toRows)
private def box17503_7_gram1462_run0 : Option (Grid 11) := box17503_7_gram1462_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1462_run0_eq : (box17503_7_gram1442_right.bind (run row17503Orientation.signs 8 0x51a484a554a151a454a151a4518353a8)) = box17503_7_gram1462_run0 := by decide +kernel

private theorem box17503_7_gram1462_run : box17503_7_gram1442_right.bind (run row17503Orientation.signs 8 0x51a484a554a151a454a151a4518353a8) = box17503_7_gram1462_run0 :=
  box17503_7_gram1462_run0_eq

private def box17503_7_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1462_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1462_left : Option (Grid 11) := box17503_7_gram1462_leftRows.map Grid.ofRows
private theorem box17503_7_gram1462_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1462_run0 0 0 1 8 (173097215861337) false = box17503_7_gram1462_left := by decide +kernel

private def box17503_7_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1462_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1462_right : Option (Grid 11) := box17503_7_gram1462_rightRows.map Grid.ofRows
private theorem box17503_7_gram1462_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1462_run0 0 0 1 8 (173097215861337) true = box17503_7_gram1462_right := by decide +kernel

private def box17503_7_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1462_left.bind (run row17503Orientation.signs 4 0x91a4918343818031))).map Grid.toRows)
private def box17503_7_gram1463_run0 : Option (Grid 11) := box17503_7_gram1463_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1463_run0_eq : (box17503_7_gram1462_left.bind (run row17503Orientation.signs 4 0x91a4918343818031)) = box17503_7_gram1463_run0 := by decide +kernel

private theorem box17503_7_gram1463_run : box17503_7_gram1462_left.bind (run row17503Orientation.signs 4 0x91a4918343818031) = box17503_7_gram1463_run0 :=
  box17503_7_gram1463_run0_eq

private def box17503_7_gram1463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1463_run0 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1463_left : Option (Grid 11) := box17503_7_gram1463_leftRows.map Grid.ofRows
private theorem box17503_7_gram1463_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1463_run0 0 0 1 10 (184985290096838) false = box17503_7_gram1463_left := by decide +kernel

private def box17503_7_gram1463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1463_run0 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1463_right : Option (Grid 11) := box17503_7_gram1463_rightRows.map Grid.ofRows
private theorem box17503_7_gram1463_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1463_run0 0 0 1 10 (184985290096838) true = box17503_7_gram1463_right := by decide +kernel

private def box17503_7_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1463_left.bind (run row17503Orientation.signs 6 0xa9419184918384a19381a371))).map Grid.toRows)
private def box17503_7_gram1464_run0 : Option (Grid 11) := box17503_7_gram1464_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1464_run0_eq : (box17503_7_gram1463_left.bind (run row17503Orientation.signs 6 0xa9419184918384a19381a371)) = box17503_7_gram1464_run0 := by decide +kernel

private theorem box17503_7_gram1464_run : box17503_7_gram1463_left.bind (run row17503Orientation.signs 6 0xa9419184918384a19381a371) = box17503_7_gram1464_run0 :=
  box17503_7_gram1464_run0_eq

private def box17503_7_gram1464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1464_run0 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1464_left : Option (Grid 11) := box17503_7_gram1464_leftRows.map Grid.ofRows
private theorem box17503_7_gram1464_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1464_run0 0 0 8 10 (-7586189036171) false = box17503_7_gram1464_left := by decide +kernel

private def box17503_7_gram1464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1464_run0 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1464_right : Option (Grid 11) := box17503_7_gram1464_rightRows.map Grid.ofRows
private theorem box17503_7_gram1464_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1464_run0 0 0 8 10 (-7586189036171) true = box17503_7_gram1464_right := by decide +kernel

private def box17503_7_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1464_left.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a1903193a851a8a285))).map Grid.toRows)
private def box17503_7_gram1465_run0 : Option (Grid 11) := box17503_7_gram1465_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1465_run0_eq : (box17503_7_gram1464_left.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a1903193a851a8a285)) = box17503_7_gram1465_run0 := by decide +kernel

private def box17503_7_gram1465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1465_run0.bind (run row17503Orientation.signs 3 0xa25151a454a1))).map Grid.toRows)
private def box17503_7_gram1465_run8 : Option (Grid 11) := box17503_7_gram1465_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1465_run8_eq : (box17503_7_gram1465_run0.bind (run row17503Orientation.signs 3 0xa25151a454a1)) = box17503_7_gram1465_run8 := by decide +kernel

private theorem box17503_7_gram1465_run : box17503_7_gram1464_left.bind (run row17503Orientation.signs 11 0xa25151a454a151a454a151a454a1903193a851a8a285) = box17503_7_gram1465_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa25151a454a151a454a151a454a1903193a851a8a285 box17503_7_gram1465_run0_eq (box17503_7_gram1465_run8_eq)

private def box17503_7_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1465_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1465_left : Option (Grid 11) := box17503_7_gram1465_leftRows.map Grid.ofRows
private theorem box17503_7_gram1465_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1465_run8 0 0 1 8 (160817496562848) false = box17503_7_gram1465_left := by decide +kernel

private def box17503_7_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1465_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1465_right : Option (Grid 11) := box17503_7_gram1465_rightRows.map Grid.ofRows
private theorem box17503_7_gram1465_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1465_run8 0 0 1 8 (160817496562848) true = box17503_7_gram1465_right := by decide +kernel

private def box17503_7_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1465_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928595434381408182a053a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_7_gram1466_run0 : Option (Grid 11) := box17503_7_gram1466_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1466_run0_eq : (box17503_7_gram1465_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928595434381408182a053a850a8a94384a1a3814381a08150818031)) = box17503_7_gram1466_run0 := by decide +kernel

private def box17503_7_gram1466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1466_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928595434381408182a053a8))).map Grid.toRows)
private def box17503_7_gram1466_run8 : Option (Grid 11) := box17503_7_gram1466_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1466_run8_eq : (box17503_7_gram1466_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a285928595434381408182a053a8)) = box17503_7_gram1466_run8 := by decide +kernel

private def box17503_7_gram1466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1466_run8.bind (run row17503Orientation.signs 3 0x431040989052))).map Grid.toRows)
private def box17503_7_gram1466_run16 : Option (Grid 11) := box17503_7_gram1466_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1466_run16_eq : (box17503_7_gram1466_run8.bind (run row17503Orientation.signs 3 0x431040989052)) = box17503_7_gram1466_run16 := by decide +kernel

private theorem box17503_7_gram1466_run : box17503_7_gram1465_left.bind (run row17503Orientation.signs 19 0x43104098905292a8a285928595434381408182a053a850a8a94384a1a3814381a08150818031) = box17503_7_gram1466_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x43104098905292a8a285928595434381408182a053a850a8a94384a1a3814381a08150818031 box17503_7_gram1466_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x43104098905292a8a285928595434381408182a053a8 box17503_7_gram1466_run8_eq (box17503_7_gram1466_run16_eq))

def box17503_7_gram1466 : Tree 11 := .close 19 0x43104098905292a8a285928595434381408182a053a850a8a94384a1a3814381a08150818031
private theorem box17503_7_gram1466_checked : box17503_7_gram1466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1465_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1466_run (by decide +kernel)

private def box17503_7_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1465_right.bind (run row17503Orientation.signs 8 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0928551a4a293954354a182a093a853a891a851a890a8a943a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1467_run0 : Option (Grid 11) := box17503_7_gram1467_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1467_run0_eq : (box17503_7_gram1465_right.bind (run row17503Orientation.signs 8 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0928551a4a293954354a182a093a853a891a851a890a8a943a3814381a0818031)) = box17503_7_gram1467_run0 := by decide +kernel

private def box17503_7_gram1467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1467_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0928551a4a293954354a182a093a853a8))).map Grid.toRows)
private def box17503_7_gram1467_run8 : Option (Grid 11) := box17503_7_gram1467_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1467_run8_eq : (box17503_7_gram1467_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0928551a4a293954354a182a093a853a8)) = box17503_7_gram1467_run8 := by decide +kernel

private def box17503_7_gram1467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1467_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0))).map Grid.toRows)
private def box17503_7_gram1467_run16 : Option (Grid 11) := box17503_7_gram1467_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1467_run16_eq : (box17503_7_gram1467_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0)) = box17503_7_gram1467_run16 := by decide +kernel

private def box17503_7_gram1467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1467_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a490525081a94195415031a98091809130))).map Grid.toRows)
private def box17503_7_gram1467_run24 : Option (Grid 11) := box17503_7_gram1467_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1467_run24_eq : (box17503_7_gram1467_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a490525081a94195415031a98091809130)) = box17503_7_gram1467_run24 := by decide +kernel

private def box17503_7_gram1467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1467_run24.bind (run row17503Orientation.signs 4 0x931093a890a891a4))).map Grid.toRows)
private def box17503_7_gram1467_run32 : Option (Grid 11) := box17503_7_gram1467_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1467_run32_eq : (box17503_7_gram1467_run24.bind (run row17503Orientation.signs 4 0x931093a890a891a4)) = box17503_7_gram1467_run32 := by decide +kernel

private theorem box17503_7_gram1467_run : box17503_7_gram1465_right.bind (run row17503Orientation.signs 36 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0928551a4a293954354a182a093a853a891a851a890a8a943a3814381a0818031) = box17503_7_gram1467_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0928551a4a293954354a182a093a853a891a851a890a8a943a3814381a0818031 box17503_7_gram1467_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0928551a4a293954354a182a093a853a8 box17503_7_gram1467_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0 box17503_7_gram1467_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x931093a890a891a490525081a94195415031a98091809130 box17503_7_gram1467_run24_eq (box17503_7_gram1467_run32_eq))))

def box17503_7_gram1467 : Tree 11 := .close 36 0x931093a890a891a490525081a94195415031a98091809130928551a49543905254a15081503182a0928551a4a293954354a182a093a853a891a851a890a8a943a3814381a0818031
private theorem box17503_7_gram1467_checked : box17503_7_gram1467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1465_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1467_run (by decide +kernel)

def box17503_7_gram1465 : Tree 11 := .split 11 0xa25151a454a151a454a151a454a1903193a851a8a285 1 8 (160817496562848) box17503_7_gram1466 box17503_7_gram1467
private theorem box17503_7_gram1465_checked : box17503_7_gram1465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1464_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1465_run box17503_7_gram1465_left_eq box17503_7_gram1465_right_eq box17503_7_gram1466_checked box17503_7_gram1467_checked

private def box17503_7_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1464_right.bind (run row17503Orientation.signs 8 0x93a8a251213051a4325454a1425151a454a151a454a1903195a853a851a842a5a285))).map Grid.toRows)
private def box17503_7_gram1468_run0 : Option (Grid 11) := box17503_7_gram1468_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1468_run0_eq : (box17503_7_gram1464_right.bind (run row17503Orientation.signs 8 0x93a8a251213051a4325454a1425151a454a151a454a1903195a853a851a842a5a285)) = box17503_7_gram1468_run0 := by decide +kernel

private def box17503_7_gram1468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1468_run0.bind (run row17503Orientation.signs 8 0x93a8a251213051a4325454a1425151a454a1))).map Grid.toRows)
private def box17503_7_gram1468_run8 : Option (Grid 11) := box17503_7_gram1468_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1468_run8_eq : (box17503_7_gram1468_run0.bind (run row17503Orientation.signs 8 0x93a8a251213051a4325454a1425151a454a1)) = box17503_7_gram1468_run8 := by decide +kernel

private def box17503_7_gram1468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1468_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_7_gram1468_run16 : Option (Grid 11) := box17503_7_gram1468_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1468_run16_eq : (box17503_7_gram1468_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_7_gram1468_run16 := by decide +kernel

private theorem box17503_7_gram1468_run : box17503_7_gram1464_right.bind (run row17503Orientation.signs 17 0x93a8a251213051a4325454a1425151a454a151a454a1903195a853a851a842a5a285) = box17503_7_gram1468_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a251213051a4325454a1425151a454a151a454a1903195a853a851a842a5a285 box17503_7_gram1468_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a251213051a4325454a1425151a454a1 box17503_7_gram1468_run8_eq (box17503_7_gram1468_run16_eq))

private def box17503_7_gram1468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1468_run16 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1468_left : Option (Grid 11) := box17503_7_gram1468_leftRows.map Grid.ofRows
private theorem box17503_7_gram1468_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1468_run16 0 0 1 8 (160817496562848) false = box17503_7_gram1468_left := by decide +kernel

private def box17503_7_gram1468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1468_run16 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1468_right : Option (Grid 11) := box17503_7_gram1468_rightRows.map Grid.ofRows
private theorem box17503_7_gram1468_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1468_run16 0 0 1 8 (160817496562848) true = box17503_7_gram1468_right := by decide +kernel

private def box17503_7_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1468_left.bind (run row17503Orientation.signs 8 0xa84084104098905295814051923132a0215093a891a851a850a83254a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_7_gram1469_run0 : Option (Grid 11) := box17503_7_gram1469_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1469_run0_eq : (box17503_7_gram1468_left.bind (run row17503Orientation.signs 8 0xa84084104098905295814051923132a0215093a891a851a850a83254a94384a1a3814381a08150818031)) = box17503_7_gram1469_run0 := by decide +kernel

private def box17503_7_gram1469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1469_run0.bind (run row17503Orientation.signs 8 0xa84084104098905295814051923132a0215093a891a851a850a8))).map Grid.toRows)
private def box17503_7_gram1469_run8 : Option (Grid 11) := box17503_7_gram1469_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1469_run8_eq : (box17503_7_gram1469_run0.bind (run row17503Orientation.signs 8 0xa84084104098905295814051923132a0215093a891a851a850a8)) = box17503_7_gram1469_run8 := by decide +kernel

private def box17503_7_gram1469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1469_run8.bind (run row17503Orientation.signs 5 0xa8408410409890529581))).map Grid.toRows)
private def box17503_7_gram1469_run16 : Option (Grid 11) := box17503_7_gram1469_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1469_run16_eq : (box17503_7_gram1469_run8.bind (run row17503Orientation.signs 5 0xa8408410409890529581)) = box17503_7_gram1469_run16 := by decide +kernel

private theorem box17503_7_gram1469_run : box17503_7_gram1468_left.bind (run row17503Orientation.signs 21 0xa84084104098905295814051923132a0215093a891a851a850a83254a94384a1a3814381a08150818031) = box17503_7_gram1469_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa84084104098905295814051923132a0215093a891a851a850a83254a94384a1a3814381a08150818031 box17503_7_gram1469_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa84084104098905295814051923132a0215093a891a851a850a8 box17503_7_gram1469_run8_eq (box17503_7_gram1469_run16_eq))

def box17503_7_gram1469 : Tree 11 := .close 21 0xa84084104098905295814051923132a0215093a891a851a850a83254a94384a1a3814381a08150818031
private theorem box17503_7_gram1469_checked : box17503_7_gram1469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1468_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1469_run (by decide +kernel)

private def box17503_7_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1468_right.bind (run row17503Orientation.signs 8 0x905295819231215093a891a890a850a8a943a3814381a08150818031))).map Grid.toRows)
private def box17503_7_gram1470_run0 : Option (Grid 11) := box17503_7_gram1470_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1470_run0_eq : (box17503_7_gram1468_right.bind (run row17503Orientation.signs 8 0x905295819231215093a891a890a850a8a943a3814381a08150818031)) = box17503_7_gram1470_run0 := by decide +kernel

private def box17503_7_gram1470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1470_run0.bind (run row17503Orientation.signs 6 0x905295819231215093a891a8))).map Grid.toRows)
private def box17503_7_gram1470_run8 : Option (Grid 11) := box17503_7_gram1470_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1470_run8_eq : (box17503_7_gram1470_run0.bind (run row17503Orientation.signs 6 0x905295819231215093a891a8)) = box17503_7_gram1470_run8 := by decide +kernel

private theorem box17503_7_gram1470_run : box17503_7_gram1468_right.bind (run row17503Orientation.signs 14 0x905295819231215093a891a890a850a8a943a3814381a08150818031) = box17503_7_gram1470_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905295819231215093a891a890a850a8a943a3814381a08150818031 box17503_7_gram1470_run0_eq (box17503_7_gram1470_run8_eq)

def box17503_7_gram1470 : Tree 11 := .close 14 0x905295819231215093a891a890a850a8a943a3814381a08150818031
private theorem box17503_7_gram1470_checked : box17503_7_gram1470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1468_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1470_run (by decide +kernel)

def box17503_7_gram1468 : Tree 11 := .split 17 0x93a8a251213051a4325454a1425151a454a151a454a1903195a853a851a842a5a285 1 8 (160817496562848) box17503_7_gram1469 box17503_7_gram1470
private theorem box17503_7_gram1468_checked : box17503_7_gram1468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1464_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1468_run box17503_7_gram1468_left_eq box17503_7_gram1468_right_eq box17503_7_gram1469_checked box17503_7_gram1470_checked

def box17503_7_gram1464 : Tree 11 := .split 6 0xa9419184918384a19381a371 8 10 (-7586189036171) box17503_7_gram1465 box17503_7_gram1468
private theorem box17503_7_gram1464_checked : box17503_7_gram1464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1463_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1464_run box17503_7_gram1464_left_eq box17503_7_gram1464_right_eq box17503_7_gram1465_checked box17503_7_gram1468_checked

private def box17503_7_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1463_right.bind (run row17503Orientation.signs 8 0x51a454a151a4518354a1538151a454a1a941903191a451a491839381a941a341a041))).map Grid.toRows)
private def box17503_7_gram1471_run0 : Option (Grid 11) := box17503_7_gram1471_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1471_run0_eq : (box17503_7_gram1463_right.bind (run row17503Orientation.signs 8 0x51a454a151a4518354a1538151a454a1a941903191a451a491839381a941a341a041)) = box17503_7_gram1471_run0 := by decide +kernel

private def box17503_7_gram1471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1471_run0.bind (run row17503Orientation.signs 8 0x51a454a151a4518354a1538151a454a1a941))).map Grid.toRows)
private def box17503_7_gram1471_run8 : Option (Grid 11) := box17503_7_gram1471_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1471_run8_eq : (box17503_7_gram1471_run0.bind (run row17503Orientation.signs 8 0x51a454a151a4518354a1538151a454a1a941)) = box17503_7_gram1471_run8 := by decide +kernel

private def box17503_7_gram1471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1471_run8.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_7_gram1471_run16 : Option (Grid 11) := box17503_7_gram1471_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1471_run16_eq : (box17503_7_gram1471_run8.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_7_gram1471_run16 := by decide +kernel

private theorem box17503_7_gram1471_run : box17503_7_gram1463_right.bind (run row17503Orientation.signs 17 0x51a454a151a4518354a1538151a454a1a941903191a451a491839381a941a341a041) = box17503_7_gram1471_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x51a454a151a4518354a1538151a454a1a941903191a451a491839381a941a341a041 box17503_7_gram1471_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x51a454a151a4518354a1538151a454a1a941 box17503_7_gram1471_run8_eq (box17503_7_gram1471_run16_eq))

private def box17503_7_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1471_run16 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1471_left : Option (Grid 11) := box17503_7_gram1471_leftRows.map Grid.ofRows
private theorem box17503_7_gram1471_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1471_run16 0 0 8 10 (-7586189036171) false = box17503_7_gram1471_left := by decide +kernel

private def box17503_7_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1471_run16 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1471_right : Option (Grid 11) := box17503_7_gram1471_rightRows.map Grid.ofRows
private theorem box17503_7_gram1471_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1471_run16 0 0 8 10 (-7586189036171) true = box17503_7_gram1471_right := by decide +kernel

private def box17503_7_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1471_left.bind (run row17503Orientation.signs 8 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a2514251214042514051a3415031214051a454a150814351425151a454a193a853a851a8a285a083))).map Grid.toRows)
private def box17503_7_gram1472_run0 : Option (Grid 11) := box17503_7_gram1472_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1472_run0_eq : (box17503_7_gram1471_left.bind (run row17503Orientation.signs 8 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a2514251214042514051a3415031214051a454a150814351425151a454a193a853a851a8a285a083)) = box17503_7_gram1472_run0 := by decide +kernel

private def box17503_7_gram1472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1472_run0.bind (run row17503Orientation.signs 8 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a2514251214042514051a3415031214051a454a150814351))).map Grid.toRows)
private def box17503_7_gram1472_run8 : Option (Grid 11) := box17503_7_gram1472_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1472_run8_eq : (box17503_7_gram1472_run0.bind (run row17503Orientation.signs 8 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a2514251214042514051a3415031214051a454a150814351)) = box17503_7_gram1472_run8 := by decide +kernel

private def box17503_7_gram1472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1472_run8.bind (run row17503Orientation.signs 8 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a251425121404251))).map Grid.toRows)
private def box17503_7_gram1472_run16 : Option (Grid 11) := box17503_7_gram1472_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1472_run16_eq : (box17503_7_gram1472_run8.bind (run row17503Orientation.signs 8 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a251425121404251)) = box17503_7_gram1472_run16 := by decide +kernel

private def box17503_7_gram1472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1472_run16.bind (run row17503Orientation.signs 8 0x93a884a591a451a492a3a94354a1a341503182a02140321093a8))).map Grid.toRows)
private def box17503_7_gram1472_run24 : Option (Grid 11) := box17503_7_gram1472_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1472_run24_eq : (box17503_7_gram1472_run16.bind (run row17503Orientation.signs 8 0x93a884a591a451a492a3a94354a1a341503182a02140321093a8)) = box17503_7_gram1472_run24 := by decide +kernel

private def box17503_7_gram1472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1472_run24.bind (run row17503Orientation.signs 5 0x93a884a591a451a492a3))).map Grid.toRows)
private def box17503_7_gram1472_run32 : Option (Grid 11) := box17503_7_gram1472_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1472_run32_eq : (box17503_7_gram1472_run24.bind (run row17503Orientation.signs 5 0x93a884a591a451a492a3)) = box17503_7_gram1472_run32 := by decide +kernel

private theorem box17503_7_gram1472_run : box17503_7_gram1471_left.bind (run row17503Orientation.signs 37 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a2514251214042514051a3415031214051a454a150814351425151a454a193a853a851a8a285a083) = box17503_7_gram1472_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a2514251214042514051a3415031214051a454a150814351425151a454a193a853a851a8a285a083 box17503_7_gram1472_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a2514251214042514051a3415031214051a454a150814351 box17503_7_gram1472_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a251425121404251 box17503_7_gram1472_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x93a884a591a451a492a3a94354a1a341503182a02140321093a8 box17503_7_gram1472_run24_eq (box17503_7_gram1472_run32_eq))))

private def box17503_7_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1472_run32 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1472_left : Option (Grid 11) := box17503_7_gram1472_leftRows.map Grid.ofRows
private theorem box17503_7_gram1472_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1472_run32 0 0 1 8 (160817496562848) false = box17503_7_gram1472_left := by decide +kernel

private def box17503_7_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1472_run32 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1472_right : Option (Grid 11) := box17503_7_gram1472_rightRows.map Grid.ofRows
private theorem box17503_7_gram1472_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1472_run32 0 0 1 8 (160817496562848) true = box17503_7_gram1472_right := by decide +kernel

private def box17503_7_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1472_left.bind (run row17503Orientation.signs 8 0x312021a5329492a3a293a2514251215093a851a842a3a293a943a381438150818031))).map Grid.toRows)
private def box17503_7_gram1473_run0 : Option (Grid 11) := box17503_7_gram1473_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1473_run0_eq : (box17503_7_gram1472_left.bind (run row17503Orientation.signs 8 0x312021a5329492a3a293a2514251215093a851a842a3a293a943a381438150818031)) = box17503_7_gram1473_run0 := by decide +kernel

private def box17503_7_gram1473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1473_run0.bind (run row17503Orientation.signs 8 0x312021a5329492a3a293a2514251215093a8))).map Grid.toRows)
private def box17503_7_gram1473_run8 : Option (Grid 11) := box17503_7_gram1473_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1473_run8_eq : (box17503_7_gram1473_run0.bind (run row17503Orientation.signs 8 0x312021a5329492a3a293a2514251215093a8)) = box17503_7_gram1473_run8 := by decide +kernel

private def box17503_7_gram1473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1473_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_7_gram1473_run16 : Option (Grid 11) := box17503_7_gram1473_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1473_run16_eq : (box17503_7_gram1473_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_7_gram1473_run16 := by decide +kernel

private theorem box17503_7_gram1473_run : box17503_7_gram1472_left.bind (run row17503Orientation.signs 17 0x312021a5329492a3a293a2514251215093a851a842a3a293a943a381438150818031) = box17503_7_gram1473_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312021a5329492a3a293a2514251215093a851a842a3a293a943a381438150818031 box17503_7_gram1473_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a5329492a3a293a2514251215093a8 box17503_7_gram1473_run8_eq (box17503_7_gram1473_run16_eq))

def box17503_7_gram1473 : Tree 11 := .close 17 0x312021a5329492a3a293a2514251215093a851a842a3a293a943a381438150818031
private theorem box17503_7_gram1473_checked : box17503_7_gram1473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1472_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1473_run (by decide +kernel)

private def box17503_7_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1472_right.bind (run row17503Orientation.signs 8 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285a18591a4a15495a3a2935183a083a94390529581a38153814381508180313210))).map Grid.toRows)
private def box17503_7_gram1474_run0 : Option (Grid 11) := box17503_7_gram1474_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1474_run0_eq : (box17503_7_gram1472_right.bind (run row17503Orientation.signs 8 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285a18591a4a15495a3a2935183a083a94390529581a38153814381508180313210)) = box17503_7_gram1474_run0 := by decide +kernel

private def box17503_7_gram1474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1474_run0.bind (run row17503Orientation.signs 8 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285a18591a4a15495a3a2935183a083a943))).map Grid.toRows)
private def box17503_7_gram1474_run8 : Option (Grid 11) := box17503_7_gram1474_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1474_run8_eq : (box17503_7_gram1474_run0.bind (run row17503Orientation.signs 8 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285a18591a4a15495a3a2935183a083a943)) = box17503_7_gram1474_run8 := by decide +kernel

private def box17503_7_gram1474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1474_run8.bind (run row17503Orientation.signs 8 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285))).map Grid.toRows)
private def box17503_7_gram1474_run16 : Option (Grid 11) := box17503_7_gram1474_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1474_run16_eq : (box17503_7_gram1474_run8.bind (run row17503Orientation.signs 8 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285)) = box17503_7_gram1474_run16 := by decide +kernel

private def box17503_7_gram1474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1474_run16.bind (run row17503Orientation.signs 8 0x9432329143819251425184903290215091309520))).map Grid.toRows)
private def box17503_7_gram1474_run24 : Option (Grid 11) := box17503_7_gram1474_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1474_run24_eq : (box17503_7_gram1474_run16.bind (run row17503Orientation.signs 8 0x9432329143819251425184903290215091309520)) = box17503_7_gram1474_run24 := by decide +kernel

private def box17503_7_gram1474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1474_run24.bind (run row17503Orientation.signs 2 0x94323291))).map Grid.toRows)
private def box17503_7_gram1474_run32 : Option (Grid 11) := box17503_7_gram1474_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1474_run32_eq : (box17503_7_gram1474_run24.bind (run row17503Orientation.signs 2 0x94323291)) = box17503_7_gram1474_run32 := by decide +kernel

private theorem box17503_7_gram1474_run : box17503_7_gram1472_right.bind (run row17503Orientation.signs 34 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285a18591a4a15495a3a2935183a083a94390529581a38153814381508180313210) = box17503_7_gram1474_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285a18591a4a15495a3a2935183a083a94390529581a38153814381508180313210 box17503_7_gram1474_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285a18591a4a15495a3a2935183a083a943 box17503_7_gram1474_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285 box17503_7_gram1474_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9432329143819251425184903290215091309520 box17503_7_gram1474_run24_eq (box17503_7_gram1474_run32_eq))))

def box17503_7_gram1474 : Tree 11 := .close 34 0x943232914381925142518490329021509130952093a851a890a842a532a521a5a3859285a18591a4a15495a3a2935183a083a94390529581a38153814381508180313210
private theorem box17503_7_gram1474_checked : box17503_7_gram1474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1472_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1474_run (by decide +kernel)

def box17503_7_gram1472 : Tree 11 := .split 37 0x93a884a591a451a492a3a94354a1a341503182a02140321093a851a4a94354a14351a2514251214042514051a3415031214051a454a150814351425151a454a193a853a851a8a285a083 1 8 (160817496562848) box17503_7_gram1473 box17503_7_gram1474
private theorem box17503_7_gram1472_checked : box17503_7_gram1472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1471_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1472_run box17503_7_gram1472_left_eq box17503_7_gram1472_right_eq box17503_7_gram1473_checked box17503_7_gram1474_checked

private def box17503_7_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1471_right.bind (run row17503Orientation.signs 8 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a1a0515031a31093a853a851a842a5a285a0835081))).map Grid.toRows)
private def box17503_7_gram1475_run0 : Option (Grid 11) := box17503_7_gram1475_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1475_run0_eq : (box17503_7_gram1471_right.bind (run row17503Orientation.signs 8 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a1a0515031a31093a853a851a842a5a285a0835081)) = box17503_7_gram1475_run0 := by decide +kernel

private def box17503_7_gram1475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1475_run0.bind (run row17503Orientation.signs 8 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a1a0515031))).map Grid.toRows)
private def box17503_7_gram1475_run8 : Option (Grid 11) := box17503_7_gram1475_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1475_run8_eq : (box17503_7_gram1475_run0.bind (run row17503Orientation.signs 8 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a1a0515031)) = box17503_7_gram1475_run8 := by decide +kernel

private def box17503_7_gram1475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1475_run8.bind (run row17503Orientation.signs 8 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a310))).map Grid.toRows)
private def box17503_7_gram1475_run16 : Option (Grid 11) := box17503_7_gram1475_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1475_run16_eq : (box17503_7_gram1475_run8.bind (run row17503Orientation.signs 8 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a310)) = box17503_7_gram1475_run16 := by decide +kernel

private def box17503_7_gram1475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1475_run16.bind (run row17503Orientation.signs 7 0x312021a551a43294a15492a3a293))).map Grid.toRows)
private def box17503_7_gram1475_run24 : Option (Grid 11) := box17503_7_gram1475_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1475_run24_eq : (box17503_7_gram1475_run16.bind (run row17503Orientation.signs 7 0x312021a551a43294a15492a3a293)) = box17503_7_gram1475_run24 := by decide +kernel

private theorem box17503_7_gram1475_run : box17503_7_gram1471_right.bind (run row17503Orientation.signs 31 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a1a0515031a31093a853a851a842a5a285a0835081) = box17503_7_gram1475_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a1a0515031a31093a853a851a842a5a285a0835081 box17503_7_gram1475_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a1a0515031 box17503_7_gram1475_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a310 box17503_7_gram1475_run16_eq (box17503_7_gram1475_run24_eq)))

def box17503_7_gram1475 : Tree 11 := .close 31 0x312021a551a43294a15492a3a293a94354a14351a251425132512150a31093a851a851a4a154a94354a1a0515031a31093a853a851a842a5a285a0835081
private theorem box17503_7_gram1475_checked : box17503_7_gram1475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1471_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1475_run (by decide +kernel)

def box17503_7_gram1471 : Tree 11 := .split 17 0x51a454a151a4518354a1538151a454a1a941903191a451a491839381a941a341a041 8 10 (-7586189036171) box17503_7_gram1472 box17503_7_gram1475
private theorem box17503_7_gram1471_checked : box17503_7_gram1471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1463_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1471_run box17503_7_gram1471_left_eq box17503_7_gram1471_right_eq box17503_7_gram1472_checked box17503_7_gram1475_checked

def box17503_7_gram1463 : Tree 11 := .split 4 0x91a4918343818031 1 10 (184985290096838) box17503_7_gram1464 box17503_7_gram1471
private theorem box17503_7_gram1463_checked : box17503_7_gram1463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1462_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1463_run box17503_7_gram1463_left_eq box17503_7_gram1463_right_eq box17503_7_gram1464_checked box17503_7_gram1471_checked

private def box17503_7_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1462_right.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a15454a151a4a154518354a1538151a454a151a454a151a8))).map Grid.toRows)
private def box17503_7_gram1476_run0 : Option (Grid 11) := box17503_7_gram1476_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1476_run0_eq : (box17503_7_gram1462_right.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a15454a151a4a154518354a1538151a454a151a454a151a8)) = box17503_7_gram1476_run0 := by decide +kernel

private def box17503_7_gram1476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1476_run0.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a15454a151a4a154))).map Grid.toRows)
private def box17503_7_gram1476_run8 : Option (Grid 11) := box17503_7_gram1476_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1476_run8_eq : (box17503_7_gram1476_run0.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a15454a151a4a154)) = box17503_7_gram1476_run8 := by decide +kernel

private def box17503_7_gram1476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1476_run8.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154))).map Grid.toRows)
private def box17503_7_gram1476_run16 : Option (Grid 11) := box17503_7_gram1476_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1476_run16_eq : (box17503_7_gram1476_run8.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154)) = box17503_7_gram1476_run16 := by decide +kernel

private def box17503_7_gram1476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1476_run16.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1))).map Grid.toRows)
private def box17503_7_gram1476_run24 : Option (Grid 11) := box17503_7_gram1476_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1476_run24_eq : (box17503_7_gram1476_run16.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1)) = box17503_7_gram1476_run24 := by decide +kernel

private def box17503_7_gram1476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1476_run24.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4))).map Grid.toRows)
private def box17503_7_gram1476_run32 : Option (Grid 11) := box17503_7_gram1476_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1476_run32_eq : (box17503_7_gram1476_run24.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4)) = box17503_7_gram1476_run32 := by decide +kernel

private def box17503_7_gram1476_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1476_run32.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a1545183))).map Grid.toRows)
private def box17503_7_gram1476_run40 : Option (Grid 11) := box17503_7_gram1476_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1476_run40_eq : (box17503_7_gram1476_run32.bind (run row17503Orientation.signs 8 0x51a4a154518354a1538151a4a1545183)) = box17503_7_gram1476_run40 := by decide +kernel

private theorem box17503_7_gram1476_run : box17503_7_gram1462_right.bind (run row17503Orientation.signs 48 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a15454a151a4a154518354a1538151a454a151a454a151a8) = box17503_7_gram1476_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a15454a151a4a154518354a1538151a454a151a454a151a8 box17503_7_gram1476_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a15454a151a4a154 box17503_7_gram1476_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154 box17503_7_gram1476_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1 box17503_7_gram1476_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4 box17503_7_gram1476_run32_eq (box17503_7_gram1476_run40_eq)))))

private def box17503_7_gram1476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1476_run40 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1476_left : Option (Grid 11) := box17503_7_gram1476_leftRows.map Grid.ofRows
private theorem box17503_7_gram1476_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1476_run40 0 0 8 10 (-7586189036171) false = box17503_7_gram1476_left := by decide +kernel

private def box17503_7_gram1476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1476_run40 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1476_right : Option (Grid 11) := box17503_7_gram1476_rightRows.map Grid.ofRows
private theorem box17503_7_gram1476_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1476_run40 0 0 8 10 (-7586189036171) true = box17503_7_gram1476_right := by decide +kernel

private def box17503_7_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1476_left.bind (run row17503Orientation.signs 8 0xa18551a4a15454a151a851a4a15454a151a851a4a154518354a15381))).map Grid.toRows)
private def box17503_7_gram1477_run0 : Option (Grid 11) := box17503_7_gram1477_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1477_run0_eq : (box17503_7_gram1476_left.bind (run row17503Orientation.signs 8 0xa18551a4a15454a151a851a4a15454a151a851a4a154518354a15381)) = box17503_7_gram1477_run0 := by decide +kernel

private def box17503_7_gram1477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1477_run0.bind (run row17503Orientation.signs 6 0xa18551a4a15454a151a851a4))).map Grid.toRows)
private def box17503_7_gram1477_run8 : Option (Grid 11) := box17503_7_gram1477_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1477_run8_eq : (box17503_7_gram1477_run0.bind (run row17503Orientation.signs 6 0xa18551a4a15454a151a851a4)) = box17503_7_gram1477_run8 := by decide +kernel

private theorem box17503_7_gram1477_run : box17503_7_gram1476_left.bind (run row17503Orientation.signs 14 0xa18551a4a15454a151a851a4a15454a151a851a4a154518354a15381) = box17503_7_gram1477_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa18551a4a15454a151a851a4a15454a151a851a4a154518354a15381 box17503_7_gram1477_run0_eq (box17503_7_gram1477_run8_eq)

def box17503_7_gram1477 : Tree 11 := .close 14 0xa18551a4a15454a151a851a4a15454a151a851a4a154518354a15381
private theorem box17503_7_gram1477_checked : box17503_7_gram1477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1476_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1477_run (by decide +kernel)

private def box17503_7_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1476_right.bind (run row17503Orientation.signs 3 0xa15451a8a185))).map Grid.toRows)
private def box17503_7_gram1478_run0 : Option (Grid 11) := box17503_7_gram1478_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1478_run0_eq : (box17503_7_gram1476_right.bind (run row17503Orientation.signs 3 0xa15451a8a185)) = box17503_7_gram1478_run0 := by decide +kernel

private theorem box17503_7_gram1478_run : box17503_7_gram1476_right.bind (run row17503Orientation.signs 3 0xa15451a8a185) = box17503_7_gram1478_run0 :=
  box17503_7_gram1478_run0_eq

def box17503_7_gram1478 : Tree 11 := .close 3 0xa15451a8a185
private theorem box17503_7_gram1478_checked : box17503_7_gram1478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1476_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1478_run (by decide +kernel)

def box17503_7_gram1476 : Tree 11 := .split 48 0x51a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a154518354a1538151a4a15454a151a4a154518354a1538151a454a151a454a151a8 8 10 (-7586189036171) box17503_7_gram1477 box17503_7_gram1478
private theorem box17503_7_gram1476_checked : box17503_7_gram1476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1462_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1476_run box17503_7_gram1476_left_eq box17503_7_gram1476_right_eq box17503_7_gram1477_checked box17503_7_gram1478_checked

def box17503_7_gram1462 : Tree 11 := .split 8 0x51a484a554a151a454a151a4518353a8 1 8 (173097215861337) box17503_7_gram1463 box17503_7_gram1476
private theorem box17503_7_gram1462_checked : box17503_7_gram1462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1442_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1462_run box17503_7_gram1462_left_eq box17503_7_gram1462_right_eq box17503_7_gram1463_checked box17503_7_gram1476_checked

def box17503_7_gram1442 : Tree 11 := .split 1 0xa041 8 10 (-20257553397647) box17503_7_gram1443 box17503_7_gram1462
theorem box17503_7_gram1442_checked : box17503_7_gram1442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1378_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1442_run box17503_7_gram1442_left_eq box17503_7_gram1442_right_eq box17503_7_gram1443_checked box17503_7_gram1462_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
