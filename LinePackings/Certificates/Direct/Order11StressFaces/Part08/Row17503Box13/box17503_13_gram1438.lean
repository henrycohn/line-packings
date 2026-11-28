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
private theorem box17503_13_gram1438_run : box17503_13_gram1424_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1424_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1424_right

private def box17503_13_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1424_right 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1438_left : Option (Grid 11) := box17503_13_gram1438_leftRows.map Grid.ofRows
private theorem box17503_13_gram1438_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1424_right 0 0 1 8 (188213684013902) false = box17503_13_gram1438_left := by decide +kernel

private def box17503_13_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1424_right 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1438_right : Option (Grid 11) := box17503_13_gram1438_rightRows.map Grid.ofRows
private theorem box17503_13_gram1438_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1424_right 0 0 1 8 (188213684013902) true = box17503_13_gram1438_right := by decide +kernel

private def box17503_13_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1438_left.bind (run row17503Orientation.signs 8 0x7451954375a154a1a031903153a851a8a381938143818031))).map Grid.toRows)
private def box17503_13_gram1439_run0 : Option (Grid 11) := box17503_13_gram1439_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1439_run0_eq : (box17503_13_gram1438_left.bind (run row17503Orientation.signs 8 0x7451954375a154a1a031903153a851a8a381938143818031)) = box17503_13_gram1439_run0 := by decide +kernel

private def box17503_13_gram1439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1439_run0.bind (run row17503Orientation.signs 4 0x7451954375a154a1))).map Grid.toRows)
private def box17503_13_gram1439_run8 : Option (Grid 11) := box17503_13_gram1439_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1439_run8_eq : (box17503_13_gram1439_run0.bind (run row17503Orientation.signs 4 0x7451954375a154a1)) = box17503_13_gram1439_run8 := by decide +kernel

private theorem box17503_13_gram1439_run : box17503_13_gram1438_left.bind (run row17503Orientation.signs 12 0x7451954375a154a1a031903153a851a8a381938143818031) = box17503_13_gram1439_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x7451954375a154a1a031903153a851a8a381938143818031 box17503_13_gram1439_run0_eq (box17503_13_gram1439_run8_eq)

private def box17503_13_gram1439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1439_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1439_left : Option (Grid 11) := box17503_13_gram1439_leftRows.map Grid.ofRows
private theorem box17503_13_gram1439_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1439_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1439_left := by decide +kernel

private def box17503_13_gram1439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1439_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1439_right : Option (Grid 11) := box17503_13_gram1439_rightRows.map Grid.ofRows
private theorem box17503_13_gram1439_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1439_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1439_right := by decide +kernel

private def box17503_13_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1439_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94375a14381a25151a887a384a174a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1440_run0 : Option (Grid 11) := box17503_13_gram1440_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1440_run0_eq : (box17503_13_gram1439_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94375a14381a25151a887a384a174a1a381a081a941)) = box17503_13_gram1440_run0 := by decide +kernel

private def box17503_13_gram1440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1440_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94375a14381))).map Grid.toRows)
private def box17503_13_gram1440_run8 : Option (Grid 11) := box17503_13_gram1440_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1440_run8_eq : (box17503_13_gram1440_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94375a14381)) = box17503_13_gram1440_run8 := by decide +kernel

private def box17503_13_gram1440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1440_run8.bind (run row17503Orientation.signs 6 0xa25121a093a8a943a25121a0))).map Grid.toRows)
private def box17503_13_gram1440_run16 : Option (Grid 11) := box17503_13_gram1440_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1440_run16_eq : (box17503_13_gram1440_run8.bind (run row17503Orientation.signs 6 0xa25121a093a8a943a25121a0)) = box17503_13_gram1440_run16 := by decide +kernel

private theorem box17503_13_gram1440_run : box17503_13_gram1439_left.bind (run row17503Orientation.signs 22 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94375a14381a25151a887a384a174a1a381a081a941) = box17503_13_gram1440_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94375a14381a25151a887a384a174a1a381a081a941 box17503_13_gram1440_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94375a14381 box17503_13_gram1440_run8_eq (box17503_13_gram1440_run16_eq))

private def box17503_13_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1440_run16 0 0 8 10 (-82646686433209) false).map Grid.toRows)
private def box17503_13_gram1440_left : Option (Grid 11) := box17503_13_gram1440_leftRows.map Grid.ofRows
private theorem box17503_13_gram1440_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1440_run16 0 0 8 10 (-82646686433209) false = box17503_13_gram1440_left := by decide +kernel

private def box17503_13_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1440_run16 0 0 8 10 (-82646686433209) true).map Grid.toRows)
private def box17503_13_gram1440_right : Option (Grid 11) := box17503_13_gram1440_rightRows.map Grid.ofRows
private theorem box17503_13_gram1440_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1440_run16 0 0 8 10 (-82646686433209) true = box17503_13_gram1440_right := by decide +kernel

private def box17503_13_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1440_left.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a891849084a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1441_run0 : Option (Grid 11) := box17503_13_gram1441_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1441_run0_eq : (box17503_13_gram1440_left.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a891849084a94387a184a140a1a381a081a25121a0)) = box17503_13_gram1441_run0 := by decide +kernel

private def box17503_13_gram1441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1441_run0.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a891849084))).map Grid.toRows)
private def box17503_13_gram1441_run8 : Option (Grid 11) := box17503_13_gram1441_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1441_run8_eq : (box17503_13_gram1441_run0.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a891849084)) = box17503_13_gram1441_run8 := by decide +kernel

private def box17503_13_gram1441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1441_run8.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a251))).map Grid.toRows)
private def box17503_13_gram1441_run16 : Option (Grid 11) := box17503_13_gram1441_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1441_run16_eq : (box17503_13_gram1441_run8.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a251)) = box17503_13_gram1441_run16 := by decide +kernel

private def box17503_13_gram1441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1441_run16.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a0))).map Grid.toRows)
private def box17503_13_gram1441_run24 : Option (Grid 11) := box17503_13_gram1441_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1441_run24_eq : (box17503_13_gram1441_run16.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a0)) = box17503_13_gram1441_run24 := by decide +kernel

private def box17503_13_gram1441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1441_run24.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a09180))).map Grid.toRows)
private def box17503_13_gram1441_run32 : Option (Grid 11) := box17503_13_gram1441_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1441_run32_eq : (box17503_13_gram1441_run24.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a09180)) = box17503_13_gram1441_run32 := by decide +kernel

private def box17503_13_gram1441_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1441_run32.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180))).map Grid.toRows)
private def box17503_13_gram1441_run40 : Option (Grid 11) := box17503_13_gram1441_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1441_run40_eq : (box17503_13_gram1441_run32.bind (run row17503Orientation.signs 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180)) = box17503_13_gram1441_run40 := by decide +kernel

private def box17503_13_gram1441_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1441_run40.bind (run row17503Orientation.signs 8 0x321021a43254429393a8927642763210))).map Grid.toRows)
private def box17503_13_gram1441_run48 : Option (Grid 11) := box17503_13_gram1441_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1441_run48_eq : (box17503_13_gram1441_run40.bind (run row17503Orientation.signs 8 0x321021a43254429393a8927642763210)) = box17503_13_gram1441_run48 := by decide +kernel

private theorem box17503_13_gram1441_run : box17503_13_gram1440_left.bind (run row17503Orientation.signs 56 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a891849084a94387a184a140a1a381a081a25121a0) = box17503_13_gram1441_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a891849084a94387a184a140a1a381a081a25121a0 box17503_13_gram1441_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a891849084 box17503_13_gram1441_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a251 box17503_13_gram1441_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a0 box17503_13_gram1441_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a09180 box17503_13_gram1441_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180 box17503_13_gram1441_run40_eq (box17503_13_gram1441_run48_eq))))))

def box17503_13_gram1441 : Tree 11 := .close 56 0x321021a43254429393a892764276321064a997a8a25172513251a94121a09180905292a1a2514251a941502121a0918095a87296a943905292a1a251502121a097a895a893a8a94375a154a14381a25121a093a853a891a851a850a891849084a94387a184a140a1a381a081a25121a0
private theorem box17503_13_gram1441_checked : box17503_13_gram1441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1440_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1441_run (by decide +kernel)

private def box17503_13_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1440_right.bind (run row17503Orientation.signs 8 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381a251725121a097a893a891a851a8918487a3a94387a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1442_run0 : Option (Grid 11) := box17503_13_gram1442_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1442_run0_eq : (box17503_13_gram1440_right.bind (run row17503Orientation.signs 8 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381a251725121a097a893a891a851a8918487a3a94387a184a1a381a081a25121a0)) = box17503_13_gram1442_run0 := by decide +kernel

private def box17503_13_gram1442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1442_run0.bind (run row17503Orientation.signs 8 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381a251725121a097a893a891a851a89184))).map Grid.toRows)
private def box17503_13_gram1442_run8 : Option (Grid 11) := box17503_13_gram1442_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1442_run8_eq : (box17503_13_gram1442_run0.bind (run row17503Orientation.signs 8 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381a251725121a097a893a891a851a89184)) = box17503_13_gram1442_run8 := by decide +kernel

private def box17503_13_gram1442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1442_run8.bind (run row17503Orientation.signs 8 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381))).map Grid.toRows)
private def box17503_13_gram1442_run16 : Option (Grid 11) := box17503_13_gram1442_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1442_run16_eq : (box17503_13_gram1442_run8.bind (run row17503Orientation.signs 8 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381)) = box17503_13_gram1442_run16 := by decide +kernel

private def box17503_13_gram1442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1442_run16.bind (run row17503Orientation.signs 8 0x976292a1a251725197212130321032a921a9))).map Grid.toRows)
private def box17503_13_gram1442_run24 : Option (Grid 11) := box17503_13_gram1442_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1442_run24_eq : (box17503_13_gram1442_run16.bind (run row17503Orientation.signs 8 0x976292a1a251725197212130321032a921a9)) = box17503_13_gram1442_run24 := by decide +kernel

private def box17503_13_gram1442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1442_run24.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_13_gram1442_run32 : Option (Grid 11) := box17503_13_gram1442_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1442_run32_eq : (box17503_13_gram1442_run24.bind (run row17503Orientation.signs 1 0x9762)) = box17503_13_gram1442_run32 := by decide +kernel

private theorem box17503_13_gram1442_run : box17503_13_gram1440_right.bind (run row17503Orientation.signs 33 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381a251725121a097a893a891a851a8918487a3a94387a184a1a381a081a25121a0) = box17503_13_gram1442_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381a251725121a097a893a891a851a8918487a3a94387a184a1a381a081a25121a0 box17503_13_gram1442_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381a251725121a097a893a891a851a89184 box17503_13_gram1442_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381 box17503_13_gram1442_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x976292a1a251725197212130321032a921a9 box17503_13_gram1442_run24_eq (box17503_13_gram1442_run32_eq))))

def box17503_13_gram1442 : Tree 11 := .close 33 0x976292a1a251725197212130321032a921a997a893a872969276a94375a192a14381a251725121a097a893a891a851a8918487a3a94387a184a1a381a081a25121a0
private theorem box17503_13_gram1442_checked : box17503_13_gram1442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1440_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1442_run (by decide +kernel)

def box17503_13_gram1440 : Tree 11 := .split 22 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94375a14381a25151a887a384a174a1a381a081a941 8 10 (-82646686433209) box17503_13_gram1441 box17503_13_gram1442
private theorem box17503_13_gram1440_checked : box17503_13_gram1440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1439_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1440_run box17503_13_gram1440_left_eq box17503_13_gram1440_right_eq box17503_13_gram1441_checked box17503_13_gram1442_checked

private def box17503_13_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1439_right.bind (run row17503Orientation.signs 8 0x4381a25151a891a484a174a1a081a941))).map Grid.toRows)
private def box17503_13_gram1443_run0 : Option (Grid 11) := box17503_13_gram1443_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1443_run0_eq : (box17503_13_gram1439_right.bind (run row17503Orientation.signs 8 0x4381a25151a891a484a174a1a081a941)) = box17503_13_gram1443_run0 := by decide +kernel

private theorem box17503_13_gram1443_run : box17503_13_gram1439_right.bind (run row17503Orientation.signs 8 0x4381a25151a891a484a174a1a081a941) = box17503_13_gram1443_run0 :=
  box17503_13_gram1443_run0_eq

private def box17503_13_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1443_run0 0 0 8 10 (-82646686433209) false).map Grid.toRows)
private def box17503_13_gram1443_left : Option (Grid 11) := box17503_13_gram1443_leftRows.map Grid.ofRows
private theorem box17503_13_gram1443_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1443_run0 0 0 8 10 (-82646686433209) false = box17503_13_gram1443_left := by decide +kernel

private def box17503_13_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1443_run0 0 0 8 10 (-82646686433209) true).map Grid.toRows)
private def box17503_13_gram1443_right : Option (Grid 11) := box17503_13_gram1443_rightRows.map Grid.ofRows
private theorem box17503_13_gram1443_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1443_run0 0 0 8 10 (-82646686433209) true = box17503_13_gram1443_right := by decide +kernel

private def box17503_13_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1443_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a94332512130321093a854a143813251a94121a053a891a851a850a884a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1444_run0 : Option (Grid 11) := box17503_13_gram1444_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1444_run0_eq : (box17503_13_gram1443_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a94332512130321093a854a143813251a94121a053a891a851a850a884a140a1a381a081a25121a0)) = box17503_13_gram1444_run0 := by decide +kernel

private def box17503_13_gram1444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1444_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a94332512130321093a854a143813251a94121a053a891a8))).map Grid.toRows)
private def box17503_13_gram1444_run8 : Option (Grid 11) := box17503_13_gram1444_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1444_run8_eq : (box17503_13_gram1444_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a94332512130321093a854a143813251a94121a053a891a8)) = box17503_13_gram1444_run8 := by decide +kernel

private def box17503_13_gram1444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1444_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a943325121303210))).map Grid.toRows)
private def box17503_13_gram1444_run16 : Option (Grid 11) := box17503_13_gram1444_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1444_run16_eq : (box17503_13_gram1444_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a943325121303210)) = box17503_13_gram1444_run16 := by decide +kernel

private def box17503_13_gram1444_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1444_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a25172513251))).map Grid.toRows)
private def box17503_13_gram1444_run24 : Option (Grid 11) := box17503_13_gram1444_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1444_run24_eq : (box17503_13_gram1444_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a25172513251)) = box17503_13_gram1444_run24 := by decide +kernel

private def box17503_13_gram1444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1444_run24.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a842763251a941918021303210))).map Grid.toRows)
private def box17503_13_gram1444_run32 : Option (Grid 11) := box17503_13_gram1444_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1444_run32_eq : (box17503_13_gram1444_run24.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a842763251a941918021303210)) = box17503_13_gram1444_run32 := by decide +kernel

private def box17503_13_gram1444_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1444_run32.bind (run row17503Orientation.signs 7 0x321021a43254429392a1a2512130))).map Grid.toRows)
private def box17503_13_gram1444_run40 : Option (Grid 11) := box17503_13_gram1444_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1444_run40_eq : (box17503_13_gram1444_run32.bind (run row17503Orientation.signs 7 0x321021a43254429392a1a2512130)) = box17503_13_gram1444_run40 := by decide +kernel

private theorem box17503_13_gram1444_run : box17503_13_gram1443_left.bind (run row17503Orientation.signs 47 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a94332512130321093a854a143813251a94121a053a891a851a850a884a140a1a381a081a25121a0) = box17503_13_gram1444_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a94332512130321093a854a143813251a94121a053a891a851a850a884a140a1a381a081a25121a0 box17503_13_gram1444_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a94332512130321093a854a143813251a94121a053a891a8 box17503_13_gram1444_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a943325121303210 box17503_13_gram1444_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a25172513251 box17503_13_gram1444_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a43254429392a1a2512130321093a842763251a941918021303210 box17503_13_gram1444_run32_eq (box17503_13_gram1444_run40_eq)))))

def box17503_13_gram1444 : Tree 11 := .close 47 0x321021a43254429392a1a2512130321093a842763251a94191802130321064a972969043905292a1a2517251325150212130321095a8a94332512130321093a854a143813251a94121a053a891a851a850a884a140a1a381a081a25121a0
private theorem box17503_13_gram1444_checked : box17503_13_gram1444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1443_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1444_run (by decide +kernel)

private def box17503_13_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1443_right.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381a25121a093a853a891a851a850a8918487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1445_run0 : Option (Grid 11) := box17503_13_gram1445_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run0_eq : (box17503_13_gram1443_right.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381a25121a093a853a891a851a850a8918487a3a94384a140a1a381a081a25121a0)) = box17503_13_gram1445_run0 := by decide +kernel

private def box17503_13_gram1445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1445_run0.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381a25121a093a853a891a851a850a89184))).map Grid.toRows)
private def box17503_13_gram1445_run8 : Option (Grid 11) := box17503_13_gram1445_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run8_eq : (box17503_13_gram1445_run0.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381a25121a093a853a891a851a850a89184)) = box17503_13_gram1445_run8 := by decide +kernel

private def box17503_13_gram1445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1445_run8.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381))).map Grid.toRows)
private def box17503_13_gram1445_run16 : Option (Grid 11) := box17503_13_gram1445_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run16_eq : (box17503_13_gram1445_run8.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381)) = box17503_13_gram1445_run16 := by decide +kernel

private def box17503_13_gram1445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1445_run16.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a2515021))).map Grid.toRows)
private def box17503_13_gram1445_run24 : Option (Grid 11) := box17503_13_gram1445_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run24_eq : (box17503_13_gram1445_run16.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a2515021)) = box17503_13_gram1445_run24 := by decide +kernel

private def box17503_13_gram1445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1445_run24.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a8))).map Grid.toRows)
private def box17503_13_gram1445_run32 : Option (Grid 11) := box17503_13_gram1445_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run32_eq : (box17503_13_gram1445_run24.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a8)) = box17503_13_gram1445_run32 := by decide +kernel

private def box17503_13_gram1445_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1445_run32.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a285))).map Grid.toRows)
private def box17503_13_gram1445_run40 : Option (Grid 11) := box17503_13_gram1445_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run40_eq : (box17503_13_gram1445_run32.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a285)) = box17503_13_gram1445_run40 := by decide +kernel

private def box17503_13_gram1445_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1445_run40.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8))).map Grid.toRows)
private def box17503_13_gram1445_run48 : Option (Grid 11) := box17503_13_gram1445_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run48_eq : (box17503_13_gram1445_run40.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8)) = box17503_13_gram1445_run48 := by decide +kernel

private def box17503_13_gram1445_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1445_run48.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295))).map Grid.toRows)
private def box17503_13_gram1445_run56 : Option (Grid 11) := box17503_13_gram1445_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run56_eq : (box17503_13_gram1445_run48.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295)) = box17503_13_gram1445_run56 := by decide +kernel

private def box17503_13_gram1445_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1445_run56.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a9419180))).map Grid.toRows)
private def box17503_13_gram1445_run64 : Option (Grid 11) := box17503_13_gram1445_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run64_eq : (box17503_13_gram1445_run56.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a9419180)) = box17503_13_gram1445_run64 := by decide +kernel

private def box17503_13_gram1445_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1445_run64.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8))).map Grid.toRows)
private def box17503_13_gram1445_run72 : Option (Grid 11) := box17503_13_gram1445_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run72_eq : (box17503_13_gram1445_run64.bind (run row17503Orientation.signs 8 0x321021a432544293a2513240213093a832a8)) = box17503_13_gram1445_run72 := by decide +kernel

private def box17503_13_gram1445_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1445_run72.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_13_gram1445_run80 : Option (Grid 11) := box17503_13_gram1445_run80Rows.map Grid.ofRows
private theorem box17503_13_gram1445_run80_eq : (box17503_13_gram1445_run72.bind (run row17503Orientation.signs 1 0x3210)) = box17503_13_gram1445_run80 := by decide +kernel

private theorem box17503_13_gram1445_run : box17503_13_gram1443_right.bind (run row17503Orientation.signs 81 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381a25121a093a853a891a851a850a8918487a3a94384a140a1a381a081a25121a0) = box17503_13_gram1445_run80 :=
  run_from_eq row17503Orientation.signs 8 73 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381a25121a093a853a891a851a850a8918487a3a94384a140a1a381a081a25121a0 box17503_13_gram1445_run0_eq (run_from_eq row17503Orientation.signs 8 65 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381a25121a093a853a891a851a850a89184 box17503_13_gram1445_run8_eq (run_from_eq row17503Orientation.signs 8 57 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381 box17503_13_gram1445_run16_eq (run_from_eq row17503Orientation.signs 8 49 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a2515021 box17503_13_gram1445_run24_eq (run_from_eq row17503Orientation.signs 8 41 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a8 box17503_13_gram1445_run32_eq (run_from_eq row17503Orientation.signs 8 33 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a285 box17503_13_gram1445_run40_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8 box17503_13_gram1445_run48_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295 box17503_13_gram1445_run56_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a9419180 box17503_13_gram1445_run64_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a432544293a2513240213093a832a8 box17503_13_gram1445_run72_eq (box17503_13_gram1445_run80_eq))))))))))

def box17503_13_gram1445 : Tree 11 := .close 81 0x321021a432544293a2513240213093a832a8427682a58295a25172514251a94191802130321064a995a832a8729682a58295905292a1a251a94121a0918097a895a8905292a1a251a941502121a09180a2859043905292a1a251502121a0918095a893a88295a9439043905292a1a251502121a095a893a8a94387a175a154a14381a25121a093a853a891a851a850a8918487a3a94384a140a1a381a081a25121a0
private theorem box17503_13_gram1445_checked : box17503_13_gram1445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1443_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1445_run (by decide +kernel)

def box17503_13_gram1443 : Tree 11 := .split 8 0x4381a25151a891a484a174a1a081a941 8 10 (-82646686433209) box17503_13_gram1444 box17503_13_gram1445
private theorem box17503_13_gram1443_checked : box17503_13_gram1443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1439_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1443_run box17503_13_gram1443_left_eq box17503_13_gram1443_right_eq box17503_13_gram1444_checked box17503_13_gram1445_checked

def box17503_13_gram1439 : Tree 11 := .split 12 0x7451954375a154a1a031903153a851a8a381938143818031 1 10 (119780104881968) box17503_13_gram1440 box17503_13_gram1443
private theorem box17503_13_gram1439_checked : box17503_13_gram1439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1438_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1439_run box17503_13_gram1439_left_eq box17503_13_gram1439_right_eq box17503_13_gram1440_checked box17503_13_gram1443_checked

private def box17503_13_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1438_right.bind (run row17503Orientation.signs 8 0x954354a19381903153a851a8a38143818031))).map Grid.toRows)
private def box17503_13_gram1446_run0 : Option (Grid 11) := box17503_13_gram1446_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1446_run0_eq : (box17503_13_gram1438_right.bind (run row17503Orientation.signs 8 0x954354a19381903153a851a8a38143818031)) = box17503_13_gram1446_run0 := by decide +kernel

private def box17503_13_gram1446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1446_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_13_gram1446_run8 : Option (Grid 11) := box17503_13_gram1446_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1446_run8_eq : (box17503_13_gram1446_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_13_gram1446_run8 := by decide +kernel

private theorem box17503_13_gram1446_run : box17503_13_gram1438_right.bind (run row17503Orientation.signs 9 0x954354a19381903153a851a8a38143818031) = box17503_13_gram1446_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a19381903153a851a8a38143818031 box17503_13_gram1446_run0_eq (box17503_13_gram1446_run8_eq)

private def box17503_13_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1446_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1446_left : Option (Grid 11) := box17503_13_gram1446_leftRows.map Grid.ofRows
private theorem box17503_13_gram1446_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1446_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1446_left := by decide +kernel

private def box17503_13_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1446_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1446_right : Option (Grid 11) := box17503_13_gram1446_rightRows.map Grid.ofRows
private theorem box17503_13_gram1446_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1446_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1446_right := by decide +kernel

private def box17503_13_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1446_left.bind (run row17503Orientation.signs 5 0xa0414031438184a154a1))).map Grid.toRows)
private def box17503_13_gram1447_run0 : Option (Grid 11) := box17503_13_gram1447_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1447_run0_eq : (box17503_13_gram1446_left.bind (run row17503Orientation.signs 5 0xa0414031438184a154a1)) = box17503_13_gram1447_run0 := by decide +kernel

private theorem box17503_13_gram1447_run : box17503_13_gram1446_left.bind (run row17503Orientation.signs 5 0xa0414031438184a154a1) = box17503_13_gram1447_run0 :=
  box17503_13_gram1447_run0_eq

private def box17503_13_gram1447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1447_run0 0 0 8 10 (-82646686433209) false).map Grid.toRows)
private def box17503_13_gram1447_left : Option (Grid 11) := box17503_13_gram1447_leftRows.map Grid.ofRows
private theorem box17503_13_gram1447_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1447_run0 0 0 8 10 (-82646686433209) false = box17503_13_gram1447_left := by decide +kernel

private def box17503_13_gram1447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1447_run0 0 0 8 10 (-82646686433209) true).map Grid.toRows)
private def box17503_13_gram1447_right : Option (Grid 11) := box17503_13_gram1447_rightRows.map Grid.ofRows
private theorem box17503_13_gram1447_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1447_run0 0 0 8 10 (-82646686433209) true = box17503_13_gram1447_right := by decide +kernel

private def box17503_13_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1447_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a8504354a14351a94153a891a851a887a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1448_run0 : Option (Grid 11) := box17503_13_gram1448_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1448_run0_eq : (box17503_13_gram1447_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a8504354a14351a94153a891a851a887a184a140a1a381a081)) = box17503_13_gram1448_run0 := by decide +kernel

private def box17503_13_gram1448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1448_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a8504354a14351a941))).map Grid.toRows)
private def box17503_13_gram1448_run8 : Option (Grid 11) := box17503_13_gram1448_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1448_run8_eq : (box17503_13_gram1448_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a8504354a14351a941)) = box17503_13_gram1448_run8 := by decide +kernel

private def box17503_13_gram1448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1448_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251))).map Grid.toRows)
private def box17503_13_gram1448_run16 : Option (Grid 11) := box17503_13_gram1448_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1448_run16_eq : (box17503_13_gram1448_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251)) = box17503_13_gram1448_run16 := by decide +kernel

private def box17503_13_gram1448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1448_run16.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a285))).map Grid.toRows)
private def box17503_13_gram1448_run24 : Option (Grid 11) := box17503_13_gram1448_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1448_run24_eq : (box17503_13_gram1448_run16.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a285)) = box17503_13_gram1448_run24 := by decide +kernel

private theorem box17503_13_gram1448_run : box17503_13_gram1447_left.bind (run row17503Orientation.signs 29 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a8504354a14351a94153a891a851a887a184a140a1a381a081) = box17503_13_gram1448_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a8504354a14351a94153a891a851a887a184a140a1a381a081 box17503_13_gram1448_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a8504354a14351a941 box17503_13_gram1448_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251 box17503_13_gram1448_run16_eq (box17503_13_gram1448_run24_eq)))

private def box17503_13_gram1448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1448_run24 0 0 1 8 (194224764434094) false).map Grid.toRows)
private def box17503_13_gram1448_left : Option (Grid 11) := box17503_13_gram1448_leftRows.map Grid.ofRows
private theorem box17503_13_gram1448_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1448_run24 0 0 1 8 (194224764434094) false = box17503_13_gram1448_left := by decide +kernel

private def box17503_13_gram1448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1448_run24 0 0 1 8 (194224764434094) true).map Grid.toRows)
private def box17503_13_gram1448_right : Option (Grid 11) := box17503_13_gram1448_rightRows.map Grid.ofRows
private theorem box17503_13_gram1448_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1448_run24 0 0 1 8 (194224764434094) true = box17503_13_gram1448_right := by decide +kernel

private def box17503_13_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1448_left.bind (run row17503Orientation.signs 8 0xa29882a772969276a94392a14351a251725121a097a875a893a853a851a887a3a943a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1449_run0 : Option (Grid 11) := box17503_13_gram1449_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1449_run0_eq : (box17503_13_gram1448_left.bind (run row17503Orientation.signs 8 0xa29882a772969276a94392a14351a251725121a097a875a893a853a851a887a3a943a3819381a0818031)) = box17503_13_gram1449_run0 := by decide +kernel

private def box17503_13_gram1449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1449_run0.bind (run row17503Orientation.signs 8 0xa29882a772969276a94392a14351a251725121a097a875a893a8))).map Grid.toRows)
private def box17503_13_gram1449_run8 : Option (Grid 11) := box17503_13_gram1449_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1449_run8_eq : (box17503_13_gram1449_run0.bind (run row17503Orientation.signs 8 0xa29882a772969276a94392a14351a251725121a097a875a893a8)) = box17503_13_gram1449_run8 := by decide +kernel

private def box17503_13_gram1449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1449_run8.bind (run row17503Orientation.signs 5 0xa29882a772969276a943))).map Grid.toRows)
private def box17503_13_gram1449_run16 : Option (Grid 11) := box17503_13_gram1449_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1449_run16_eq : (box17503_13_gram1449_run8.bind (run row17503Orientation.signs 5 0xa29882a772969276a943)) = box17503_13_gram1449_run16 := by decide +kernel

private theorem box17503_13_gram1449_run : box17503_13_gram1448_left.bind (run row17503Orientation.signs 21 0xa29882a772969276a94392a14351a251725121a097a875a893a853a851a887a3a943a3819381a0818031) = box17503_13_gram1449_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa29882a772969276a94392a14351a251725121a097a875a893a853a851a887a3a943a3819381a0818031 box17503_13_gram1449_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa29882a772969276a94392a14351a251725121a097a875a893a8 box17503_13_gram1449_run8_eq (box17503_13_gram1449_run16_eq))

def box17503_13_gram1449 : Tree 11 := .close 21 0xa29882a772969276a94392a14351a251725121a097a875a893a853a851a887a3a943a3819381a0818031
private theorem box17503_13_gram1449_checked : box17503_13_gram1449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1448_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1449_run (by decide +kernel)

private def box17503_13_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1448_right.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210321064a953a832a891a861a851a882a5a943a38193814381a081a251843121a0))).map Grid.toRows)
private def box17503_13_gram1450_run0 : Option (Grid 11) := box17503_13_gram1450_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1450_run0_eq : (box17503_13_gram1448_right.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210321064a953a832a891a861a851a882a5a943a38193814381a081a251843121a0)) = box17503_13_gram1450_run0 := by decide +kernel

private def box17503_13_gram1450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1450_run0.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210321064a953a832a891a861a851a882a5))).map Grid.toRows)
private def box17503_13_gram1450_run8 : Option (Grid 11) := box17503_13_gram1450_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1450_run8_eq : (box17503_13_gram1450_run0.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210321064a953a832a891a861a851a882a5)) = box17503_13_gram1450_run8 := by decide +kernel

private def box17503_13_gram1450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1450_run8.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210))).map Grid.toRows)
private def box17503_13_gram1450_run16 : Option (Grid 11) := box17503_13_gram1450_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1450_run16_eq : (box17503_13_gram1450_run8.bind (run row17503Orientation.signs 8 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210)) = box17503_13_gram1450_run16 := by decide +kernel

private def box17503_13_gram1450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1450_run16.bind (run row17503Orientation.signs 8 0x21766194645363727261435172513251652121303210))).map Grid.toRows)
private def box17503_13_gram1450_run24 : Option (Grid 11) := box17503_13_gram1450_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1450_run24_eq : (box17503_13_gram1450_run16.bind (run row17503Orientation.signs 8 0x21766194645363727261435172513251652121303210)) = box17503_13_gram1450_run24 := by decide +kernel

private def box17503_13_gram1450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1450_run24.bind (run row17503Orientation.signs 3 0x217661946453))).map Grid.toRows)
private def box17503_13_gram1450_run32 : Option (Grid 11) := box17503_13_gram1450_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1450_run32_eq : (box17503_13_gram1450_run24.bind (run row17503Orientation.signs 3 0x217661946453)) = box17503_13_gram1450_run32 := by decide +kernel

private theorem box17503_13_gram1450_run : box17503_13_gram1448_right.bind (run row17503Orientation.signs 35 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210321064a953a832a891a861a851a882a5a943a38193814381a081a251843121a0) = box17503_13_gram1450_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210321064a953a832a891a861a851a882a5a943a38193814381a081a251843121a0 box17503_13_gram1450_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210321064a953a832a891a861a851a882a5 box17503_13_gram1450_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210 box17503_13_gram1450_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21766194645363727261435172513251652121303210 box17503_13_gram1450_run24_eq (box17503_13_gram1450_run32_eq))))

def box17503_13_gram1450 : Tree 11 := .close 35 0x2176619464536372726143517251325165212130321032a882a5619475a154a1a2512130a210321064a953a832a891a861a851a882a5a943a38193814381a081a251843121a0
private theorem box17503_13_gram1450_checked : box17503_13_gram1450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1448_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1450_run (by decide +kernel)

def box17503_13_gram1448 : Tree 11 := .split 29 0xa25121a0a25121a0a285829592a1a251a041403121a04351a251a0414031215095a8504354a14351a94153a891a851a887a184a140a1a381a081 1 8 (194224764434094) box17503_13_gram1449 box17503_13_gram1450
private theorem box17503_13_gram1448_checked : box17503_13_gram1448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1447_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1448_run box17503_13_gram1448_left_eq box17503_13_gram1448_right_eq box17503_13_gram1449_checked box17503_13_gram1450_checked

private def box17503_13_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1447_right.bind (run row17503Orientation.signs 8 0xa25121a093a854a1a251a941215091a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1451_run0 : Option (Grid 11) := box17503_13_gram1451_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1451_run0_eq : (box17503_13_gram1447_right.bind (run row17503Orientation.signs 8 0xa25121a093a854a1a251a941215091a851a850a884a1a381a081)) = box17503_13_gram1451_run0 := by decide +kernel

private def box17503_13_gram1451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1451_run0.bind (run row17503Orientation.signs 5 0xa25121a093a854a1a251))).map Grid.toRows)
private def box17503_13_gram1451_run8 : Option (Grid 11) := box17503_13_gram1451_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1451_run8_eq : (box17503_13_gram1451_run0.bind (run row17503Orientation.signs 5 0xa25121a093a854a1a251)) = box17503_13_gram1451_run8 := by decide +kernel

private theorem box17503_13_gram1451_run : box17503_13_gram1447_right.bind (run row17503Orientation.signs 13 0xa25121a093a854a1a251a941215091a851a850a884a1a381a081) = box17503_13_gram1451_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a093a854a1a251a941215091a851a850a884a1a381a081 box17503_13_gram1451_run0_eq (box17503_13_gram1451_run8_eq)

private def box17503_13_gram1451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1451_run8 0 0 1 8 (194224764434094) false).map Grid.toRows)
private def box17503_13_gram1451_left : Option (Grid 11) := box17503_13_gram1451_leftRows.map Grid.ofRows
private theorem box17503_13_gram1451_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1451_run8 0 0 1 8 (194224764434094) false = box17503_13_gram1451_left := by decide +kernel

private def box17503_13_gram1451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1451_run8 0 0 1 8 (194224764434094) true).map Grid.toRows)
private def box17503_13_gram1451_right : Option (Grid 11) := box17503_13_gram1451_rightRows.map Grid.ofRows
private theorem box17503_13_gram1451_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1451_run8 0 0 1 8 (194224764434094) true = box17503_13_gram1451_right := by decide +kernel

private def box17503_13_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1451_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a887a3a943a3814381a081))).map Grid.toRows)
private def box17503_13_gram1452_run0 : Option (Grid 11) := box17503_13_gram1452_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1452_run0_eq : (box17503_13_gram1451_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a097a875a851a887a3a943a3814381a081)) = box17503_13_gram1452_run0 := by decide +kernel

private def box17503_13_gram1452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1452_run0.bind (run row17503Orientation.signs 5 0x927692a1a251725121a0))).map Grid.toRows)
private def box17503_13_gram1452_run8 : Option (Grid 11) := box17503_13_gram1452_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1452_run8_eq : (box17503_13_gram1452_run0.bind (run row17503Orientation.signs 5 0x927692a1a251725121a0)) = box17503_13_gram1452_run8 := by decide +kernel

private theorem box17503_13_gram1452_run : box17503_13_gram1451_left.bind (run row17503Orientation.signs 13 0x927692a1a251725121a097a875a851a887a3a943a3814381a081) = box17503_13_gram1452_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927692a1a251725121a097a875a851a887a3a943a3814381a081 box17503_13_gram1452_run0_eq (box17503_13_gram1452_run8_eq)

def box17503_13_gram1452 : Tree 11 := .close 13 0x927692a1a251725121a097a875a851a887a3a943a3814381a081
private theorem box17503_13_gram1452_checked : box17503_13_gram1452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1451_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1452_run (by decide +kernel)

private def box17503_13_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1451_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425121a0a210321093a853a851a8a943a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_13_gram1453_run0 : Option (Grid 11) := box17503_13_gram1453_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1453_run0_eq : (box17503_13_gram1451_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425121a0a210321093a853a851a8a943a3814381a081a251803121a0)) = box17503_13_gram1453_run0 := by decide +kernel

private def box17503_13_gram1453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1453_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425121a0a210321093a853a8))).map Grid.toRows)
private def box17503_13_gram1453_run8 : Option (Grid 11) := box17503_13_gram1453_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1453_run8_eq : (box17503_13_gram1453_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a251425121a0a210321093a853a8)) = box17503_13_gram1453_run8 := by decide +kernel

private def box17503_13_gram1453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1453_run8.bind (run row17503Orientation.signs 6 0x321032542154429354a192a1))).map Grid.toRows)
private def box17503_13_gram1453_run16 : Option (Grid 11) := box17503_13_gram1453_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1453_run16_eq : (box17503_13_gram1453_run8.bind (run row17503Orientation.signs 6 0x321032542154429354a192a1)) = box17503_13_gram1453_run16 := by decide +kernel

private theorem box17503_13_gram1453_run : box17503_13_gram1451_right.bind (run row17503Orientation.signs 22 0x321032542154429354a192a14351a251425121a0a210321093a853a851a8a943a3814381a081a251803121a0) = box17503_13_gram1453_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032542154429354a192a14351a251425121a0a210321093a853a851a8a943a3814381a081a251803121a0 box17503_13_gram1453_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032542154429354a192a14351a251425121a0a210321093a853a8 box17503_13_gram1453_run8_eq (box17503_13_gram1453_run16_eq))

def box17503_13_gram1453 : Tree 11 := .close 22 0x321032542154429354a192a14351a251425121a0a210321093a853a851a8a943a3814381a081a251803121a0
private theorem box17503_13_gram1453_checked : box17503_13_gram1453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1451_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1453_run (by decide +kernel)

def box17503_13_gram1451 : Tree 11 := .split 13 0xa25121a093a854a1a251a941215091a851a850a884a1a381a081 1 8 (194224764434094) box17503_13_gram1452 box17503_13_gram1453
private theorem box17503_13_gram1451_checked : box17503_13_gram1451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1447_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1451_run box17503_13_gram1451_left_eq box17503_13_gram1451_right_eq box17503_13_gram1452_checked box17503_13_gram1453_checked

def box17503_13_gram1447 : Tree 11 := .split 5 0xa0414031438184a154a1 8 10 (-82646686433209) box17503_13_gram1448 box17503_13_gram1451
private theorem box17503_13_gram1447_checked : box17503_13_gram1447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1446_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1447_run box17503_13_gram1447_left_eq box17503_13_gram1447_right_eq box17503_13_gram1448_checked box17503_13_gram1451_checked

private def box17503_13_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1446_right.bind (run row17503Orientation.signs 8 0xa041403154a14351a94153a891a851a891a451a487a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1454_run0 : Option (Grid 11) := box17503_13_gram1454_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1454_run0_eq : (box17503_13_gram1446_right.bind (run row17503Orientation.signs 8 0xa041403154a14351a94153a891a851a891a451a487a140a1a381a081)) = box17503_13_gram1454_run0 := by decide +kernel

private def box17503_13_gram1454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1454_run0.bind (run row17503Orientation.signs 6 0xa041403154a14351a94153a8))).map Grid.toRows)
private def box17503_13_gram1454_run8 : Option (Grid 11) := box17503_13_gram1454_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1454_run8_eq : (box17503_13_gram1454_run0.bind (run row17503Orientation.signs 6 0xa041403154a14351a94153a8)) = box17503_13_gram1454_run8 := by decide +kernel

private theorem box17503_13_gram1454_run : box17503_13_gram1446_right.bind (run row17503Orientation.signs 14 0xa041403154a14351a94153a891a851a891a451a487a140a1a381a081) = box17503_13_gram1454_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa041403154a14351a94153a891a851a891a451a487a140a1a381a081 box17503_13_gram1454_run0_eq (box17503_13_gram1454_run8_eq)

private def box17503_13_gram1454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1454_run8 0 0 8 10 (-82646686433209) false).map Grid.toRows)
private def box17503_13_gram1454_left : Option (Grid 11) := box17503_13_gram1454_leftRows.map Grid.ofRows
private theorem box17503_13_gram1454_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1454_run8 0 0 8 10 (-82646686433209) false = box17503_13_gram1454_left := by decide +kernel

private def box17503_13_gram1454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1454_run8 0 0 8 10 (-82646686433209) true).map Grid.toRows)
private def box17503_13_gram1454_right : Option (Grid 11) := box17503_13_gram1454_rightRows.map Grid.ofRows
private theorem box17503_13_gram1454_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1454_run8 0 0 8 10 (-82646686433209) true = box17503_13_gram1454_right := by decide +kernel

private def box17503_13_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1454_left.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a8504375a154a190814351a941215053a891a851a890a850a886a7504387a1a381a081))).map Grid.toRows)
private def box17503_13_gram1455_run0 : Option (Grid 11) := box17503_13_gram1455_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1455_run0_eq : (box17503_13_gram1454_left.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a8504375a154a190814351a941215053a891a851a890a850a886a7504387a1a381a081)) = box17503_13_gram1455_run0 := by decide +kernel

private def box17503_13_gram1455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1455_run0.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a8504375a154a190814351a941215053a891a8))).map Grid.toRows)
private def box17503_13_gram1455_run8 : Option (Grid 11) := box17503_13_gram1455_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1455_run8_eq : (box17503_13_gram1455_run0.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a8504375a154a190814351a941215053a891a8)) = box17503_13_gram1455_run8 := by decide +kernel

private def box17503_13_gram1455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1455_run8.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a85043))).map Grid.toRows)
private def box17503_13_gram1455_run16 : Option (Grid 11) := box17503_13_gram1455_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1455_run16_eq : (box17503_13_gram1455_run8.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a85043)) = box17503_13_gram1455_run16 := by decide +kernel

private def box17503_13_gram1455_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1455_run16.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351))).map Grid.toRows)
private def box17503_13_gram1455_run24 : Option (Grid 11) := box17503_13_gram1455_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1455_run24_eq : (box17503_13_gram1455_run16.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351)) = box17503_13_gram1455_run24 := by decide +kernel

private def box17503_13_gram1455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1455_run24.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a2514031))).map Grid.toRows)
private def box17503_13_gram1455_run32 : Option (Grid 11) := box17503_13_gram1455_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1455_run32_eq : (box17503_13_gram1455_run24.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a2514031)) = box17503_13_gram1455_run32 := by decide +kernel

private def box17503_13_gram1455_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1455_run32.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a58295))).map Grid.toRows)
private def box17503_13_gram1455_run40 : Option (Grid 11) := box17503_13_gram1455_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1455_run40_eq : (box17503_13_gram1455_run32.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a58295)) = box17503_13_gram1455_run40 := by decide +kernel

private def box17503_13_gram1455_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1455_run40.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451))).map Grid.toRows)
private def box17503_13_gram1455_run48 : Option (Grid 11) := box17503_13_gram1455_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1455_run48_eq : (box17503_13_gram1455_run40.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451)) = box17503_13_gram1455_run48 := by decide +kernel

private def box17503_13_gram1455_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1455_run48.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a9416521869091802130))).map Grid.toRows)
private def box17503_13_gram1455_run56 : Option (Grid 11) := box17503_13_gram1455_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1455_run56_eq : (box17503_13_gram1455_run48.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a9416521869091802130)) = box17503_13_gram1455_run56 := by decide +kernel

private def box17503_13_gram1455_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1455_run56.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a2717261))).map Grid.toRows)
private def box17503_13_gram1455_run64 : Option (Grid 11) := box17503_13_gram1455_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1455_run64_eq : (box17503_13_gram1455_run56.bind (run row17503Orientation.signs 8 0x61a7a697a685619464929172976292a142a1a2717261)) = box17503_13_gram1455_run64 := by decide +kernel

private def box17503_13_gram1455_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1455_run64.bind (run row17503Orientation.signs 3 0x61a7a697a685))).map Grid.toRows)
private def box17503_13_gram1455_run72 : Option (Grid 11) := box17503_13_gram1455_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1455_run72_eq : (box17503_13_gram1455_run64.bind (run row17503Orientation.signs 3 0x61a7a697a685)) = box17503_13_gram1455_run72 := by decide +kernel

private theorem box17503_13_gram1455_run : box17503_13_gram1454_left.bind (run row17503Orientation.signs 75 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a8504375a154a190814351a941215053a891a851a890a850a886a7504387a1a381a081) = box17503_13_gram1455_run72 :=
  run_from_eq row17503Orientation.signs 8 67 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a8504375a154a190814351a941215053a891a851a890a850a886a7504387a1a381a081 box17503_13_gram1455_run0_eq (run_from_eq row17503Orientation.signs 8 59 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a8504375a154a190814351a941215053a891a8 box17503_13_gram1455_run8_eq (run_from_eq row17503Orientation.signs 8 51 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a85043 box17503_13_gram1455_run16_eq (run_from_eq row17503Orientation.signs 8 43 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351 box17503_13_gram1455_run24_eq (run_from_eq row17503Orientation.signs 8 35 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a2514031 box17503_13_gram1455_run32_eq (run_from_eq row17503Orientation.signs 8 27 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a58295 box17503_13_gram1455_run40_eq (run_from_eq row17503Orientation.signs 8 19 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451 box17503_13_gram1455_run48_eq (run_from_eq row17503Orientation.signs 8 11 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a9416521869091802130 box17503_13_gram1455_run56_eq (run_from_eq row17503Orientation.signs 8 3 0x61a7a697a685619464929172976292a142a1a2717261 box17503_13_gram1455_run64_eq (box17503_13_gram1455_run72_eq)))))))))

def box17503_13_gram1455 : Tree 11 := .close 75 0x61a7a697a685619464929172976292a142a1a27172616451a2517251a94165218690918021306120321032a861949052605292a16451a2516521502121306120321082a582953295a2855043605292a16571a251403121306598829532956194924350434351425140312150321064a995a893a8504375a154a190814351a941215053a891a851a890a850a886a7504387a1a381a081
private theorem box17503_13_gram1455_checked : box17503_13_gram1455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1454_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1455_run (by decide +kernel)

private def box17503_13_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1454_right.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031829592a14351a251215095a893a8504354a14351a94153a891a851a884a1a381))).map Grid.toRows)
private def box17503_13_gram1456_run0 : Option (Grid 11) := box17503_13_gram1456_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1456_run0_eq : (box17503_13_gram1454_right.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031829592a14351a251215095a893a8504354a14351a94153a891a851a884a1a381)) = box17503_13_gram1456_run0 := by decide +kernel

private def box17503_13_gram1456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1456_run0.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031829592a14351a251215095a893a85043))).map Grid.toRows)
private def box17503_13_gram1456_run8 : Option (Grid 11) := box17503_13_gram1456_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1456_run8_eq : (box17503_13_gram1456_run0.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031829592a14351a251215095a893a85043)) = box17503_13_gram1456_run8 := by decide +kernel

private def box17503_13_gram1456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1456_run8.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031))).map Grid.toRows)
private def box17503_13_gram1456_run16 : Option (Grid 11) := box17503_13_gram1456_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1456_run16_eq : (box17503_13_gram1456_run8.bind (run row17503Orientation.signs 8 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031)) = box17503_13_gram1456_run16 := by decide +kernel

private def box17503_13_gram1456_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1456_run16.bind (run row17503Orientation.signs 6 0xa25121a08295a28592a1a251))).map Grid.toRows)
private def box17503_13_gram1456_run24 : Option (Grid 11) := box17503_13_gram1456_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1456_run24_eq : (box17503_13_gram1456_run16.bind (run row17503Orientation.signs 6 0xa25121a08295a28592a1a251)) = box17503_13_gram1456_run24 := by decide +kernel

private theorem box17503_13_gram1456_run : box17503_13_gram1454_right.bind (run row17503Orientation.signs 30 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031829592a14351a251215095a893a8504354a14351a94153a891a851a884a1a381) = box17503_13_gram1456_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031829592a14351a251215095a893a8504354a14351a94153a891a851a884a1a381 box17503_13_gram1456_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031829592a14351a251215095a893a85043 box17503_13_gram1456_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031 box17503_13_gram1456_run16_eq (box17503_13_gram1456_run24_eq)))

private def box17503_13_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1456_run24 0 0 1 8 (194224764434094) false).map Grid.toRows)
private def box17503_13_gram1456_left : Option (Grid 11) := box17503_13_gram1456_leftRows.map Grid.ofRows
private theorem box17503_13_gram1456_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1456_run24 0 0 1 8 (194224764434094) false = box17503_13_gram1456_left := by decide +kernel

private def box17503_13_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1456_run24 0 0 1 8 (194224764434094) true).map Grid.toRows)
private def box17503_13_gram1456_right : Option (Grid 11) := box17503_13_gram1456_rightRows.map Grid.ofRows
private theorem box17503_13_gram1456_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1456_run24 0 0 1 8 (194224764434094) true = box17503_13_gram1456_right := by decide +kernel

private def box17503_13_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1456_left.bind (run row17503Orientation.signs 8 0x9320321032a99276a9439043905292a14351a2517251502121a097a895a875a893a853a851a850a887a3a94340a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1457_run0 : Option (Grid 11) := box17503_13_gram1457_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1457_run0_eq : (box17503_13_gram1456_left.bind (run row17503Orientation.signs 8 0x9320321032a99276a9439043905292a14351a2517251502121a097a895a875a893a853a851a850a887a3a94340a1a381a0818031)) = box17503_13_gram1457_run0 := by decide +kernel

private def box17503_13_gram1457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1457_run0.bind (run row17503Orientation.signs 8 0x9320321032a99276a9439043905292a14351a2517251502121a097a895a875a893a853a8))).map Grid.toRows)
private def box17503_13_gram1457_run8 : Option (Grid 11) := box17503_13_gram1457_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1457_run8_eq : (box17503_13_gram1457_run0.bind (run row17503Orientation.signs 8 0x9320321032a99276a9439043905292a14351a2517251502121a097a895a875a893a853a8)) = box17503_13_gram1457_run8 := by decide +kernel

private def box17503_13_gram1457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1457_run8.bind (run row17503Orientation.signs 8 0x9320321032a99276a9439043905292a14351a251))).map Grid.toRows)
private def box17503_13_gram1457_run16 : Option (Grid 11) := box17503_13_gram1457_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1457_run16_eq : (box17503_13_gram1457_run8.bind (run row17503Orientation.signs 8 0x9320321032a99276a9439043905292a14351a251)) = box17503_13_gram1457_run16 := by decide +kernel

private def box17503_13_gram1457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1457_run16.bind (run row17503Orientation.signs 2 0x93203210))).map Grid.toRows)
private def box17503_13_gram1457_run24 : Option (Grid 11) := box17503_13_gram1457_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1457_run24_eq : (box17503_13_gram1457_run16.bind (run row17503Orientation.signs 2 0x93203210)) = box17503_13_gram1457_run24 := by decide +kernel

private theorem box17503_13_gram1457_run : box17503_13_gram1456_left.bind (run row17503Orientation.signs 26 0x9320321032a99276a9439043905292a14351a2517251502121a097a895a875a893a853a851a850a887a3a94340a1a381a0818031) = box17503_13_gram1457_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9320321032a99276a9439043905292a14351a2517251502121a097a895a875a893a853a851a850a887a3a94340a1a381a0818031 box17503_13_gram1457_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9320321032a99276a9439043905292a14351a2517251502121a097a895a875a893a853a8 box17503_13_gram1457_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9320321032a99276a9439043905292a14351a251 box17503_13_gram1457_run16_eq (box17503_13_gram1457_run24_eq)))

def box17503_13_gram1457 : Tree 11 := .close 26 0x9320321032a99276a9439043905292a14351a2517251502121a097a895a875a893a853a851a850a887a3a94340a1a381a0818031
private theorem box17503_13_gram1457_checked : box17503_13_gram1457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1456_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1457_run (by decide +kernel)

private def box17503_13_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1456_right.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a891a851a850a8659886a782a5a94387a184a1a3814381a081a2518431803121a0))).map Grid.toRows)
private def box17503_13_gram1458_run0 : Option (Grid 11) := box17503_13_gram1458_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1458_run0_eq : (box17503_13_gram1456_right.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a891a851a850a8659886a782a5a94387a184a1a3814381a081a2518431803121a0)) = box17503_13_gram1458_run0 := by decide +kernel

private def box17503_13_gram1458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1458_run0.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a891a851a850a8659886a782a5a94387a1))).map Grid.toRows)
private def box17503_13_gram1458_run8 : Option (Grid 11) := box17503_13_gram1458_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1458_run8_eq : (box17503_13_gram1458_run0.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a891a851a850a8659886a782a5a94387a1)) = box17503_13_gram1458_run8 := by decide +kernel

private def box17503_13_gram1458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1458_run8.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a8))).map Grid.toRows)
private def box17503_13_gram1458_run16 : Option (Grid 11) := box17503_13_gram1458_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1458_run16_eq : (box17503_13_gram1458_run8.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a8)) = box17503_13_gram1458_run16 := by decide +kernel

private def box17503_13_gram1458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1458_run16.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a2514251))).map Grid.toRows)
private def box17503_13_gram1458_run24 : Option (Grid 11) := box17503_13_gram1458_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1458_run24_eq : (box17503_13_gram1458_run16.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a2514251)) = box17503_13_gram1458_run24 := by decide +kernel

private def box17503_13_gram1458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1458_run24.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a9435043))).map Grid.toRows)
private def box17503_13_gram1458_run32 : Option (Grid 11) := box17503_13_gram1458_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1458_run32_eq : (box17503_13_gram1458_run24.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a9435043)) = box17503_13_gram1458_run32 := by decide +kernel

private def box17503_13_gram1458_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1458_run32.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a25182314031652150219180))).map Grid.toRows)
private def box17503_13_gram1458_run40 : Option (Grid 11) := box17503_13_gram1458_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1458_run40_eq : (box17503_13_gram1458_run32.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081a2717261a25182314031652150219180)) = box17503_13_gram1458_run40 := by decide +kernel

private def box17503_13_gram1458_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1458_run40.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081))).map Grid.toRows)
private def box17503_13_gram1458_run48 : Option (Grid 11) := box17503_13_gram1458_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1458_run48_eq : (box17503_13_gram1458_run40.bind (run row17503Orientation.signs 8 0x806486544093869260926482608286529052605292a142a19081)) = box17503_13_gram1458_run48 := by decide +kernel

private def box17503_13_gram1458_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1458_run48.bind (run row17503Orientation.signs 5 0x80648654409386926092))).map Grid.toRows)
private def box17503_13_gram1458_run56 : Option (Grid 11) := box17503_13_gram1458_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1458_run56_eq : (box17503_13_gram1458_run48.bind (run row17503Orientation.signs 5 0x80648654409386926092)) = box17503_13_gram1458_run56 := by decide +kernel

private theorem box17503_13_gram1458_run : box17503_13_gram1456_right.bind (run row17503Orientation.signs 61 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a891a851a850a8659886a782a5a94387a184a1a3814381a081a2518431803121a0) = box17503_13_gram1458_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a891a851a850a8659886a782a5a94387a184a1a3814381a081a2518431803121a0 box17503_13_gram1458_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a891a851a850a8659886a782a5a94387a1 box17503_13_gram1458_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a8 box17503_13_gram1458_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a2514251 box17503_13_gram1458_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a9435043 box17503_13_gram1458_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x806486544093869260926482608286529052605292a142a19081a2717261a25182314031652150219180 box17503_13_gram1458_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x806486544093869260926482608286529052605292a142a19081 box17503_13_gram1458_run48_eq (box17503_13_gram1458_run56_eq)))))))

def box17503_13_gram1458 : Tree 11 := .close 61 0x806486544093869260926482608286529052605292a142a19081a2717261a2518231403165215021918021306120321032a882956194a94350439052605254a192a190814351a251425150212130a210321064a995a853a832a891a851a850a8659886a782a5a94387a184a1a3814381a081a2518431803121a0
private theorem box17503_13_gram1458_checked : box17503_13_gram1458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1456_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1458_run (by decide +kernel)

def box17503_13_gram1456 : Tree 11 := .split 30 0xa25121a08295a28592a1a25121a0829592a1a25121a0a285a0414031829592a14351a251215095a893a8504354a14351a94153a891a851a884a1a381 1 8 (194224764434094) box17503_13_gram1457 box17503_13_gram1458
private theorem box17503_13_gram1456_checked : box17503_13_gram1456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1454_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1456_run box17503_13_gram1456_left_eq box17503_13_gram1456_right_eq box17503_13_gram1457_checked box17503_13_gram1458_checked

def box17503_13_gram1454 : Tree 11 := .split 14 0xa041403154a14351a94153a891a851a891a451a487a140a1a381a081 8 10 (-82646686433209) box17503_13_gram1455 box17503_13_gram1456
private theorem box17503_13_gram1454_checked : box17503_13_gram1454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1446_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1454_run box17503_13_gram1454_left_eq box17503_13_gram1454_right_eq box17503_13_gram1455_checked box17503_13_gram1456_checked

def box17503_13_gram1446 : Tree 11 := .split 9 0x954354a19381903153a851a8a38143818031 1 10 (119780104881968) box17503_13_gram1447 box17503_13_gram1454
private theorem box17503_13_gram1446_checked : box17503_13_gram1446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1438_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1446_run box17503_13_gram1446_left_eq box17503_13_gram1446_right_eq box17503_13_gram1447_checked box17503_13_gram1454_checked

def box17503_13_gram1438 : Tree 11 := .split 0 0x0 1 8 (188213684013902) box17503_13_gram1439 box17503_13_gram1446
theorem box17503_13_gram1438_checked : box17503_13_gram1438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1424_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1438_run box17503_13_gram1438_left_eq box17503_13_gram1438_right_eq box17503_13_gram1439_checked box17503_13_gram1446_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
