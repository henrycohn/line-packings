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
private def box17503_14_gram2309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2291_right.bind (run row17503Orientation.signs 8 0x50a191a451a454a1a941a31091a851a851a487a184a1a081a031))).map Grid.toRows)
private def box17503_14_gram2309_run0 : Option (Grid 11) := box17503_14_gram2309_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2309_run0_eq : (box17503_14_gram2291_right.bind (run row17503Orientation.signs 8 0x50a191a451a454a1a941a31091a851a851a487a184a1a081a031)) = box17503_14_gram2309_run0 := by decide +kernel

private def box17503_14_gram2309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2309_run0.bind (run row17503Orientation.signs 5 0x50a191a451a454a1a941))).map Grid.toRows)
private def box17503_14_gram2309_run8 : Option (Grid 11) := box17503_14_gram2309_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2309_run8_eq : (box17503_14_gram2309_run0.bind (run row17503Orientation.signs 5 0x50a191a451a454a1a941)) = box17503_14_gram2309_run8 := by decide +kernel

private theorem box17503_14_gram2309_run : box17503_14_gram2291_right.bind (run row17503Orientation.signs 13 0x50a191a451a454a1a941a31091a851a851a487a184a1a081a031) = box17503_14_gram2309_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x50a191a451a454a1a941a31091a851a851a487a184a1a081a031 box17503_14_gram2309_run0_eq (box17503_14_gram2309_run8_eq)

private def box17503_14_gram2309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2309_run8 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2309_left : Option (Grid 11) := box17503_14_gram2309_leftRows.map Grid.ofRows
private theorem box17503_14_gram2309_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2309_run8 0 0 8 10 (-65054350993799) false = box17503_14_gram2309_left := by decide +kernel

private def box17503_14_gram2309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2309_run8 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2309_right : Option (Grid 11) := box17503_14_gram2309_rightRows.map Grid.ofRows
private theorem box17503_14_gram2309_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2309_run8 0 0 8 10 (-65054350993799) true = box17503_14_gram2309_right := by decide +kernel

private def box17503_14_gram2310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2309_left.bind (run row17503Orientation.signs 8 0x91a495a39381a94153a891a887a140a1a081))).map Grid.toRows)
private def box17503_14_gram2310_run0 : Option (Grid 11) := box17503_14_gram2310_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2310_run0_eq : (box17503_14_gram2309_left.bind (run row17503Orientation.signs 8 0x91a495a39381a94153a891a887a140a1a081)) = box17503_14_gram2310_run0 := by decide +kernel

private def box17503_14_gram2310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2310_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_14_gram2310_run8 : Option (Grid 11) := box17503_14_gram2310_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2310_run8_eq : (box17503_14_gram2310_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram2310_run8 := by decide +kernel

private theorem box17503_14_gram2310_run : box17503_14_gram2309_left.bind (run row17503Orientation.signs 9 0x91a495a39381a94153a891a887a140a1a081) = box17503_14_gram2310_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a495a39381a94153a891a887a140a1a081 box17503_14_gram2310_run0_eq (box17503_14_gram2310_run8_eq)

private def box17503_14_gram2310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2310_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2310_left : Option (Grid 11) := box17503_14_gram2310_leftRows.map Grid.ofRows
private theorem box17503_14_gram2310_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2310_run8 0 0 1 8 (164730420639040) false = box17503_14_gram2310_left := by decide +kernel

private def box17503_14_gram2310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2310_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2310_right : Option (Grid 11) := box17503_14_gram2310_rightRows.map Grid.ofRows
private theorem box17503_14_gram2310_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2310_run8 0 0 1 8 (164730420639040) true = box17503_14_gram2310_right := by decide +kernel

private def box17503_14_gram2311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2310_left.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a354a3a943605275a19781438193a853a851a850a8718384a18491a381a0818031))).map Grid.toRows)
private def box17503_14_gram2311_run0 : Option (Grid 11) := box17503_14_gram2311_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2311_run0_eq : (box17503_14_gram2310_left.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a354a3a943605275a19781438193a853a851a850a8718384a18491a381a0818031)) = box17503_14_gram2311_run0 := by decide +kernel

private def box17503_14_gram2311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2311_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a354a3a943605275a19781438193a853a8))).map Grid.toRows)
private def box17503_14_gram2311_run8 : Option (Grid 11) := box17503_14_gram2311_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2311_run8_eq : (box17503_14_gram2311_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a354a3a943605275a19781438193a853a8)) = box17503_14_gram2311_run8 := by decide +kernel

private def box17503_14_gram2311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2311_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a3))).map Grid.toRows)
private def box17503_14_gram2311_run16 : Option (Grid 11) := box17503_14_gram2311_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2311_run16_eq : (box17503_14_gram2311_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a3)) = box17503_14_gram2311_run16 := by decide +kernel

private def box17503_14_gram2311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2311_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a25172514251))).map Grid.toRows)
private def box17503_14_gram2311_run24 : Option (Grid 11) := box17503_14_gram2311_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2311_run24_eq : (box17503_14_gram2311_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a25172514251)) = box17503_14_gram2311_run24 := by decide +kernel

private def box17503_14_gram2311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2311_run24.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392433240))).map Grid.toRows)
private def box17503_14_gram2311_run32 : Option (Grid 11) := box17503_14_gram2311_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2311_run32_eq : (box17503_14_gram2311_run24.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253a94392433240)) = box17503_14_gram2311_run32 := by decide +kernel

private def box17503_14_gram2311_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2311_run32.bind (run row17503Orientation.signs 5 0x321032a882a5a28521a4))).map Grid.toRows)
private def box17503_14_gram2311_run40 : Option (Grid 11) := box17503_14_gram2311_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2311_run40_eq : (box17503_14_gram2311_run32.bind (run row17503Orientation.signs 5 0x321032a882a5a28521a4)) = box17503_14_gram2311_run40 := by decide +kernel

private theorem box17503_14_gram2311_run : box17503_14_gram2310_left.bind (run row17503Orientation.signs 45 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a354a3a943605275a19781438193a853a851a850a8718384a18491a381a0818031) = box17503_14_gram2311_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a354a3a943605275a19781438193a853a851a850a8718384a18491a381a0818031 box17503_14_gram2311_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a354a3a943605275a19781438193a853a8 box17503_14_gram2311_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a3 box17503_14_gram2311_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a25172514251 box17503_14_gram2311_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a882a5a28521a482a3a2934293a2534253a94392433240 box17503_14_gram2311_run32_eq (box17503_14_gram2311_run40_eq)))))

def box17503_14_gram2311 : Tree 11 := .close 45 0x321032a882a5a28521a482a3a2934293a2534253a9439243324093a84296a94343819271a251725142516480215093a886a7a69791a451a484a354a3a943605275a19781438193a853a851a850a8718384a18491a381a0818031
private theorem box17503_14_gram2311_checked : box17503_14_gram2311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2310_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2311_run (by decide +kernel)

private def box17503_14_gram2312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2310_right.bind (run row17503Orientation.signs 8 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a853a891a851a850a886a784a354a3605287a184a150a1a3814381a08184318031))).map Grid.toRows)
private def box17503_14_gram2312_run0 : Option (Grid 11) := box17503_14_gram2312_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2312_run0_eq : (box17503_14_gram2310_right.bind (run row17503Orientation.signs 8 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a853a891a851a850a886a784a354a3605287a184a150a1a3814381a08184318031)) = box17503_14_gram2312_run0 := by decide +kernel

private def box17503_14_gram2312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2312_run0.bind (run row17503Orientation.signs 8 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a853a891a851a850a886a784a354a36052))).map Grid.toRows)
private def box17503_14_gram2312_run8 : Option (Grid 11) := box17503_14_gram2312_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2312_run8_eq : (box17503_14_gram2312_run0.bind (run row17503Orientation.signs 8 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a853a891a851a850a886a784a354a36052)) = box17503_14_gram2312_run8 := by decide +kernel

private def box17503_14_gram2312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2312_run8.bind (run row17503Orientation.signs 8 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a8))).map Grid.toRows)
private def box17503_14_gram2312_run16 : Option (Grid 11) := box17503_14_gram2312_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2312_run16_eq : (box17503_14_gram2312_run8.bind (run row17503Orientation.signs 8 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a8)) = box17503_14_gram2312_run16 := by decide +kernel

private def box17503_14_gram2312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2312_run16.bind (run row17503Orientation.signs 8 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251))).map Grid.toRows)
private def box17503_14_gram2312_run24 : Option (Grid 11) := box17503_14_gram2312_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2312_run24_eq : (box17503_14_gram2312_run16.bind (run row17503Orientation.signs 8 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251)) = box17503_14_gram2312_run24 := by decide +kernel

private def box17503_14_gram2312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2312_run24.bind (run row17503Orientation.signs 8 0x9052504292712130321097a895a84296))).map Grid.toRows)
private def box17503_14_gram2312_run32 : Option (Grid 11) := box17503_14_gram2312_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2312_run32_eq : (box17503_14_gram2312_run24.bind (run row17503Orientation.signs 8 0x9052504292712130321097a895a84296)) = box17503_14_gram2312_run32 := by decide +kernel

private theorem box17503_14_gram2312_run : box17503_14_gram2310_right.bind (run row17503Orientation.signs 40 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a853a891a851a850a886a784a354a3605287a184a150a1a3814381a08184318031) = box17503_14_gram2312_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a853a891a851a850a886a784a354a3605287a184a150a1a3814381a08184318031 box17503_14_gram2312_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a853a891a851a850a886a784a354a36052 box17503_14_gram2312_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a8 box17503_14_gram2312_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251 box17503_14_gram2312_run24_eq (box17503_14_gram2312_run32_eq))))

def box17503_14_gram2312 : Tree 11 := .close 40 0x9052504292712130321097a895a8429654a392a37183a943938190814351a251725142513251903164802150a31075a853a891a851a850a886a784a354a3605287a184a150a1a3814381a08184318031
private theorem box17503_14_gram2312_checked : box17503_14_gram2312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2310_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2312_run (by decide +kernel)

def box17503_14_gram2310 : Tree 11 := .split 9 0x91a495a39381a94153a891a887a140a1a081 1 8 (164730420639040) box17503_14_gram2311 box17503_14_gram2312
private theorem box17503_14_gram2310_checked : box17503_14_gram2310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2309_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2310_run box17503_14_gram2310_left_eq box17503_14_gram2310_right_eq box17503_14_gram2311_checked box17503_14_gram2312_checked

private def box17503_14_gram2313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2309_right.bind (run row17503Orientation.signs 8 0x95434381903193a884a554a1a94153a891a851a8))).map Grid.toRows)
private def box17503_14_gram2313_run0 : Option (Grid 11) := box17503_14_gram2313_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2313_run0_eq : (box17503_14_gram2309_right.bind (run row17503Orientation.signs 8 0x95434381903193a884a554a1a94153a891a851a8)) = box17503_14_gram2313_run0 := by decide +kernel

private def box17503_14_gram2313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2313_run0.bind (run row17503Orientation.signs 2 0x95434381))).map Grid.toRows)
private def box17503_14_gram2313_run8 : Option (Grid 11) := box17503_14_gram2313_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2313_run8_eq : (box17503_14_gram2313_run0.bind (run row17503Orientation.signs 2 0x95434381)) = box17503_14_gram2313_run8 := by decide +kernel

private theorem box17503_14_gram2313_run : box17503_14_gram2309_right.bind (run row17503Orientation.signs 10 0x95434381903193a884a554a1a94153a891a851a8) = box17503_14_gram2313_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x95434381903193a884a554a1a94153a891a851a8 box17503_14_gram2313_run0_eq (box17503_14_gram2313_run8_eq)

private def box17503_14_gram2313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2313_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2313_left : Option (Grid 11) := box17503_14_gram2313_leftRows.map Grid.ofRows
private theorem box17503_14_gram2313_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2313_run8 0 0 1 8 (164730420639040) false = box17503_14_gram2313_left := by decide +kernel

private def box17503_14_gram2313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2313_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2313_right : Option (Grid 11) := box17503_14_gram2313_rightRows.map Grid.ofRows
private theorem box17503_14_gram2313_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2313_run8 0 0 1 8 (164730420639040) true = box17503_14_gram2313_right := by decide +kernel

private def box17503_14_gram2314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2313_left.bind (run row17503Orientation.signs 8 0x8295a285928582a08295a285928595a893a882959285a94382a0a251215095a893a851a4a9436052438193a851a850a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram2314_run0 : Option (Grid 11) := box17503_14_gram2314_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2314_run0_eq : (box17503_14_gram2313_left.bind (run row17503Orientation.signs 8 0x8295a285928582a08295a285928595a893a882959285a94382a0a251215095a893a851a4a9436052438193a851a850a8a94384a1a3814381a0818031)) = box17503_14_gram2314_run0 := by decide +kernel

private def box17503_14_gram2314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2314_run0.bind (run row17503Orientation.signs 8 0x8295a285928582a08295a285928595a893a882959285a94382a0a251215095a893a851a4a9436052438193a8))).map Grid.toRows)
private def box17503_14_gram2314_run8 : Option (Grid 11) := box17503_14_gram2314_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2314_run8_eq : (box17503_14_gram2314_run0.bind (run row17503Orientation.signs 8 0x8295a285928582a08295a285928595a893a882959285a94382a0a251215095a893a851a4a9436052438193a8)) = box17503_14_gram2314_run8 := by decide +kernel

private def box17503_14_gram2314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2314_run8.bind (run row17503Orientation.signs 8 0x8295a285928582a08295a285928595a893a882959285a94382a0a251))).map Grid.toRows)
private def box17503_14_gram2314_run16 : Option (Grid 11) := box17503_14_gram2314_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2314_run16_eq : (box17503_14_gram2314_run8.bind (run row17503Orientation.signs 8 0x8295a285928582a08295a285928595a893a882959285a94382a0a251)) = box17503_14_gram2314_run16 := by decide +kernel

private def box17503_14_gram2314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2314_run16.bind (run row17503Orientation.signs 6 0x8295a285928582a08295a285))).map Grid.toRows)
private def box17503_14_gram2314_run24 : Option (Grid 11) := box17503_14_gram2314_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2314_run24_eq : (box17503_14_gram2314_run16.bind (run row17503Orientation.signs 6 0x8295a285928582a08295a285)) = box17503_14_gram2314_run24 := by decide +kernel

private theorem box17503_14_gram2314_run : box17503_14_gram2313_left.bind (run row17503Orientation.signs 30 0x8295a285928582a08295a285928595a893a882959285a94382a0a251215095a893a851a4a9436052438193a851a850a8a94384a1a3814381a0818031) = box17503_14_gram2314_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8295a285928582a08295a285928595a893a882959285a94382a0a251215095a893a851a4a9436052438193a851a850a8a94384a1a3814381a0818031 box17503_14_gram2314_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8295a285928582a08295a285928595a893a882959285a94382a0a251215095a893a851a4a9436052438193a8 box17503_14_gram2314_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8295a285928582a08295a285928595a893a882959285a94382a0a251 box17503_14_gram2314_run16_eq (box17503_14_gram2314_run24_eq)))

private def box17503_14_gram2314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2314_run24 0 0 1 10 (169844946527899) false).map Grid.toRows)
private def box17503_14_gram2314_left : Option (Grid 11) := box17503_14_gram2314_leftRows.map Grid.ofRows
private theorem box17503_14_gram2314_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2314_run24 0 0 1 10 (169844946527899) false = box17503_14_gram2314_left := by decide +kernel

private def box17503_14_gram2314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2314_run24 0 0 1 10 (169844946527899) true).map Grid.toRows)
private def box17503_14_gram2314_right : Option (Grid 11) := box17503_14_gram2314_rightRows.map Grid.ofRows
private theorem box17503_14_gram2314_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2314_run24 0 0 1 10 (169844946527899) true = box17503_14_gram2314_right := by decide +kernel

private def box17503_14_gram2315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2314_left.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a1438182a097a895a893a853a851a850a851a487a3a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2315_run0 : Option (Grid 11) := box17503_14_gram2315_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2315_run0_eq : (box17503_14_gram2314_left.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a1438182a097a895a893a853a851a850a851a487a3a94384a154a140a1a381a081a251)) = box17503_14_gram2315_run0 := by decide +kernel

private def box17503_14_gram2315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2315_run0.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a1438182a097a895a893a853a851a850a851a4))).map Grid.toRows)
private def box17503_14_gram2315_run8 : Option (Grid 11) := box17503_14_gram2315_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2315_run8_eq : (box17503_14_gram2315_run0.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a1438182a097a895a893a853a851a850a851a4)) = box17503_14_gram2315_run8 := by decide +kernel

private def box17503_14_gram2315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2315_run8.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a14381))).map Grid.toRows)
private def box17503_14_gram2315_run16 : Option (Grid 11) := box17503_14_gram2315_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2315_run16_eq : (box17503_14_gram2315_run8.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a14381)) = box17503_14_gram2315_run16 := by decide +kernel

private def box17503_14_gram2315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2315_run16.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a697))).map Grid.toRows)
private def box17503_14_gram2315_run24 : Option (Grid 11) := box17503_14_gram2315_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2315_run24_eq : (box17503_14_gram2315_run16.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a697)) = box17503_14_gram2315_run24 := by decide +kernel

private def box17503_14_gram2315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2315_run24.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052))).map Grid.toRows)
private def box17503_14_gram2315_run32 : Option (Grid 11) := box17503_14_gram2315_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2315_run32_eq : (box17503_14_gram2315_run24.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052)) = box17503_14_gram2315_run32 := by decide +kernel

private def box17503_14_gram2315_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2315_run32.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a8))).map Grid.toRows)
private def box17503_14_gram2315_run40 : Option (Grid 11) := box17503_14_gram2315_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2315_run40_eq : (box17503_14_gram2315_run32.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a8)) = box17503_14_gram2315_run40 := by decide +kernel

private def box17503_14_gram2315_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2315_run40.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a2802180))).map Grid.toRows)
private def box17503_14_gram2315_run48 : Option (Grid 11) := box17503_14_gram2315_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2315_run48_eq : (box17503_14_gram2315_run40.bind (run row17503Orientation.signs 8 0x8143439292a142a143818490a2802180)) = box17503_14_gram2315_run48 := by decide +kernel

private theorem box17503_14_gram2315_run : box17503_14_gram2314_left.bind (run row17503Orientation.signs 56 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a1438182a097a895a893a853a851a850a851a487a3a94384a154a140a1a381a081a251) = box17503_14_gram2315_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a1438182a097a895a893a853a851a850a851a487a3a94384a154a140a1a381a081a251 box17503_14_gram2315_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a1438182a097a895a893a853a851a850a851a4 box17503_14_gram2315_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a14381 box17503_14_gram2315_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a697 box17503_14_gram2315_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052 box17503_14_gram2315_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x8143439292a142a143818490a28021808240324042309130213082a932a993a8 box17503_14_gram2315_run40_eq (box17503_14_gram2315_run48_eq))))))

def box17503_14_gram2315 : Tree 11 := .close 56 0x8143439292a142a143818490a28021808240324042309130213082a932a993a840984296a285928591a4a94390439052425182a0648064a995a893a886a7a6978295a2859285a9435043605254a1438182a097a895a893a853a851a850a851a487a3a94384a154a140a1a381a081a251
private theorem box17503_14_gram2315_checked : box17503_14_gram2315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2314_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2315_run (by decide +kernel)

private def box17503_14_gram2316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2314_right.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a895a875a851a850a886a791a451a487a37183a94387a184a140a1a381a081a031))).map Grid.toRows)
private def box17503_14_gram2316_run0 : Option (Grid 11) := box17503_14_gram2316_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2316_run0_eq : (box17503_14_gram2314_right.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a895a875a851a850a886a791a451a487a37183a94387a184a140a1a381a081a031)) = box17503_14_gram2316_run0 := by decide +kernel

private def box17503_14_gram2316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2316_run0.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a895a875a851a850a886a791a451a487a3))).map Grid.toRows)
private def box17503_14_gram2316_run8 : Option (Grid 11) := box17503_14_gram2316_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2316_run8_eq : (box17503_14_gram2316_run0.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a895a875a851a850a886a791a451a487a3)) = box17503_14_gram2316_run8 := by decide +kernel

private def box17503_14_gram2316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2316_run8.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a8))).map Grid.toRows)
private def box17503_14_gram2316_run16 : Option (Grid 11) := box17503_14_gram2316_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2316_run16_eq : (box17503_14_gram2316_run8.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a8)) = box17503_14_gram2316_run16 := by decide +kernel

private def box17503_14_gram2316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2316_run16.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a943904390524381))).map Grid.toRows)
private def box17503_14_gram2316_run24 : Option (Grid 11) := box17503_14_gram2316_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2316_run24_eq : (box17503_14_gram2316_run16.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a943904390524381)) = box17503_14_gram2316_run24 := by decide +kernel

private def box17503_14_gram2316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2316_run24.bind (run row17503Orientation.signs 8 0xa291a2419231a921a280918021808240324042302130))).map Grid.toRows)
private def box17503_14_gram2316_run32 : Option (Grid 11) := box17503_14_gram2316_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2316_run32_eq : (box17503_14_gram2316_run24.bind (run row17503Orientation.signs 8 0xa291a2419231a921a280918021808240324042302130)) = box17503_14_gram2316_run32 := by decide +kernel

private def box17503_14_gram2316_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2316_run32.bind (run row17503Orientation.signs 3 0xa291a2419231))).map Grid.toRows)
private def box17503_14_gram2316_run40 : Option (Grid 11) := box17503_14_gram2316_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2316_run40_eq : (box17503_14_gram2316_run32.bind (run row17503Orientation.signs 3 0xa291a2419231)) = box17503_14_gram2316_run40 := by decide +kernel

private theorem box17503_14_gram2316_run : box17503_14_gram2314_right.bind (run row17503Orientation.signs 43 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a895a875a851a850a886a791a451a487a37183a94387a184a140a1a381a081a031) = box17503_14_gram2316_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a895a875a851a850a886a791a451a487a37183a94387a184a140a1a381a081a031 box17503_14_gram2316_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a895a875a851a850a886a791a451a487a3 box17503_14_gram2316_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a8 box17503_14_gram2316_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a943904390524381 box17503_14_gram2316_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a2419231a921a280918021808240324042302130 box17503_14_gram2316_run32_eq (box17503_14_gram2316_run40_eq)))))

def box17503_14_gram2316 : Tree 11 := .close 43 0xa291a2419231a921a28091802180824032404230213032a84296829592a3a9439043905243819271a2517251425182a06480215097a895a875a851a850a886a791a451a487a37183a94387a184a140a1a381a081a031
private theorem box17503_14_gram2316_checked : box17503_14_gram2316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2314_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2316_run (by decide +kernel)

def box17503_14_gram2314 : Tree 11 := .split 30 0x8295a285928582a08295a285928595a893a882959285a94382a0a251215095a893a851a4a9436052438193a851a850a8a94384a1a3814381a0818031 1 10 (169844946527899) box17503_14_gram2315 box17503_14_gram2316
private theorem box17503_14_gram2314_checked : box17503_14_gram2314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2313_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2314_run box17503_14_gram2314_left_eq box17503_14_gram2314_right_eq box17503_14_gram2315_checked box17503_14_gram2316_checked

private def box17503_14_gram2317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2313_right.bind (run row17503Orientation.signs 8 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381215097a893a853a851a850a887a384a3a94387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram2317_run0 : Option (Grid 11) := box17503_14_gram2317_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2317_run0_eq : (box17503_14_gram2313_right.bind (run row17503Orientation.signs 8 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381215097a893a853a851a850a887a384a3a94387a184a140a1a3814381a0818031)) = box17503_14_gram2317_run0 := by decide +kernel

private def box17503_14_gram2317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2317_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381215097a893a853a851a850a887a384a3))).map Grid.toRows)
private def box17503_14_gram2317_run8 : Option (Grid 11) := box17503_14_gram2317_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2317_run8_eq : (box17503_14_gram2317_run0.bind (run row17503Orientation.signs 8 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381215097a893a853a851a850a887a384a3)) = box17503_14_gram2317_run8 := by decide +kernel

private def box17503_14_gram2317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2317_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381))).map Grid.toRows)
private def box17503_14_gram2317_run16 : Option (Grid 11) := box17503_14_gram2317_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2317_run16_eq : (box17503_14_gram2317_run8.bind (run row17503Orientation.signs 8 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381)) = box17503_14_gram2317_run16 := by decide +kernel

private def box17503_14_gram2317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2317_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924354a14381324093a8429684a392a3a943a2514251648021503210))).map Grid.toRows)
private def box17503_14_gram2317_run24 : Option (Grid 11) := box17503_14_gram2317_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2317_run24_eq : (box17503_14_gram2317_run16.bind (run row17503Orientation.signs 8 0x3210325421544293924354a14381324093a8429684a392a3a943a2514251648021503210)) = box17503_14_gram2317_run24 := by decide +kernel

private def box17503_14_gram2317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2317_run24.bind (run row17503Orientation.signs 8 0x3210325421544293924354a14381324093a84296))).map Grid.toRows)
private def box17503_14_gram2317_run32 : Option (Grid 11) := box17503_14_gram2317_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2317_run32_eq : (box17503_14_gram2317_run24.bind (run row17503Orientation.signs 8 0x3210325421544293924354a14381324093a84296)) = box17503_14_gram2317_run32 := by decide +kernel

private def box17503_14_gram2317_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2317_run32.bind (run row17503Orientation.signs 2 0x32103254))).map Grid.toRows)
private def box17503_14_gram2317_run40 : Option (Grid 11) := box17503_14_gram2317_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2317_run40_eq : (box17503_14_gram2317_run32.bind (run row17503Orientation.signs 2 0x32103254)) = box17503_14_gram2317_run40 := by decide +kernel

private theorem box17503_14_gram2317_run : box17503_14_gram2313_right.bind (run row17503Orientation.signs 42 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381215097a893a853a851a850a887a384a3a94387a184a140a1a3814381a0818031) = box17503_14_gram2317_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381215097a893a853a851a850a887a384a3a94387a184a140a1a3814381a0818031 box17503_14_gram2317_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381215097a893a853a851a850a887a384a3 box17503_14_gram2317_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381 box17503_14_gram2317_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x3210325421544293924354a14381324093a8429684a392a3a943a2514251648021503210 box17503_14_gram2317_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x3210325421544293924354a14381324093a84296 box17503_14_gram2317_run32_eq (box17503_14_gram2317_run40_eq)))))

def box17503_14_gram2317 : Tree 11 := .close 42 0x3210325421544293924354a14381324093a8429684a392a3a943a251425164802150321093a886a7a69751a4a943605254a14381215097a893a853a851a850a887a384a3a94387a184a140a1a3814381a0818031
private theorem box17503_14_gram2317_checked : box17503_14_gram2317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2313_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2317_run (by decide +kernel)

def box17503_14_gram2313 : Tree 11 := .split 10 0x95434381903193a884a554a1a94153a891a851a8 1 8 (164730420639040) box17503_14_gram2314 box17503_14_gram2317
private theorem box17503_14_gram2313_checked : box17503_14_gram2313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2309_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2313_run box17503_14_gram2313_left_eq box17503_14_gram2313_right_eq box17503_14_gram2314_checked box17503_14_gram2317_checked

def box17503_14_gram2309 : Tree 11 := .split 13 0x50a191a451a454a1a941a31091a851a851a487a184a1a081a031 8 10 (-65054350993799) box17503_14_gram2310 box17503_14_gram2313
theorem box17503_14_gram2309_checked : box17503_14_gram2309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2291_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2309_run box17503_14_gram2309_left_eq box17503_14_gram2309_right_eq box17503_14_gram2310_checked box17503_14_gram2313_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
