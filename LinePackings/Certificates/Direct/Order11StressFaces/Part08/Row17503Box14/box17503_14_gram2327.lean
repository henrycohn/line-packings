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
private def box17503_14_gram2327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2275_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a94191a451a4a18354a1a941a31091a891a451a4a18387a1a981a081a371a031))).map Grid.toRows)
private def box17503_14_gram2327_run0 : Option (Grid 11) := box17503_14_gram2327_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2327_run0_eq : (box17503_14_gram2275_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a94191a451a4a18354a1a941a31091a891a451a4a18387a1a981a081a371a031)) = box17503_14_gram2327_run0 := by decide +kernel

private def box17503_14_gram2327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2327_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a94191a451a4a18354a1a941a31091a8))).map Grid.toRows)
private def box17503_14_gram2327_run8 : Option (Grid 11) := box17503_14_gram2327_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2327_run8_eq : (box17503_14_gram2327_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a94191a451a4a18354a1a941a31091a8)) = box17503_14_gram2327_run8 := by decide +kernel

private def box17503_14_gram2327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2327_run8.bind (run row17503Orientation.signs 3 0x91a451a454a1))).map Grid.toRows)
private def box17503_14_gram2327_run16 : Option (Grid 11) := box17503_14_gram2327_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2327_run16_eq : (box17503_14_gram2327_run8.bind (run row17503Orientation.signs 3 0x91a451a454a1)) = box17503_14_gram2327_run16 := by decide +kernel

private theorem box17503_14_gram2327_run : box17503_14_gram2275_right.bind (run row17503Orientation.signs 19 0x91a451a454a1a94191a451a4a18354a1a941a31091a891a451a4a18387a1a981a081a371a031) = box17503_14_gram2327_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a451a454a1a94191a451a4a18354a1a941a31091a891a451a4a18387a1a981a081a371a031 box17503_14_gram2327_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a451a454a1a94191a451a4a18354a1a941a31091a8 box17503_14_gram2327_run8_eq (box17503_14_gram2327_run16_eq))

private def box17503_14_gram2327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2327_run16 0 0 8 10 (-77382656350752) false).map Grid.toRows)
private def box17503_14_gram2327_left : Option (Grid 11) := box17503_14_gram2327_leftRows.map Grid.ofRows
private theorem box17503_14_gram2327_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2327_run16 0 0 8 10 (-77382656350752) false = box17503_14_gram2327_left := by decide +kernel

private def box17503_14_gram2327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2327_run16 0 0 8 10 (-77382656350752) true).map Grid.toRows)
private def box17503_14_gram2327_right : Option (Grid 11) := box17503_14_gram2327_rightRows.map Grid.ofRows
private theorem box17503_14_gram2327_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2327_run16 0 0 8 10 (-77382656350752) true = box17503_14_gram2327_right := by decide +kernel

private def box17503_14_gram2328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2327_left.bind (run row17503Orientation.signs 1 0x83a1))).map Grid.toRows)
private def box17503_14_gram2328_run0 : Option (Grid 11) := box17503_14_gram2328_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2328_run0_eq : (box17503_14_gram2327_left.bind (run row17503Orientation.signs 1 0x83a1)) = box17503_14_gram2328_run0 := by decide +kernel

private theorem box17503_14_gram2328_run : box17503_14_gram2327_left.bind (run row17503Orientation.signs 1 0x83a1) = box17503_14_gram2328_run0 :=
  box17503_14_gram2328_run0_eq

def box17503_14_gram2328 : Tree 11 := .close 1 0x83a1
private theorem box17503_14_gram2328_checked : box17503_14_gram2328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2327_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2328_run (by decide +kernel)

private def box17503_14_gram2329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2327_right.bind (run row17503Orientation.signs 8 0x51a454a1503164a953a85198a391a94193a891a861a8))).map Grid.toRows)
private def box17503_14_gram2329_run0 : Option (Grid 11) := box17503_14_gram2329_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2329_run0_eq : (box17503_14_gram2327_right.bind (run row17503Orientation.signs 8 0x51a454a1503164a953a85198a391a94193a891a861a8)) = box17503_14_gram2329_run0 := by decide +kernel

private def box17503_14_gram2329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2329_run0.bind (run row17503Orientation.signs 3 0x51a454a15031))).map Grid.toRows)
private def box17503_14_gram2329_run8 : Option (Grid 11) := box17503_14_gram2329_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2329_run8_eq : (box17503_14_gram2329_run0.bind (run row17503Orientation.signs 3 0x51a454a15031)) = box17503_14_gram2329_run8 := by decide +kernel

private theorem box17503_14_gram2329_run : box17503_14_gram2327_right.bind (run row17503Orientation.signs 11 0x51a454a1503164a953a85198a391a94193a891a861a8) = box17503_14_gram2329_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x51a454a1503164a953a85198a391a94193a891a861a8 box17503_14_gram2329_run0_eq (box17503_14_gram2329_run8_eq)

private def box17503_14_gram2329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2329_run8 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram2329_left : Option (Grid 11) := box17503_14_gram2329_leftRows.map Grid.ofRows
private theorem box17503_14_gram2329_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2329_run8 0 0 1 8 (176708850399454) false = box17503_14_gram2329_left := by decide +kernel

private def box17503_14_gram2329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2329_run8 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram2329_right : Option (Grid 11) := box17503_14_gram2329_rightRows.map Grid.ofRows
private theorem box17503_14_gram2329_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2329_run8 0 0 1 8 (176708850399454) true = box17503_14_gram2329_right := by decide +kernel

private def box17503_14_gram2330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2329_left.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941a03191a4619487a3a1836480a310a03186a75198718384a140a18491a0818031))).map Grid.toRows)
private def box17503_14_gram2330_run0 : Option (Grid 11) := box17503_14_gram2330_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2330_run0_eq : (box17503_14_gram2329_left.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941a03191a4619487a3a1836480a310a03186a75198718384a140a18491a0818031)) = box17503_14_gram2330_run0 := by decide +kernel

private def box17503_14_gram2330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2330_run0.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941a03191a4619487a3a1836480a310a031))).map Grid.toRows)
private def box17503_14_gram2330_run8 : Option (Grid 11) := box17503_14_gram2330_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2330_run8_eq : (box17503_14_gram2330_run0.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941a03191a4619487a3a1836480a310a031)) = box17503_14_gram2330_run8 := by decide +kernel

private def box17503_14_gram2330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2330_run8.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941))).map Grid.toRows)
private def box17503_14_gram2330_run16 : Option (Grid 11) := box17503_14_gram2330_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2330_run16_eq : (box17503_14_gram2330_run8.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941)) = box17503_14_gram2330_run16 := by decide +kernel

private def box17503_14_gram2330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2330_run16.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a8))).map Grid.toRows)
private def box17503_14_gram2330_run24 : Option (Grid 11) := box17503_14_gram2330_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2330_run24_eq : (box17503_14_gram2330_run16.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a8)) = box17503_14_gram2330_run24 := by decide +kernel

private def box17503_14_gram2330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2330_run24.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194))).map Grid.toRows)
private def box17503_14_gram2330_run32 : Option (Grid 11) := box17503_14_gram2330_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2330_run32_eq : (box17503_14_gram2330_run24.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194)) = box17503_14_gram2330_run32 := by decide +kernel

private def box17503_14_gram2330_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2330_run32.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671))).map Grid.toRows)
private def box17503_14_gram2330_run40 : Option (Grid 11) := box17503_14_gram2330_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2330_run40_eq : (box17503_14_gram2330_run32.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194608443818671)) = box17503_14_gram2330_run40 := by decide +kernel

private def box17503_14_gram2330_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2330_run40.bind (run row17503Orientation.signs 2 0x61948671))).map Grid.toRows)
private def box17503_14_gram2330_run48 : Option (Grid 11) := box17503_14_gram2330_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2330_run48_eq : (box17503_14_gram2330_run40.bind (run row17503Orientation.signs 2 0x61948671)) = box17503_14_gram2330_run48 := by decide +kernel

private theorem box17503_14_gram2330_run : box17503_14_gram2329_left.bind (run row17503Orientation.signs 50 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941a03191a4619487a3a1836480a310a03186a75198718384a140a18491a0818031) = box17503_14_gram2330_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941a03191a4619487a3a1836480a310a03186a75198718384a140a18491a0818031 box17503_14_gram2330_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941a03191a4619487a3a1836480a310a031 box17503_14_gram2330_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941 box17503_14_gram2330_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a8 box17503_14_gram2330_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194 box17503_14_gram2330_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x6194867164806194867164806194608443818671 box17503_14_gram2330_run40_eq (box17503_14_gram2330_run48_eq))))))

private def box17503_14_gram2330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2330_run48 0 0 8 10 (-65054350993799) false).map Grid.toRows)
private def box17503_14_gram2330_left : Option (Grid 11) := box17503_14_gram2330_leftRows.map Grid.ofRows
private theorem box17503_14_gram2330_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2330_run48 0 0 8 10 (-65054350993799) false = box17503_14_gram2330_left := by decide +kernel

private def box17503_14_gram2330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2330_run48 0 0 8 10 (-65054350993799) true).map Grid.toRows)
private def box17503_14_gram2330_right : Option (Grid 11) := box17503_14_gram2330_rightRows.map Grid.ofRows
private theorem box17503_14_gram2330_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2330_run48 0 0 8 10 (-65054350993799) true = box17503_14_gram2330_right := by decide +kernel

private def box17503_14_gram2331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2330_left.bind (run row17503Orientation.signs 8 0x321032a8219882a592a382a3a293a253a251a9413240a31093a853a891a8429640a1a981a0816480))).map Grid.toRows)
private def box17503_14_gram2331_run0 : Option (Grid 11) := box17503_14_gram2331_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2331_run0_eq : (box17503_14_gram2330_left.bind (run row17503Orientation.signs 8 0x321032a8219882a592a382a3a293a253a251a9413240a31093a853a891a8429640a1a981a0816480)) = box17503_14_gram2331_run0 := by decide +kernel

private def box17503_14_gram2331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2331_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a592a382a3a293a253a251a9413240a310))).map Grid.toRows)
private def box17503_14_gram2331_run8 : Option (Grid 11) := box17503_14_gram2331_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2331_run8_eq : (box17503_14_gram2331_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a592a382a3a293a253a251a9413240a310)) = box17503_14_gram2331_run8 := by decide +kernel

private def box17503_14_gram2331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2331_run8.bind (run row17503Orientation.signs 4 0x321032a8219882a5))).map Grid.toRows)
private def box17503_14_gram2331_run16 : Option (Grid 11) := box17503_14_gram2331_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2331_run16_eq : (box17503_14_gram2331_run8.bind (run row17503Orientation.signs 4 0x321032a8219882a5)) = box17503_14_gram2331_run16 := by decide +kernel

private theorem box17503_14_gram2331_run : box17503_14_gram2330_left.bind (run row17503Orientation.signs 20 0x321032a8219882a592a382a3a293a253a251a9413240a31093a853a891a8429640a1a981a0816480) = box17503_14_gram2331_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a8219882a592a382a3a293a253a251a9413240a31093a853a891a8429640a1a981a0816480 box17503_14_gram2331_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a8219882a592a382a3a293a253a251a9413240a310 box17503_14_gram2331_run8_eq (box17503_14_gram2331_run16_eq))

def box17503_14_gram2331 : Tree 11 := .close 20 0x321032a8219882a592a382a3a293a253a251a9413240a31093a853a891a8429640a1a981a0816480
private theorem box17503_14_gram2331_checked : box17503_14_gram2331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2330_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2331_run (by decide +kernel)

private def box17503_14_gram2332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2330_right.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a143819271a2517251a9416480215097a875a853a891a851a850a887a384a38671))).map Grid.toRows)
private def box17503_14_gram2332_run0 : Option (Grid 11) := box17503_14_gram2332_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2332_run0_eq : (box17503_14_gram2330_right.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a143819271a2517251a9416480215097a875a853a891a851a850a887a384a38671)) = box17503_14_gram2332_run0 := by decide +kernel

private def box17503_14_gram2332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2332_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a143819271a2517251a9416480215097a8))).map Grid.toRows)
private def box17503_14_gram2332_run8 : Option (Grid 11) := box17503_14_gram2332_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2332_run8_eq : (box17503_14_gram2332_run0.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a143819271a2517251a9416480215097a8)) = box17503_14_gram2332_run8 := by decide +kernel

private def box17503_14_gram2332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2332_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a1))).map Grid.toRows)
private def box17503_14_gram2332_run16 : Option (Grid 11) := box17503_14_gram2332_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2332_run16_eq : (box17503_14_gram2332_run8.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a1)) = box17503_14_gram2332_run16 := by decide +kernel

private def box17503_14_gram2332_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2332_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251))).map Grid.toRows)
private def box17503_14_gram2332_run24 : Option (Grid 11) := box17503_14_gram2332_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2332_run24_eq : (box17503_14_gram2332_run16.bind (run row17503Orientation.signs 8 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251)) = box17503_14_gram2332_run24 := by decide +kernel

private def box17503_14_gram2332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2332_run24.bind (run row17503Orientation.signs 6 0x321032a882a5a28521a482a3))).map Grid.toRows)
private def box17503_14_gram2332_run32 : Option (Grid 11) := box17503_14_gram2332_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2332_run32_eq : (box17503_14_gram2332_run24.bind (run row17503Orientation.signs 6 0x321032a882a5a28521a482a3)) = box17503_14_gram2332_run32 := by decide +kernel

private theorem box17503_14_gram2332_run : box17503_14_gram2330_right.bind (run row17503Orientation.signs 38 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a143819271a2517251a9416480215097a875a853a891a851a850a887a384a38671) = box17503_14_gram2332_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a143819271a2517251a9416480215097a875a853a891a851a850a887a384a38671 box17503_14_gram2332_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a143819271a2517251a9416480215097a8 box17503_14_gram2332_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a1 box17503_14_gram2332_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251 box17503_14_gram2332_run24_eq (box17503_14_gram2332_run32_eq))))

def box17503_14_gram2332 : Tree 11 := .close 38 0x321032a882a5a28521a482a3a2934293a2534253924354a143814251a941324093a8429691a451a484a354a143819271a2517251a9416480215097a875a853a891a851a850a887a384a38671
private theorem box17503_14_gram2332_checked : box17503_14_gram2332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2330_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2332_run (by decide +kernel)

def box17503_14_gram2330 : Tree 11 := .split 50 0x6194867164806194867164806194608443818671927172514251648097a891a451a46194605275a154a184918671a941648050a891a451a4718384a154a140a18671a941a03191a4619487a3a1836480a310a03186a75198718384a140a18491a0818031 8 10 (-65054350993799) box17503_14_gram2331 box17503_14_gram2332
private theorem box17503_14_gram2330_checked : box17503_14_gram2330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2329_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2330_run box17503_14_gram2330_left_eq box17503_14_gram2330_right_eq box17503_14_gram2331_checked box17503_14_gram2332_checked

private def box17503_14_gram2333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2329_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_14_gram2333_run0 : Option (Grid 11) := box17503_14_gram2333_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2333_run0_eq : (box17503_14_gram2329_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_14_gram2333_run0 := by decide +kernel

private theorem box17503_14_gram2333_run : box17503_14_gram2329_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_14_gram2333_run0 :=
  box17503_14_gram2333_run0_eq

def box17503_14_gram2333 : Tree 11 := .close 1 0x8051
private theorem box17503_14_gram2333_checked : box17503_14_gram2333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2329_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2333_run (by decide +kernel)

def box17503_14_gram2329 : Tree 11 := .split 11 0x51a454a1503164a953a85198a391a94193a891a861a8 1 8 (176708850399454) box17503_14_gram2330 box17503_14_gram2333
private theorem box17503_14_gram2329_checked : box17503_14_gram2329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2327_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2329_run box17503_14_gram2329_left_eq box17503_14_gram2329_right_eq box17503_14_gram2330_checked box17503_14_gram2333_checked

def box17503_14_gram2327 : Tree 11 := .split 19 0x91a451a454a1a94191a451a4a18354a1a941a31091a891a451a4a18387a1a981a081a371a031 8 10 (-77382656350752) box17503_14_gram2328 box17503_14_gram2329
theorem box17503_14_gram2327_checked : box17503_14_gram2327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2275_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2327_run box17503_14_gram2327_left_eq box17503_14_gram2327_right_eq box17503_14_gram2328_checked box17503_14_gram2329_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
