module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box14.Bounds

/-! # Gram checks for row 29675 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram2_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_14_gram36_run0 : Option (Grid 12) := box29675_14_gram36_run0Rows.map Grid.ofRows
private theorem box29675_14_gram36_run0_eq : (box29675_14_gram2_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_14_gram36_run0 := by decide +kernel

private theorem box29675_14_gram36_run : box29675_14_gram2_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_14_gram36_run0 :=
  box29675_14_gram36_run0_eq

private def box29675_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram36_run0 0 0 1 8 (-70997261690285) false).map Grid.toRows)
private def box29675_14_gram36_left : Option (Grid 12) := box29675_14_gram36_leftRows.map Grid.ofRows
private theorem box29675_14_gram36_left_eq : splitChild? row29675Orientation.signs box29675_14_gram36_run0 0 0 1 8 (-70997261690285) false = box29675_14_gram36_left := by decide +kernel

private def box29675_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram36_run0 0 0 1 8 (-70997261690285) true).map Grid.toRows)
private def box29675_14_gram36_right : Option (Grid 12) := box29675_14_gram36_rightRows.map Grid.ofRows
private theorem box29675_14_gram36_right_eq : splitChild? row29675Orientation.signs box29675_14_gram36_run0 0 0 1 8 (-70997261690285) true = box29675_14_gram36_right := by decide +kernel

private def box29675_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram36_left.bind (run row29675Orientation.signs 6 0xb1857082b891908180318310))).map Grid.toRows)
private def box29675_14_gram37_run0 : Option (Grid 12) := box29675_14_gram37_run0Rows.map Grid.ofRows
private theorem box29675_14_gram37_run0_eq : (box29675_14_gram36_left.bind (run row29675Orientation.signs 6 0xb1857082b891908180318310)) = box29675_14_gram37_run0 := by decide +kernel

private theorem box29675_14_gram37_run : box29675_14_gram36_left.bind (run row29675Orientation.signs 6 0xb1857082b891908180318310) = box29675_14_gram37_run0 :=
  box29675_14_gram37_run0_eq

private def box29675_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram37_run0 0 0 0 8 (154351553117768) false).map Grid.toRows)
private def box29675_14_gram37_left : Option (Grid 12) := box29675_14_gram37_leftRows.map Grid.ofRows
private theorem box29675_14_gram37_left_eq : splitChild? row29675Orientation.signs box29675_14_gram37_run0 0 0 0 8 (154351553117768) false = box29675_14_gram37_left := by decide +kernel

private def box29675_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram37_run0 0 0 0 8 (154351553117768) true).map Grid.toRows)
private def box29675_14_gram37_right : Option (Grid 12) := box29675_14_gram37_rightRows.map Grid.ofRows
private theorem box29675_14_gram37_right_eq : splitChild? row29675Orientation.signs box29675_14_gram37_run0 0 0 0 8 (154351553117768) true = box29675_14_gram37_right := by decide +kernel

private theorem box29675_14_gram38_run : box29675_14_gram37_left.bind (run row29675Orientation.signs 0 0x0) = box29675_14_gram37_left :=
  run_from_zero row29675Orientation.signs 0 box29675_14_gram37_left

private def box29675_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram37_left 0 0 0 8 (135105983668152) false).map Grid.toRows)
private def box29675_14_gram38_left : Option (Grid 12) := box29675_14_gram38_leftRows.map Grid.ofRows
private theorem box29675_14_gram38_left_eq : splitChild? row29675Orientation.signs box29675_14_gram37_left 0 0 0 8 (135105983668152) false = box29675_14_gram38_left := by decide +kernel

private def box29675_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram37_left 0 0 0 8 (135105983668152) true).map Grid.toRows)
private def box29675_14_gram38_right : Option (Grid 12) := box29675_14_gram38_rightRows.map Grid.ofRows
private theorem box29675_14_gram38_right_eq : splitChild? row29675Orientation.signs box29675_14_gram37_left 0 0 0 8 (135105983668152) true = box29675_14_gram38_right := by decide +kernel

private theorem box29675_14_gram39_run : box29675_14_gram38_left.bind (run row29675Orientation.signs 0 0x0) = box29675_14_gram38_left :=
  run_from_zero row29675Orientation.signs 0 box29675_14_gram38_left

private def box29675_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram38_left 0 0 1 8 (-86196905223335) false).map Grid.toRows)
private def box29675_14_gram39_left : Option (Grid 12) := box29675_14_gram39_leftRows.map Grid.ofRows
private theorem box29675_14_gram39_left_eq : splitChild? row29675Orientation.signs box29675_14_gram38_left 0 0 1 8 (-86196905223335) false = box29675_14_gram39_left := by decide +kernel

private def box29675_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram38_left 0 0 1 8 (-86196905223335) true).map Grid.toRows)
private def box29675_14_gram39_right : Option (Grid 12) := box29675_14_gram39_rightRows.map Grid.ofRows
private theorem box29675_14_gram39_right_eq : splitChild? row29675Orientation.signs box29675_14_gram38_left 0 0 1 8 (-86196905223335) true = box29675_14_gram39_right := by decide +kernel

private def box29675_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram39_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_14_gram40_run0 : Option (Grid 12) := box29675_14_gram40_run0Rows.map Grid.ofRows
private theorem box29675_14_gram40_run0_eq : (box29675_14_gram39_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_14_gram40_run0 := by decide +kernel

private theorem box29675_14_gram40_run : box29675_14_gram39_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_14_gram40_run0 :=
  box29675_14_gram40_run0_eq

def box29675_14_gram40 : Tree 12 := .close 1 0x8210
private theorem box29675_14_gram40_checked : box29675_14_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram40_run (by decide +kernel)

private def box29675_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram39_right.bind (run row29675Orientation.signs 3 0x435054815081))).map Grid.toRows)
private def box29675_14_gram41_run0 : Option (Grid 12) := box29675_14_gram41_run0Rows.map Grid.ofRows
private theorem box29675_14_gram41_run0_eq : (box29675_14_gram39_right.bind (run row29675Orientation.signs 3 0x435054815081)) = box29675_14_gram41_run0 := by decide +kernel

private theorem box29675_14_gram41_run : box29675_14_gram39_right.bind (run row29675Orientation.signs 3 0x435054815081) = box29675_14_gram41_run0 :=
  box29675_14_gram41_run0_eq

private def box29675_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram41_run0 0 0 0 8 (125483198943344) false).map Grid.toRows)
private def box29675_14_gram41_left : Option (Grid 12) := box29675_14_gram41_leftRows.map Grid.ofRows
private theorem box29675_14_gram41_left_eq : splitChild? row29675Orientation.signs box29675_14_gram41_run0 0 0 0 8 (125483198943344) false = box29675_14_gram41_left := by decide +kernel

private def box29675_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram41_run0 0 0 0 8 (125483198943344) true).map Grid.toRows)
private def box29675_14_gram41_right : Option (Grid 12) := box29675_14_gram41_rightRows.map Grid.ofRows
private theorem box29675_14_gram41_right_eq : splitChild? row29675Orientation.signs box29675_14_gram41_run0 0 0 0 8 (125483198943344) true = box29675_14_gram41_right := by decide +kernel

private def box29675_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram41_left.bind (run row29675Orientation.signs 5 0x61836082603232808310))).map Grid.toRows)
private def box29675_14_gram42_run0 : Option (Grid 12) := box29675_14_gram42_run0Rows.map Grid.ofRows
private theorem box29675_14_gram42_run0_eq : (box29675_14_gram41_left.bind (run row29675Orientation.signs 5 0x61836082603232808310)) = box29675_14_gram42_run0 := by decide +kernel

private theorem box29675_14_gram42_run : box29675_14_gram41_left.bind (run row29675Orientation.signs 5 0x61836082603232808310) = box29675_14_gram42_run0 :=
  box29675_14_gram42_run0_eq

private def box29675_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram42_run0 0 0 1 8 (-78597083456810) false).map Grid.toRows)
private def box29675_14_gram42_left : Option (Grid 12) := box29675_14_gram42_leftRows.map Grid.ofRows
private theorem box29675_14_gram42_left_eq : splitChild? row29675Orientation.signs box29675_14_gram42_run0 0 0 1 8 (-78597083456810) false = box29675_14_gram42_left := by decide +kernel

private def box29675_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram42_run0 0 0 1 8 (-78597083456810) true).map Grid.toRows)
private def box29675_14_gram42_right : Option (Grid 12) := box29675_14_gram42_rightRows.map Grid.ofRows
private theorem box29675_14_gram42_right_eq : splitChild? row29675Orientation.signs box29675_14_gram42_run0 0 0 1 8 (-78597083456810) true = box29675_14_gram42_right := by decide +kernel

private def box29675_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram42_left.bind (run row29675Orientation.signs 32 0x21b6b275b17561848672648175b0b74064a7b7a6b48576a2b851a450a5b6a275b175618486726572645175b0a5b6b7a6b07576a26572768175a0b740a5b6b7a6a2756184a253ba40a5406187a5b6b4857584718465726472b052643276814280a470ba4087407540b0945283b891534142314031b485758471846583618321835481438190815081b851328061808310))).map Grid.toRows)
private def box29675_14_gram43_run0 : Option (Grid 12) := box29675_14_gram43_run0Rows.map Grid.ofRows
private theorem box29675_14_gram43_run0_eq : (box29675_14_gram42_left.bind (run row29675Orientation.signs 32 0x21b6b275b17561848672648175b0b74064a7b7a6b48576a2b851a450a5b6a275b175618486726572645175b0a5b6b7a6b07576a26572768175a0b740a5b6b7a6a2756184a253ba40a5406187a5b6b4857584718465726472b052643276814280a470ba4087407540b0945283b891534142314031b485758471846583618321835481438190815081b851328061808310)) = box29675_14_gram43_run0 := by decide +kernel

private def box29675_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram43_run0.bind (run row29675Orientation.signs 32 0x21b6b275b17561848672648175b0b74064a7b7a6b48576a2b851a450a5b6a275b175618486726572645175b0a5b6b7a6b07576a26572768175a0b740a5b6b7a6a2756184a253ba40a5406187a5b6b485))).map Grid.toRows)
private def box29675_14_gram43_run32 : Option (Grid 12) := box29675_14_gram43_run32Rows.map Grid.ofRows
private theorem box29675_14_gram43_run32_eq : (box29675_14_gram43_run0.bind (run row29675Orientation.signs 32 0x21b6b275b17561848672648175b0b74064a7b7a6b48576a2b851a450a5b6a275b175618486726572645175b0a5b6b7a6b07576a26572768175a0b740a5b6b7a6a2756184a253ba40a5406187a5b6b485)) = box29675_14_gram43_run32 := by decide +kernel

private def box29675_14_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram43_run32.bind (run row29675Orientation.signs 8 0x21b6b275b17561848672648175b0b740))).map Grid.toRows)
private def box29675_14_gram43_run64 : Option (Grid 12) := box29675_14_gram43_run64Rows.map Grid.ofRows
private theorem box29675_14_gram43_run64_eq : (box29675_14_gram43_run32.bind (run row29675Orientation.signs 8 0x21b6b275b17561848672648175b0b740)) = box29675_14_gram43_run64 := by decide +kernel

private theorem box29675_14_gram43_run : box29675_14_gram42_left.bind (run row29675Orientation.signs 72 0x21b6b275b17561848672648175b0b74064a7b7a6b48576a2b851a450a5b6a275b175618486726572645175b0a5b6b7a6b07576a26572768175a0b740a5b6b7a6a2756184a253ba40a5406187a5b6b4857584718465726472b052643276814280a470ba4087407540b0945283b891534142314031b485758471846583618321835481438190815081b851328061808310) = box29675_14_gram43_run64 :=
  run_from_eq row29675Orientation.signs 32 40 0x21b6b275b17561848672648175b0b74064a7b7a6b48576a2b851a450a5b6a275b175618486726572645175b0a5b6b7a6b07576a26572768175a0b740a5b6b7a6a2756184a253ba40a5406187a5b6b4857584718465726472b052643276814280a470ba4087407540b0945283b891534142314031b485758471846583618321835481438190815081b851328061808310 box29675_14_gram43_run0_eq (run_from_eq row29675Orientation.signs 32 8 0x21b6b275b17561848672648175b0b74064a7b7a6b48576a2b851a450a5b6a275b175618486726572645175b0a5b6b7a6b07576a26572768175a0b740a5b6b7a6a2756184a253ba40a5406187a5b6b485 box29675_14_gram43_run32_eq (box29675_14_gram43_run64_eq))

def box29675_14_gram43 : Tree 12 := .close 72 0x21b6b275b17561848672648175b0b74064a7b7a6b48576a2b851a450a5b6a275b175618486726572645175b0a5b6b7a6b07576a26572768175a0b740a5b6b7a6a2756184a253ba40a5406187a5b6b4857584718465726472b052643276814280a470ba4087407540b0945283b891534142314031b485758471846583618321835481438190815081b851328061808310
private theorem box29675_14_gram43_checked : box29675_14_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram43_run (by decide +kernel)

private def box29675_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram42_right.bind (run row29675Orientation.signs 25 0x7584a253a540a5b66572768153414031a4704350ba408740b0947584718461524031a470435053414031b485548143815081))).map Grid.toRows)
private def box29675_14_gram44_run0 : Option (Grid 12) := box29675_14_gram44_run0Rows.map Grid.ofRows
private theorem box29675_14_gram44_run0_eq : (box29675_14_gram42_right.bind (run row29675Orientation.signs 25 0x7584a253a540a5b66572768153414031a4704350ba408740b0947584718461524031a470435053414031b485548143815081)) = box29675_14_gram44_run0 := by decide +kernel

private theorem box29675_14_gram44_run : box29675_14_gram42_right.bind (run row29675Orientation.signs 25 0x7584a253a540a5b66572768153414031a4704350ba408740b0947584718461524031a470435053414031b485548143815081) = box29675_14_gram44_run0 :=
  box29675_14_gram44_run0_eq

private def box29675_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram44_run0 0 0 0 8 (120671806580940) false).map Grid.toRows)
private def box29675_14_gram44_left : Option (Grid 12) := box29675_14_gram44_leftRows.map Grid.ofRows
private theorem box29675_14_gram44_left_eq : splitChild? row29675Orientation.signs box29675_14_gram44_run0 0 0 0 8 (120671806580940) false = box29675_14_gram44_left := by decide +kernel

private def box29675_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram44_run0 0 0 0 8 (120671806580940) true).map Grid.toRows)
private def box29675_14_gram44_right : Option (Grid 12) := box29675_14_gram44_rightRows.map Grid.ofRows
private theorem box29675_14_gram44_right_eq : splitChild? row29675Orientation.signs box29675_14_gram44_run0 0 0 0 8 (120671806580940) true = box29675_14_gram44_right := by decide +kernel

private def box29675_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram44_left.bind (run row29675Orientation.signs 32 0x824042b7b7a6b48542b07680b250b840b740b820b485b275b07560b2b870b470b250b740b820b7a6b485b07576a260828672b851b7a6a275b1757584718476a242808740a540a5b6b7a6a275758476a2657240317680a470b750a45043508740a5b6a275b754657240317680a5b675844253608265726532603243817680328087408310))).map Grid.toRows)
private def box29675_14_gram45_run0 : Option (Grid 12) := box29675_14_gram45_run0Rows.map Grid.ofRows
private theorem box29675_14_gram45_run0_eq : (box29675_14_gram44_left.bind (run row29675Orientation.signs 32 0x824042b7b7a6b48542b07680b250b840b740b820b485b275b07560b2b870b470b250b740b820b7a6b485b07576a260828672b851b7a6a275b1757584718476a242808740a540a5b6b7a6a275758476a2657240317680a470b750a45043508740a5b6a275b754657240317680a5b675844253608265726532603243817680328087408310)) = box29675_14_gram45_run0 := by decide +kernel

private def box29675_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram45_run0.bind (run row29675Orientation.signs 32 0x824042b7b7a6b48542b07680b250b840b740b820b485b275b07560b2b870b470b250b740b820b7a6b485b07576a260828672b851b7a6a275b1757584718476a242808740))).map Grid.toRows)
private def box29675_14_gram45_run32 : Option (Grid 12) := box29675_14_gram45_run32Rows.map Grid.ofRows
private theorem box29675_14_gram45_run32_eq : (box29675_14_gram45_run0.bind (run row29675Orientation.signs 32 0x824042b7b7a6b48542b07680b250b840b740b820b485b275b07560b2b870b470b250b740b820b7a6b485b07576a260828672b851b7a6a275b1757584718476a242808740)) = box29675_14_gram45_run32 := by decide +kernel

private def box29675_14_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram45_run32.bind (run row29675Orientation.signs 2 0x824042b7))).map Grid.toRows)
private def box29675_14_gram45_run64 : Option (Grid 12) := box29675_14_gram45_run64Rows.map Grid.ofRows
private theorem box29675_14_gram45_run64_eq : (box29675_14_gram45_run32.bind (run row29675Orientation.signs 2 0x824042b7)) = box29675_14_gram45_run64 := by decide +kernel

private theorem box29675_14_gram45_run : box29675_14_gram44_left.bind (run row29675Orientation.signs 66 0x824042b7b7a6b48542b07680b250b840b740b820b485b275b07560b2b870b470b250b740b820b7a6b485b07576a260828672b851b7a6a275b1757584718476a242808740a540a5b6b7a6a275758476a2657240317680a470b750a45043508740a5b6a275b754657240317680a5b675844253608265726532603243817680328087408310) = box29675_14_gram45_run64 :=
  run_from_eq row29675Orientation.signs 32 34 0x824042b7b7a6b48542b07680b250b840b740b820b485b275b07560b2b870b470b250b740b820b7a6b485b07576a260828672b851b7a6a275b1757584718476a242808740a540a5b6b7a6a275758476a2657240317680a470b750a45043508740a5b6a275b754657240317680a5b675844253608265726532603243817680328087408310 box29675_14_gram45_run0_eq (run_from_eq row29675Orientation.signs 32 2 0x824042b7b7a6b48542b07680b250b840b740b820b485b275b07560b2b870b470b250b740b820b7a6b485b07576a260828672b851b7a6a275b1757584718476a242808740 box29675_14_gram45_run32_eq (box29675_14_gram45_run64_eq))

def box29675_14_gram45 : Tree 12 := .close 66 0x824042b7b7a6b48542b07680b250b840b740b820b485b275b07560b2b870b470b250b740b820b7a6b485b07576a260828672b851b7a6a275b1757584718476a242808740a540a5b6b7a6a275758476a2657240317680a470b750a45043508740a5b6a275b754657240317680a5b675844253608265726532603243817680328087408310
private theorem box29675_14_gram45_checked : box29675_14_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram45_run (by decide +kernel)

private def box29675_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram44_right.bind (run row29675Orientation.signs 29 0x52b6b275657275b0b7a6b07576a2b750b7a6a275b094758476808740a540a5b66572403176807584708265326032438190815081328087408310))).map Grid.toRows)
private def box29675_14_gram46_run0 : Option (Grid 12) := box29675_14_gram46_run0Rows.map Grid.ofRows
private theorem box29675_14_gram46_run0_eq : (box29675_14_gram44_right.bind (run row29675Orientation.signs 29 0x52b6b275657275b0b7a6b07576a2b750b7a6a275b094758476808740a540a5b66572403176807584708265326032438190815081328087408310)) = box29675_14_gram46_run0 := by decide +kernel

private theorem box29675_14_gram46_run : box29675_14_gram44_right.bind (run row29675Orientation.signs 29 0x52b6b275657275b0b7a6b07576a2b750b7a6a275b094758476808740a540a5b66572403176807584708265326032438190815081328087408310) = box29675_14_gram46_run0 :=
  box29675_14_gram46_run0_eq

def box29675_14_gram46 : Tree 12 := .close 29 0x52b6b275657275b0b7a6b07576a2b750b7a6a275b094758476808740a540a5b66572403176807584708265326032438190815081328087408310
private theorem box29675_14_gram46_checked : box29675_14_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram46_run (by decide +kernel)

def box29675_14_gram44 : Tree 12 := .split 25 0x7584a253a540a5b66572768153414031a4704350ba408740b0947584718461524031a470435053414031b485548143815081 0 8 (120671806580940) box29675_14_gram45 box29675_14_gram46
private theorem box29675_14_gram44_checked : box29675_14_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram44_run box29675_14_gram44_left_eq box29675_14_gram44_right_eq box29675_14_gram45_checked box29675_14_gram46_checked

def box29675_14_gram42 : Tree 12 := .split 5 0x61836082603232808310 1 8 (-78597083456810) box29675_14_gram43 box29675_14_gram44
private theorem box29675_14_gram42_checked : box29675_14_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram42_run box29675_14_gram42_left_eq box29675_14_gram42_right_eq box29675_14_gram43_checked box29675_14_gram44_checked

private def box29675_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram41_right.bind (run row29675Orientation.signs 30 0x52b6b275657275b0b7a0b075b7a07540b0757082b750b7a6875376327350ba407540b09453414031a470b48575847082438190815081328087408310))).map Grid.toRows)
private def box29675_14_gram47_run0 : Option (Grid 12) := box29675_14_gram47_run0Rows.map Grid.ofRows
private theorem box29675_14_gram47_run0_eq : (box29675_14_gram41_right.bind (run row29675Orientation.signs 30 0x52b6b275657275b0b7a0b075b7a07540b0757082b750b7a6875376327350ba407540b09453414031a470b48575847082438190815081328087408310)) = box29675_14_gram47_run0 := by decide +kernel

private theorem box29675_14_gram47_run : box29675_14_gram41_right.bind (run row29675Orientation.signs 30 0x52b6b275657275b0b7a0b075b7a07540b0757082b750b7a6875376327350ba407540b09453414031a470b48575847082438190815081328087408310) = box29675_14_gram47_run0 :=
  box29675_14_gram47_run0_eq

def box29675_14_gram47 : Tree 12 := .close 30 0x52b6b275657275b0b7a0b075b7a07540b0757082b750b7a6875376327350ba407540b09453414031a470b48575847082438190815081328087408310
private theorem box29675_14_gram47_checked : box29675_14_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram47_run (by decide +kernel)

def box29675_14_gram41 : Tree 12 := .split 3 0x435054815081 0 8 (125483198943344) box29675_14_gram42 box29675_14_gram47
private theorem box29675_14_gram41_checked : box29675_14_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram41_run box29675_14_gram41_left_eq box29675_14_gram41_right_eq box29675_14_gram42_checked box29675_14_gram47_checked

def box29675_14_gram39 : Tree 12 := .split 0 0x0 1 8 (-86196905223335) box29675_14_gram40 box29675_14_gram41
private theorem box29675_14_gram39_checked : box29675_14_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram39_run box29675_14_gram39_left_eq box29675_14_gram39_right_eq box29675_14_gram40_checked box29675_14_gram41_checked

private def box29675_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram38_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_14_gram48_run0 : Option (Grid 12) := box29675_14_gram48_run0Rows.map Grid.ofRows
private theorem box29675_14_gram48_run0_eq : (box29675_14_gram38_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_14_gram48_run0 := by decide +kernel

private theorem box29675_14_gram48_run : box29675_14_gram38_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_14_gram48_run0 :=
  box29675_14_gram48_run0_eq

def box29675_14_gram48 : Tree 12 := .close 1 0x8210
private theorem box29675_14_gram48_checked : box29675_14_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram48_run (by decide +kernel)

def box29675_14_gram38 : Tree 12 := .split 0 0x0 0 8 (135105983668152) box29675_14_gram39 box29675_14_gram48
private theorem box29675_14_gram38_checked : box29675_14_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram38_run box29675_14_gram38_left_eq box29675_14_gram38_right_eq box29675_14_gram39_checked box29675_14_gram48_checked

private def box29675_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram37_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_14_gram49_run0 : Option (Grid 12) := box29675_14_gram49_run0Rows.map Grid.ofRows
private theorem box29675_14_gram49_run0_eq : (box29675_14_gram37_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_14_gram49_run0 := by decide +kernel

private theorem box29675_14_gram49_run : box29675_14_gram37_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_14_gram49_run0 :=
  box29675_14_gram49_run0_eq

def box29675_14_gram49 : Tree 12 := .close 1 0x8210
private theorem box29675_14_gram49_checked : box29675_14_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram49_run (by decide +kernel)

def box29675_14_gram37 : Tree 12 := .split 6 0xb1857082b891908180318310 0 8 (154351553117768) box29675_14_gram38 box29675_14_gram49
private theorem box29675_14_gram37_checked : box29675_14_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram37_run box29675_14_gram37_left_eq box29675_14_gram37_right_eq box29675_14_gram38_checked box29675_14_gram49_checked

private def box29675_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram36_right.bind (run row29675Orientation.signs 2 0x51845481))).map Grid.toRows)
private def box29675_14_gram50_run0 : Option (Grid 12) := box29675_14_gram50_run0Rows.map Grid.ofRows
private theorem box29675_14_gram50_run0_eq : (box29675_14_gram36_right.bind (run row29675Orientation.signs 2 0x51845481)) = box29675_14_gram50_run0 := by decide +kernel

private theorem box29675_14_gram50_run : box29675_14_gram36_right.bind (run row29675Orientation.signs 2 0x51845481) = box29675_14_gram50_run0 :=
  box29675_14_gram50_run0_eq

def box29675_14_gram50 : Tree 12 := .close 2 0x51845481
private theorem box29675_14_gram50_checked : box29675_14_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram50_run (by decide +kernel)

def box29675_14_gram36 : Tree 12 := .split 1 0x8740 1 8 (-70997261690285) box29675_14_gram37 box29675_14_gram50
theorem box29675_14_gram36_checked : box29675_14_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram36_run box29675_14_gram36_left_eq box29675_14_gram36_right_eq box29675_14_gram37_checked box29675_14_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
