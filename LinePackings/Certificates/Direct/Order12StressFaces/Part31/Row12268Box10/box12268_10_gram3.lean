module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box10.Bounds

/-! # Gram checks for row 12268 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram2_left.bind (run row12268Orientation.signs 10 0xb28563b782b5b685b28564ba64b965b782b6b386))).map Grid.toRows)
private def box12268_10_gram3_run0 : Option (Grid 12) := box12268_10_gram3_run0Rows.map Grid.ofRows
private theorem box12268_10_gram3_run0_eq : (box12268_10_gram2_left.bind (run row12268Orientation.signs 10 0xb28563b782b5b685b28564ba64b965b782b6b386)) = box12268_10_gram3_run0 := by decide +kernel

private theorem box12268_10_gram3_run : box12268_10_gram2_left.bind (run row12268Orientation.signs 10 0xb28563b782b5b685b28564ba64b965b782b6b386) = box12268_10_gram3_run0 :=
  box12268_10_gram3_run0_eq

private def box12268_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram3_run0 0 0 6 8 (-64633560527788) false).map Grid.toRows)
private def box12268_10_gram3_left : Option (Grid 12) := box12268_10_gram3_leftRows.map Grid.ofRows
private theorem box12268_10_gram3_left_eq : splitChild? row12268Orientation.signs box12268_10_gram3_run0 0 0 6 8 (-64633560527788) false = box12268_10_gram3_left := by decide +kernel

private def box12268_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram3_run0 0 0 6 8 (-64633560527788) true).map Grid.toRows)
private def box12268_10_gram3_right : Option (Grid 12) := box12268_10_gram3_rightRows.map Grid.ofRows
private theorem box12268_10_gram3_right_eq : splitChild? row12268Orientation.signs box12268_10_gram3_run0 0 0 6 8 (-64633560527788) true = box12268_10_gram3_right := by decide +kernel

private def box12268_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram3_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6))).map Grid.toRows)
private def box12268_10_gram4_run0 : Option (Grid 12) := box12268_10_gram4_run0Rows.map Grid.ofRows
private theorem box12268_10_gram4_run0_eq : (box12268_10_gram3_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6)) = box12268_10_gram4_run0 := by decide +kernel

private theorem box12268_10_gram4_run : box12268_10_gram3_left.bind (run row12268Orientation.signs 3 0x82b5b28582b6) = box12268_10_gram4_run0 :=
  box12268_10_gram4_run0_eq

def box12268_10_gram4 : Tree 12 := .close 3 0x82b5b28582b6
private theorem box12268_10_gram4_checked : box12268_10_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram4_run (by decide +kernel)

private theorem box12268_10_gram5_run : box12268_10_gram3_right.bind (run row12268Orientation.signs 0 0x0) = box12268_10_gram3_right :=
  run_from_zero row12268Orientation.signs 0 box12268_10_gram3_right

private def box12268_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram3_right 0 0 6 11 (-147765370969616) false).map Grid.toRows)
private def box12268_10_gram5_left : Option (Grid 12) := box12268_10_gram5_leftRows.map Grid.ofRows
private theorem box12268_10_gram5_left_eq : splitChild? row12268Orientation.signs box12268_10_gram3_right 0 0 6 11 (-147765370969616) false = box12268_10_gram5_left := by decide +kernel

private def box12268_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram3_right 0 0 6 11 (-147765370969616) true).map Grid.toRows)
private def box12268_10_gram5_right : Option (Grid 12) := box12268_10_gram5_rightRows.map Grid.ofRows
private theorem box12268_10_gram5_right_eq : splitChild? row12268Orientation.signs box12268_10_gram3_right 0 0 6 11 (-147765370969616) true = box12268_10_gram5_right := by decide +kernel

private def box12268_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram5_left.bind (run row12268Orientation.signs 3 0xb85282b6b286))).map Grid.toRows)
private def box12268_10_gram6_run0 : Option (Grid 12) := box12268_10_gram6_run0Rows.map Grid.ofRows
private theorem box12268_10_gram6_run0_eq : (box12268_10_gram5_left.bind (run row12268Orientation.signs 3 0xb85282b6b286)) = box12268_10_gram6_run0 := by decide +kernel

private theorem box12268_10_gram6_run : box12268_10_gram5_left.bind (run row12268Orientation.signs 3 0xb85282b6b286) = box12268_10_gram6_run0 :=
  box12268_10_gram6_run0_eq

def box12268_10_gram6 : Tree 12 := .close 3 0xb85282b6b286
private theorem box12268_10_gram6_checked : box12268_10_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram6_run (by decide +kernel)

private def box12268_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6))).map Grid.toRows)
private def box12268_10_gram7_run0 : Option (Grid 12) := box12268_10_gram7_run0Rows.map Grid.ofRows
private theorem box12268_10_gram7_run0_eq : (box12268_10_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6)) = box12268_10_gram7_run0 := by decide +kernel

private theorem box12268_10_gram7_run : box12268_10_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6) = box12268_10_gram7_run0 :=
  box12268_10_gram7_run0_eq

private def box12268_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram7_run0 0 0 6 8 (-44519639696019) false).map Grid.toRows)
private def box12268_10_gram7_left : Option (Grid 12) := box12268_10_gram7_leftRows.map Grid.ofRows
private theorem box12268_10_gram7_left_eq : splitChild? row12268Orientation.signs box12268_10_gram7_run0 0 0 6 8 (-44519639696019) false = box12268_10_gram7_left := by decide +kernel

private def box12268_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram7_run0 0 0 6 8 (-44519639696019) true).map Grid.toRows)
private def box12268_10_gram7_right : Option (Grid 12) := box12268_10_gram7_rightRows.map Grid.ofRows
private theorem box12268_10_gram7_right_eq : splitChild? row12268Orientation.signs box12268_10_gram7_run0 0 0 6 8 (-44519639696019) true = box12268_10_gram7_right := by decide +kernel

private def box12268_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram7_left.bind (run row12268Orientation.signs 21 0xa17661a4a194a9b291b2b1a2b132a1323241213043a64296a3869286328682b5b285617363b782b6b386))).map Grid.toRows)
private def box12268_10_gram8_run0 : Option (Grid 12) := box12268_10_gram8_run0Rows.map Grid.ofRows
private theorem box12268_10_gram8_run0_eq : (box12268_10_gram7_left.bind (run row12268Orientation.signs 21 0xa17661a4a194a9b291b2b1a2b132a1323241213043a64296a3869286328682b5b285617363b782b6b386)) = box12268_10_gram8_run0 := by decide +kernel

private theorem box12268_10_gram8_run : box12268_10_gram7_left.bind (run row12268Orientation.signs 21 0xa17661a4a194a9b291b2b1a2b132a1323241213043a64296a3869286328682b5b285617363b782b6b386) = box12268_10_gram8_run0 :=
  box12268_10_gram8_run0_eq

def box12268_10_gram8 : Tree 12 := .close 21 0xa17661a4a194a9b291b2b1a2b132a1323241213043a64296a3869286328682b5b285617363b782b6b386
private theorem box12268_10_gram8_checked : box12268_10_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram8_run (by decide +kernel)

private def box12268_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram7_right.bind (run row12268Orientation.signs 2 0xa986a386))).map Grid.toRows)
private def box12268_10_gram9_run0 : Option (Grid 12) := box12268_10_gram9_run0Rows.map Grid.ofRows
private theorem box12268_10_gram9_run0_eq : (box12268_10_gram7_right.bind (run row12268Orientation.signs 2 0xa986a386)) = box12268_10_gram9_run0 := by decide +kernel

private theorem box12268_10_gram9_run : box12268_10_gram7_right.bind (run row12268Orientation.signs 2 0xa986a386) = box12268_10_gram9_run0 :=
  box12268_10_gram9_run0_eq

private def box12268_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram9_run0 0 0 6 11 (-131365276955815) false).map Grid.toRows)
private def box12268_10_gram9_left : Option (Grid 12) := box12268_10_gram9_leftRows.map Grid.ofRows
private theorem box12268_10_gram9_left_eq : splitChild? row12268Orientation.signs box12268_10_gram9_run0 0 0 6 11 (-131365276955815) false = box12268_10_gram9_left := by decide +kernel

private def box12268_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram9_run0 0 0 6 11 (-131365276955815) true).map Grid.toRows)
private def box12268_10_gram9_right : Option (Grid 12) := box12268_10_gram9_rightRows.map Grid.ofRows
private theorem box12268_10_gram9_right_eq : splitChild? row12268Orientation.signs box12268_10_gram9_run0 0 0 6 11 (-131365276955815) true = box12268_10_gram9_right := by decide +kernel

private def box12268_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram9_left.bind (run row12268Orientation.signs 16 0x3241213043a64296328682b5b285a375a5b264ba64b963b7a7b682b6b386b286))).map Grid.toRows)
private def box12268_10_gram10_run0 : Option (Grid 12) := box12268_10_gram10_run0Rows.map Grid.ofRows
private theorem box12268_10_gram10_run0_eq : (box12268_10_gram9_left.bind (run row12268Orientation.signs 16 0x3241213043a64296328682b5b285a375a5b264ba64b963b7a7b682b6b386b286)) = box12268_10_gram10_run0 := by decide +kernel

private theorem box12268_10_gram10_run : box12268_10_gram9_left.bind (run row12268Orientation.signs 16 0x3241213043a64296328682b5b285a375a5b264ba64b963b7a7b682b6b386b286) = box12268_10_gram10_run0 :=
  box12268_10_gram10_run0_eq

def box12268_10_gram10 : Tree 12 := .close 16 0x3241213043a64296328682b5b285a375a5b264ba64b963b7a7b682b6b386b286
private theorem box12268_10_gram10_checked : box12268_10_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram10_run (by decide +kernel)

private def box12268_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram9_right.bind (run row12268Orientation.signs 32 0x312032a8a27682b5b28521a47294a17482a342a3745343a2a342427142a021304310321021b972a8b1985497a197a28682b591747453a041403121304310321021b95497b197a1974375b194a97491747453a04240314310549774534031431040314310437574534031431040314310403143a64375817354ba549787a674a64296a5869586a97665b853b8a3b7a8b6a7b672b6b386))).map Grid.toRows)
private def box12268_10_gram11_run0 : Option (Grid 12) := box12268_10_gram11_run0Rows.map Grid.ofRows
private theorem box12268_10_gram11_run0_eq : (box12268_10_gram9_right.bind (run row12268Orientation.signs 32 0x312032a8a27682b5b28521a47294a17482a342a3745343a2a342427142a021304310321021b972a8b1985497a197a28682b591747453a041403121304310321021b95497b197a1974375b194a97491747453a04240314310549774534031431040314310437574534031431040314310403143a64375817354ba549787a674a64296a5869586a97665b853b8a3b7a8b6a7b672b6b386)) = box12268_10_gram11_run0 := by decide +kernel

private def box12268_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram11_run0.bind (run row12268Orientation.signs 32 0x312032a8a27682b5b28521a47294a17482a342a3745343a2a342427142a021304310321021b972a8b1985497a197a28682b591747453a041403121304310321021b95497b197a1974375b194a97491747453a0424031))).map Grid.toRows)
private def box12268_10_gram11_run32 : Option (Grid 12) := box12268_10_gram11_run32Rows.map Grid.ofRows
private theorem box12268_10_gram11_run32_eq : (box12268_10_gram11_run0.bind (run row12268Orientation.signs 32 0x312032a8a27682b5b28521a47294a17482a342a3745343a2a342427142a021304310321021b972a8b1985497a197a28682b591747453a041403121304310321021b95497b197a1974375b194a97491747453a0424031)) = box12268_10_gram11_run32 := by decide +kernel

private def box12268_10_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram11_run32.bind (run row12268Orientation.signs 11 0x312032a8a27682b5b28521a47294a17482a342a37453))).map Grid.toRows)
private def box12268_10_gram11_run64 : Option (Grid 12) := box12268_10_gram11_run64Rows.map Grid.ofRows
private theorem box12268_10_gram11_run64_eq : (box12268_10_gram11_run32.bind (run row12268Orientation.signs 11 0x312032a8a27682b5b28521a47294a17482a342a37453)) = box12268_10_gram11_run64 := by decide +kernel

private theorem box12268_10_gram11_run : box12268_10_gram9_right.bind (run row12268Orientation.signs 75 0x312032a8a27682b5b28521a47294a17482a342a3745343a2a342427142a021304310321021b972a8b1985497a197a28682b591747453a041403121304310321021b95497b197a1974375b194a97491747453a04240314310549774534031431040314310437574534031431040314310403143a64375817354ba549787a674a64296a5869586a97665b853b8a3b7a8b6a7b672b6b386) = box12268_10_gram11_run64 :=
  run_from_eq row12268Orientation.signs 32 43 0x312032a8a27682b5b28521a47294a17482a342a3745343a2a342427142a021304310321021b972a8b1985497a197a28682b591747453a041403121304310321021b95497b197a1974375b194a97491747453a04240314310549774534031431040314310437574534031431040314310403143a64375817354ba549787a674a64296a5869586a97665b853b8a3b7a8b6a7b672b6b386 box12268_10_gram11_run0_eq (run_from_eq row12268Orientation.signs 32 11 0x312032a8a27682b5b28521a47294a17482a342a3745343a2a342427142a021304310321021b972a8b1985497a197a28682b591747453a041403121304310321021b95497b197a1974375b194a97491747453a0424031 box12268_10_gram11_run32_eq (box12268_10_gram11_run64_eq))

def box12268_10_gram11 : Tree 12 := .close 75 0x312032a8a27682b5b28521a47294a17482a342a3745343a2a342427142a021304310321021b972a8b1985497a197a28682b591747453a041403121304310321021b95497b197a1974375b194a97491747453a04240314310549774534031431040314310437574534031431040314310403143a64375817354ba549787a674a64296a5869586a97665b853b8a3b7a8b6a7b672b6b386
private theorem box12268_10_gram11_checked : box12268_10_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram11_run (by decide +kernel)

def box12268_10_gram9 : Tree 12 := .split 2 0xa986a386 6 11 (-131365276955815) box12268_10_gram10 box12268_10_gram11
private theorem box12268_10_gram9_checked : box12268_10_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram9_run box12268_10_gram9_left_eq box12268_10_gram9_right_eq box12268_10_gram10_checked box12268_10_gram11_checked

def box12268_10_gram7 : Tree 12 := .split 3 0xa3b7a7b692b6 6 8 (-44519639696019) box12268_10_gram8 box12268_10_gram9
private theorem box12268_10_gram7_checked : box12268_10_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram7_run box12268_10_gram7_left_eq box12268_10_gram7_right_eq box12268_10_gram8_checked box12268_10_gram9_checked

def box12268_10_gram5 : Tree 12 := .split 0 0x0 6 11 (-147765370969616) box12268_10_gram6 box12268_10_gram7
private theorem box12268_10_gram5_checked : box12268_10_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram5_run box12268_10_gram5_left_eq box12268_10_gram5_right_eq box12268_10_gram6_checked box12268_10_gram7_checked

def box12268_10_gram3 : Tree 12 := .split 10 0xb28563b782b5b685b28564ba64b965b782b6b386 6 8 (-64633560527788) box12268_10_gram4 box12268_10_gram5
theorem box12268_10_gram3_checked : box12268_10_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_10_gram3_run box12268_10_gram3_left_eq box12268_10_gram3_right_eq box12268_10_gram4_checked box12268_10_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
