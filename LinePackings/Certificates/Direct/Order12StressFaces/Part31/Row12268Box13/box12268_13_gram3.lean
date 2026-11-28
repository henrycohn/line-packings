module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box13.Bounds

/-! # Gram checks for row 12268 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram2_left.bind (run row12268Orientation.signs 15 0x82b5b28586b2a5b282b5b28563b782b5b685b28564ba64b965b782b6b386))).map Grid.toRows)
private def box12268_13_gram3_run0 : Option (Grid 12) := box12268_13_gram3_run0Rows.map Grid.ofRows
private theorem box12268_13_gram3_run0_eq : (box12268_13_gram2_left.bind (run row12268Orientation.signs 15 0x82b5b28586b2a5b282b5b28563b782b5b685b28564ba64b965b782b6b386)) = box12268_13_gram3_run0 := by decide +kernel

private theorem box12268_13_gram3_run : box12268_13_gram2_left.bind (run row12268Orientation.signs 15 0x82b5b28586b2a5b282b5b28563b782b5b685b28564ba64b965b782b6b386) = box12268_13_gram3_run0 :=
  box12268_13_gram3_run0_eq

private def box12268_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram3_run0 0 0 6 11 (-147594929968165) false).map Grid.toRows)
private def box12268_13_gram3_left : Option (Grid 12) := box12268_13_gram3_leftRows.map Grid.ofRows
private theorem box12268_13_gram3_left_eq : splitChild? row12268Orientation.signs box12268_13_gram3_run0 0 0 6 11 (-147594929968165) false = box12268_13_gram3_left := by decide +kernel

private def box12268_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram3_run0 0 0 6 11 (-147594929968165) true).map Grid.toRows)
private def box12268_13_gram3_right : Option (Grid 12) := box12268_13_gram3_rightRows.map Grid.ofRows
private theorem box12268_13_gram3_right_eq : splitChild? row12268Orientation.signs box12268_13_gram3_run0 0 0 6 11 (-147594929968165) true = box12268_13_gram3_right := by decide +kernel

private def box12268_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram3_left.bind (run row12268Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box12268_13_gram4_run0 : Option (Grid 12) := box12268_13_gram4_run0Rows.map Grid.ofRows
private theorem box12268_13_gram4_run0_eq : (box12268_13_gram3_left.bind (run row12268Orientation.signs 1 0x82b6)) = box12268_13_gram4_run0 := by decide +kernel

private theorem box12268_13_gram4_run : box12268_13_gram3_left.bind (run row12268Orientation.signs 1 0x82b6) = box12268_13_gram4_run0 :=
  box12268_13_gram4_run0_eq

def box12268_13_gram4 : Tree 12 := .close 1 0x82b6
private theorem box12268_13_gram4_checked : box12268_13_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram4_run (by decide +kernel)

private def box12268_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram3_right.bind (run row12268Orientation.signs 5 0x74a6a375a3b7a7b692b6))).map Grid.toRows)
private def box12268_13_gram5_run0 : Option (Grid 12) := box12268_13_gram5_run0Rows.map Grid.ofRows
private theorem box12268_13_gram5_run0_eq : (box12268_13_gram3_right.bind (run row12268Orientation.signs 5 0x74a6a375a3b7a7b692b6)) = box12268_13_gram5_run0 := by decide +kernel

private theorem box12268_13_gram5_run : box12268_13_gram3_right.bind (run row12268Orientation.signs 5 0x74a6a375a3b7a7b692b6) = box12268_13_gram5_run0 :=
  box12268_13_gram5_run0_eq

private def box12268_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram5_run0 0 0 6 8 (-59283276666803) false).map Grid.toRows)
private def box12268_13_gram5_left : Option (Grid 12) := box12268_13_gram5_leftRows.map Grid.ofRows
private theorem box12268_13_gram5_left_eq : splitChild? row12268Orientation.signs box12268_13_gram5_run0 0 0 6 8 (-59283276666803) false = box12268_13_gram5_left := by decide +kernel

private def box12268_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram5_run0 0 0 6 8 (-59283276666803) true).map Grid.toRows)
private def box12268_13_gram5_right : Option (Grid 12) := box12268_13_gram5_rightRows.map Grid.ofRows
private theorem box12268_13_gram5_right_eq : splitChild? row12268Orientation.signs box12268_13_gram5_run0 0 0 6 8 (-59283276666803) true = box12268_13_gram5_right := by decide +kernel

private def box12268_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram5_left.bind (run row12268Orientation.signs 17 0x91a49174a9b291b2b1a2b982a142b132a132213032b882b6b2964296b386a3869286))).map Grid.toRows)
private def box12268_13_gram6_run0 : Option (Grid 12) := box12268_13_gram6_run0Rows.map Grid.ofRows
private theorem box12268_13_gram6_run0_eq : (box12268_13_gram5_left.bind (run row12268Orientation.signs 17 0x91a49174a9b291b2b1a2b982a142b132a132213032b882b6b2964296b386a3869286)) = box12268_13_gram6_run0 := by decide +kernel

private theorem box12268_13_gram6_run : box12268_13_gram5_left.bind (run row12268Orientation.signs 17 0x91a49174a9b291b2b1a2b982a142b132a132213032b882b6b2964296b386a3869286) = box12268_13_gram6_run0 :=
  box12268_13_gram6_run0_eq

def box12268_13_gram6 : Tree 12 := .close 17 0x91a49174a9b291b2b1a2b982a142b132a132213032b882b6b2964296b386a3869286
private theorem box12268_13_gram6_checked : box12268_13_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram6_run (by decide +kernel)

private def box12268_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram5_right.bind (run row12268Orientation.signs 1 0xa386))).map Grid.toRows)
private def box12268_13_gram7_run0 : Option (Grid 12) := box12268_13_gram7_run0Rows.map Grid.ofRows
private theorem box12268_13_gram7_run0_eq : (box12268_13_gram5_right.bind (run row12268Orientation.signs 1 0xa386)) = box12268_13_gram7_run0 := by decide +kernel

private theorem box12268_13_gram7_run : box12268_13_gram5_right.bind (run row12268Orientation.signs 1 0xa386) = box12268_13_gram7_run0 :=
  box12268_13_gram7_run0_eq

private def box12268_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram7_run0 0 0 6 11 (-131402556812758) false).map Grid.toRows)
private def box12268_13_gram7_left : Option (Grid 12) := box12268_13_gram7_leftRows.map Grid.ofRows
private theorem box12268_13_gram7_left_eq : splitChild? row12268Orientation.signs box12268_13_gram7_run0 0 0 6 11 (-131402556812758) false = box12268_13_gram7_left := by decide +kernel

private def box12268_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram7_run0 0 0 6 11 (-131402556812758) true).map Grid.toRows)
private def box12268_13_gram7_right : Option (Grid 12) := box12268_13_gram7_rightRows.map Grid.ofRows
private theorem box12268_13_gram7_right_eq : splitChild? row12268Orientation.signs box12268_13_gram7_run0 0 0 6 11 (-131402556812758) true = box12268_13_gram7_right := by decide +kernel

private def box12268_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram7_left.bind (run row12268Orientation.signs 12 0x304143a6a375a56364ba64b965b853b863b7a7b6b386b376))).map Grid.toRows)
private def box12268_13_gram8_run0 : Option (Grid 12) := box12268_13_gram8_run0Rows.map Grid.ofRows
private theorem box12268_13_gram8_run0_eq : (box12268_13_gram7_left.bind (run row12268Orientation.signs 12 0x304143a6a375a56364ba64b965b853b863b7a7b6b386b376)) = box12268_13_gram8_run0 := by decide +kernel

private theorem box12268_13_gram8_run : box12268_13_gram7_left.bind (run row12268Orientation.signs 12 0x304143a6a375a56364ba64b965b853b863b7a7b6b386b376) = box12268_13_gram8_run0 :=
  box12268_13_gram8_run0_eq

def box12268_13_gram8 : Tree 12 := .close 12 0x304143a6a375a56364ba64b965b853b863b7a7b6b386b376
private theorem box12268_13_gram8_checked : box12268_13_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram8_run (by decide +kernel)

private def box12268_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram7_right.bind (run row12268Orientation.signs 7 0x403174a643a64296a375a7b672b6))).map Grid.toRows)
private def box12268_13_gram9_run0 : Option (Grid 12) := box12268_13_gram9_run0Rows.map Grid.ofRows
private theorem box12268_13_gram9_run0_eq : (box12268_13_gram7_right.bind (run row12268Orientation.signs 7 0x403174a643a64296a375a7b672b6)) = box12268_13_gram9_run0 := by decide +kernel

private theorem box12268_13_gram9_run : box12268_13_gram7_right.bind (run row12268Orientation.signs 7 0x403174a643a64296a375a7b672b6) = box12268_13_gram9_run0 :=
  box12268_13_gram9_run0_eq

private def box12268_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram9_run0 0 0 6 8 (-43482784384566) false).map Grid.toRows)
private def box12268_13_gram9_left : Option (Grid 12) := box12268_13_gram9_leftRows.map Grid.ofRows
private theorem box12268_13_gram9_left_eq : splitChild? row12268Orientation.signs box12268_13_gram9_run0 0 0 6 8 (-43482784384566) false = box12268_13_gram9_left := by decide +kernel

private def box12268_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram9_run0 0 0 6 8 (-43482784384566) true).map Grid.toRows)
private def box12268_13_gram9_right : Option (Grid 12) := box12268_13_gram9_rightRows.map Grid.ofRows
private theorem box12268_13_gram9_right_eq : splitChild? row12268Orientation.signs box12268_13_gram9_run0 0 0 6 8 (-43482784384566) true = box12268_13_gram9_right := by decide +kernel

private def box12268_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram9_left.bind (run row12268Orientation.signs 15 0x3241213032b843a64296b3869286328682b5b285a3b763b782b6b386a386))).map Grid.toRows)
private def box12268_13_gram10_run0 : Option (Grid 12) := box12268_13_gram10_run0Rows.map Grid.ofRows
private theorem box12268_13_gram10_run0_eq : (box12268_13_gram9_left.bind (run row12268Orientation.signs 15 0x3241213032b843a64296b3869286328682b5b285a3b763b782b6b386a386)) = box12268_13_gram10_run0 := by decide +kernel

private theorem box12268_13_gram10_run : box12268_13_gram9_left.bind (run row12268Orientation.signs 15 0x3241213032b843a64296b3869286328682b5b285a3b763b782b6b386a386) = box12268_13_gram10_run0 :=
  box12268_13_gram10_run0_eq

def box12268_13_gram10 : Tree 12 := .close 15 0x3241213032b843a64296b3869286328682b5b285a3b763b782b6b386a386
private theorem box12268_13_gram10_checked : box12268_13_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_13_gram10_run (by decide +kernel)

private def box12268_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram9_right.bind (run row12268Orientation.signs 32 0x43212130321042b943b7b28532a421a4a17482a342a37453b4a243a2a3424271423121304310321021b95497b197a197b186b1946194a9749174745340312130431054977453403143108173a9b24031431054ba75b872a8549787a643a6a5869586a2864031431065b853b8a3b7a8b687b687a643a6a986b386a386328640314310))).map Grid.toRows)
private def box12268_13_gram11_run0 : Option (Grid 12) := box12268_13_gram11_run0Rows.map Grid.ofRows
private theorem box12268_13_gram11_run0_eq : (box12268_13_gram9_right.bind (run row12268Orientation.signs 32 0x43212130321042b943b7b28532a421a4a17482a342a37453b4a243a2a3424271423121304310321021b95497b197a197b186b1946194a9749174745340312130431054977453403143108173a9b24031431054ba75b872a8549787a643a6a5869586a2864031431065b853b8a3b7a8b687b687a643a6a986b386a386328640314310)) = box12268_13_gram11_run0 := by decide +kernel

private def box12268_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram11_run0.bind (run row12268Orientation.signs 32 0x43212130321042b943b7b28532a421a4a17482a342a37453b4a243a2a3424271423121304310321021b95497b197a197b186b1946194a97491747453403121304310))).map Grid.toRows)
private def box12268_13_gram11_run32 : Option (Grid 12) := box12268_13_gram11_run32Rows.map Grid.ofRows
private theorem box12268_13_gram11_run32_eq : (box12268_13_gram11_run0.bind (run row12268Orientation.signs 32 0x43212130321042b943b7b28532a421a4a17482a342a37453b4a243a2a3424271423121304310321021b95497b197a197b186b1946194a97491747453403121304310)) = box12268_13_gram11_run32 := by decide +kernel

private def box12268_13_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_gram11_run32.bind (run row12268Orientation.signs 1 0x4321))).map Grid.toRows)
private def box12268_13_gram11_run64 : Option (Grid 12) := box12268_13_gram11_run64Rows.map Grid.ofRows
private theorem box12268_13_gram11_run64_eq : (box12268_13_gram11_run32.bind (run row12268Orientation.signs 1 0x4321)) = box12268_13_gram11_run64 := by decide +kernel

private theorem box12268_13_gram11_run : box12268_13_gram9_right.bind (run row12268Orientation.signs 65 0x43212130321042b943b7b28532a421a4a17482a342a37453b4a243a2a3424271423121304310321021b95497b197a197b186b1946194a9749174745340312130431054977453403143108173a9b24031431054ba75b872a8549787a643a6a5869586a2864031431065b853b8a3b7a8b687b687a643a6a986b386a386328640314310) = box12268_13_gram11_run64 :=
  run_from_eq row12268Orientation.signs 32 33 0x43212130321042b943b7b28532a421a4a17482a342a37453b4a243a2a3424271423121304310321021b95497b197a197b186b1946194a9749174745340312130431054977453403143108173a9b24031431054ba75b872a8549787a643a6a5869586a2864031431065b853b8a3b7a8b687b687a643a6a986b386a386328640314310 box12268_13_gram11_run0_eq (run_from_eq row12268Orientation.signs 32 1 0x43212130321042b943b7b28532a421a4a17482a342a37453b4a243a2a3424271423121304310321021b95497b197a197b186b1946194a97491747453403121304310 box12268_13_gram11_run32_eq (box12268_13_gram11_run64_eq))

def box12268_13_gram11 : Tree 12 := .close 65 0x43212130321042b943b7b28532a421a4a17482a342a37453b4a243a2a3424271423121304310321021b95497b197a197b186b1946194a9749174745340312130431054977453403143108173a9b24031431054ba75b872a8549787a643a6a5869586a2864031431065b853b8a3b7a8b687b687a643a6a986b386a386328640314310
private theorem box12268_13_gram11_checked : box12268_13_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box12268_13_gram11_run (by decide +kernel)

def box12268_13_gram9 : Tree 12 := .split 7 0x403174a643a64296a375a7b672b6 6 8 (-43482784384566) box12268_13_gram10 box12268_13_gram11
private theorem box12268_13_gram9_checked : box12268_13_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram9_run box12268_13_gram9_left_eq box12268_13_gram9_right_eq box12268_13_gram10_checked box12268_13_gram11_checked

def box12268_13_gram7 : Tree 12 := .split 1 0xa386 6 11 (-131402556812758) box12268_13_gram8 box12268_13_gram9
private theorem box12268_13_gram7_checked : box12268_13_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram7_run box12268_13_gram7_left_eq box12268_13_gram7_right_eq box12268_13_gram8_checked box12268_13_gram9_checked

def box12268_13_gram5 : Tree 12 := .split 5 0x74a6a375a3b7a7b692b6 6 8 (-59283276666803) box12268_13_gram6 box12268_13_gram7
private theorem box12268_13_gram5_checked : box12268_13_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_13_gram5_run box12268_13_gram5_left_eq box12268_13_gram5_right_eq box12268_13_gram6_checked box12268_13_gram7_checked

def box12268_13_gram3 : Tree 12 := .split 15 0x82b5b28586b2a5b282b5b28563b782b5b685b28564ba64b965b782b6b386 6 11 (-147594929968165) box12268_13_gram4 box12268_13_gram5
theorem box12268_13_gram3_checked : box12268_13_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_13_gram3_run box12268_13_gram3_left_eq box12268_13_gram3_right_eq box12268_13_gram4_checked box12268_13_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
