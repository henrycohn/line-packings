module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12268 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12268_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12268Pattern row12268Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12268_2_start : Option (Grid 12) := box12268_2_startRows.map Grid.ofRows
private theorem box12268_2_start_eq : (some (angleStart row12268Pattern row12268Cuts (204526754952379, 204896190859312))) = box12268_2_start := by decide +kernel

private def box12268_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_start.bind (run row12268Orientation.signs 11 0x32102130321021303210213074b9b19782b5b2a58753))).map Grid.toRows)
private def box12268_2_gram0_run0 : Option (Grid 12) := box12268_2_gram0_run0Rows.map Grid.ofRows
private theorem box12268_2_gram0_run0_eq : (box12268_2_start.bind (run row12268Orientation.signs 11 0x32102130321021303210213074b9b19782b5b2a58753)) = box12268_2_gram0_run0 := by decide +kernel

private theorem box12268_2_gram0_run : box12268_2_start.bind (run row12268Orientation.signs 11 0x32102130321021303210213074b9b19782b5b2a58753) = box12268_2_gram0_run0 :=
  box12268_2_gram0_run0_eq

private def box12268_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram0_run0 0 0 6 8 (-110324860391599) false).map Grid.toRows)
private def box12268_2_gram0_left : Option (Grid 12) := box12268_2_gram0_leftRows.map Grid.ofRows
private theorem box12268_2_gram0_left_eq : splitChild? row12268Orientation.signs box12268_2_gram0_run0 0 0 6 8 (-110324860391599) false = box12268_2_gram0_left := by decide +kernel

private def box12268_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram0_run0 0 0 6 8 (-110324860391599) true).map Grid.toRows)
private def box12268_2_gram0_right : Option (Grid 12) := box12268_2_gram0_rightRows.map Grid.ofRows
private theorem box12268_2_gram0_right_eq : splitChild? row12268Orientation.signs box12268_2_gram0_run0 0 0 6 8 (-110324860391599) true = box12268_2_gram0_right := by decide +kernel

private def box12268_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram0_left.bind (run row12268Orientation.signs 32 0xb852b2a12130321032a8a3b7b1978296a38682b5b28591a4a19486a3b183a753a9b2a5b291b281a2a13292712130321032a8a3b78296928682b5b28591a4a19486a382a3a753a9b2a5b291b2a13292712130321032a8a3b77296a386928682b5b28591a486a382a3a753a9b2a5b291b2a1322130321063a832a8a3b782b5b285a753a5b22130321032a8a3b7a786a386928682b5b28586a3213032a8a3b7a786a38682b5b28586a3b1838173a3b782a68796a786b386a386))).map Grid.toRows)
private def box12268_2_gram1_run0 : Option (Grid 12) := box12268_2_gram1_run0Rows.map Grid.ofRows
private theorem box12268_2_gram1_run0_eq : (box12268_2_gram0_left.bind (run row12268Orientation.signs 32 0xb852b2a12130321032a8a3b7b1978296a38682b5b28591a4a19486a3b183a753a9b2a5b291b281a2a13292712130321032a8a3b78296928682b5b28591a4a19486a382a3a753a9b2a5b291b2a13292712130321032a8a3b77296a386928682b5b28591a486a382a3a753a9b2a5b291b2a1322130321063a832a8a3b782b5b285a753a5b22130321032a8a3b7a786a386928682b5b28586a3213032a8a3b7a786a38682b5b28586a3b1838173a3b782a68796a786b386a386)) = box12268_2_gram1_run0 := by decide +kernel

private def box12268_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram1_run0.bind (run row12268Orientation.signs 32 0xb852b2a12130321032a8a3b7b1978296a38682b5b28591a4a19486a3b183a753a9b2a5b291b281a2a13292712130321032a8a3b78296928682b5b28591a4a19486a382a3a753a9b2a5b291b2a13292712130321032a8a3b77296a386928682b5b28591a486a382a3a753a9b2a5b291b2a1322130321063a8))).map Grid.toRows)
private def box12268_2_gram1_run32 : Option (Grid 12) := box12268_2_gram1_run32Rows.map Grid.ofRows
private theorem box12268_2_gram1_run32_eq : (box12268_2_gram1_run0.bind (run row12268Orientation.signs 32 0xb852b2a12130321032a8a3b7b1978296a38682b5b28591a4a19486a3b183a753a9b2a5b291b281a2a13292712130321032a8a3b78296928682b5b28591a4a19486a382a3a753a9b2a5b291b2a13292712130321032a8a3b77296a386928682b5b28591a486a382a3a753a9b2a5b291b2a1322130321063a8)) = box12268_2_gram1_run32 := by decide +kernel

private def box12268_2_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram1_run32.bind (run row12268Orientation.signs 28 0xb852b2a12130321032a8a3b7b1978296a38682b5b28591a4a19486a3b183a753a9b2a5b291b281a2a13292712130321032a8a3b782969286))).map Grid.toRows)
private def box12268_2_gram1_run64 : Option (Grid 12) := box12268_2_gram1_run64Rows.map Grid.ofRows
private theorem box12268_2_gram1_run64_eq : (box12268_2_gram1_run32.bind (run row12268Orientation.signs 28 0xb852b2a12130321032a8a3b7b1978296a38682b5b28591a4a19486a3b183a753a9b2a5b291b281a2a13292712130321032a8a3b782969286)) = box12268_2_gram1_run64 := by decide +kernel

private theorem box12268_2_gram1_run : box12268_2_gram0_left.bind (run row12268Orientation.signs 92 0xb852b2a12130321032a8a3b7b1978296a38682b5b28591a4a19486a3b183a753a9b2a5b291b281a2a13292712130321032a8a3b78296928682b5b28591a4a19486a382a3a753a9b2a5b291b2a13292712130321032a8a3b77296a386928682b5b28591a486a382a3a753a9b2a5b291b2a1322130321063a832a8a3b782b5b285a753a5b22130321032a8a3b7a786a386928682b5b28586a3213032a8a3b7a786a38682b5b28586a3b1838173a3b782a68796a786b386a386) = box12268_2_gram1_run64 :=
  run_from_eq row12268Orientation.signs 32 60 0xb852b2a12130321032a8a3b7b1978296a38682b5b28591a4a19486a3b183a753a9b2a5b291b281a2a13292712130321032a8a3b78296928682b5b28591a4a19486a382a3a753a9b2a5b291b2a13292712130321032a8a3b77296a386928682b5b28591a486a382a3a753a9b2a5b291b2a1322130321063a832a8a3b782b5b285a753a5b22130321032a8a3b7a786a386928682b5b28586a3213032a8a3b7a786a38682b5b28586a3b1838173a3b782a68796a786b386a386 box12268_2_gram1_run0_eq (run_from_eq row12268Orientation.signs 32 28 0xb852b2a12130321032a8a3b7b1978296a38682b5b28591a4a19486a3b183a753a9b2a5b291b281a2a13292712130321032a8a3b78296928682b5b28591a4a19486a382a3a753a9b2a5b291b2a13292712130321032a8a3b77296a386928682b5b28591a486a382a3a753a9b2a5b291b2a1322130321063a8 box12268_2_gram1_run32_eq (box12268_2_gram1_run64_eq))

def box12268_2_gram1 : Tree 12 := .close 92 0xb852b2a12130321032a8a3b7b1978296a38682b5b28591a4a19486a3b183a753a9b2a5b291b281a2a13292712130321032a8a3b78296928682b5b28591a4a19486a382a3a753a9b2a5b291b2a13292712130321032a8a3b77296a386928682b5b28591a486a382a3a753a9b2a5b291b2a1322130321063a832a8a3b782b5b285a753a5b22130321032a8a3b7a786a386928682b5b28586a3213032a8a3b7a786a38682b5b28586a3b1838173a3b782a68796a786b386a386
private theorem box12268_2_gram1_checked : box12268_2_gram1.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram1_run (by decide +kernel)

private theorem box12268_2_gram2_run : box12268_2_gram0_right.bind (run row12268Orientation.signs 0 0x0) = box12268_2_gram0_right :=
  run_from_zero row12268Orientation.signs 0 box12268_2_gram0_right

private def box12268_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram0_right 0 0 6 11 (-110324860391599) false).map Grid.toRows)
private def box12268_2_gram2_left : Option (Grid 12) := box12268_2_gram2_leftRows.map Grid.ofRows
private theorem box12268_2_gram2_left_eq : splitChild? row12268Orientation.signs box12268_2_gram0_right 0 0 6 11 (-110324860391599) false = box12268_2_gram2_left := by decide +kernel

private def box12268_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram0_right 0 0 6 11 (-110324860391599) true).map Grid.toRows)
private def box12268_2_gram2_right : Option (Grid 12) := box12268_2_gram2_rightRows.map Grid.ofRows
private theorem box12268_2_gram2_right_eq : splitChild? row12268Orientation.signs box12268_2_gram0_right 0 0 6 11 (-110324860391599) true = box12268_2_gram2_right := by decide +kernel

private def box12268_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram2_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386))).map Grid.toRows)
private def box12268_2_gram3_run0 : Option (Grid 12) := box12268_2_gram3_run0Rows.map Grid.ofRows
private theorem box12268_2_gram3_run0_eq : (box12268_2_gram2_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386)) = box12268_2_gram3_run0 := by decide +kernel

private theorem box12268_2_gram3_run : box12268_2_gram2_left.bind (run row12268Orientation.signs 3 0x64ba64b9b386) = box12268_2_gram3_run0 :=
  box12268_2_gram3_run0_eq

private def box12268_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram3_run0 0 0 6 8 (-63039195157743) false).map Grid.toRows)
private def box12268_2_gram3_left : Option (Grid 12) := box12268_2_gram3_leftRows.map Grid.ofRows
private theorem box12268_2_gram3_left_eq : splitChild? row12268Orientation.signs box12268_2_gram3_run0 0 0 6 8 (-63039195157743) false = box12268_2_gram3_left := by decide +kernel

private def box12268_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram3_run0 0 0 6 8 (-63039195157743) true).map Grid.toRows)
private def box12268_2_gram3_right : Option (Grid 12) := box12268_2_gram3_rightRows.map Grid.ofRows
private theorem box12268_2_gram3_right_eq : splitChild? row12268Orientation.signs box12268_2_gram3_run0 0 0 6 8 (-63039195157743) true = box12268_2_gram3_right := by decide +kernel

private def box12268_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram3_left.bind (run row12268Orientation.signs 17 0x21a7a7b6a19491b2a982b682213072b932b892b6928682b5b685b285b18382b6b386))).map Grid.toRows)
private def box12268_2_gram4_run0 : Option (Grid 12) := box12268_2_gram4_run0Rows.map Grid.ofRows
private theorem box12268_2_gram4_run0_eq : (box12268_2_gram3_left.bind (run row12268Orientation.signs 17 0x21a7a7b6a19491b2a982b682213072b932b892b6928682b5b685b285b18382b6b386)) = box12268_2_gram4_run0 := by decide +kernel

private theorem box12268_2_gram4_run : box12268_2_gram3_left.bind (run row12268Orientation.signs 17 0x21a7a7b6a19491b2a982b682213072b932b892b6928682b5b685b285b18382b6b386) = box12268_2_gram4_run0 :=
  box12268_2_gram4_run0_eq

def box12268_2_gram4 : Tree 12 := .close 17 0x21a7a7b6a19491b2a982b682213072b932b892b6928682b5b685b285b18382b6b386
private theorem box12268_2_gram4_checked : box12268_2_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram4_run (by decide +kernel)

private def box12268_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram3_right.bind (run row12268Orientation.signs 2 0xb68565b8))).map Grid.toRows)
private def box12268_2_gram5_run0 : Option (Grid 12) := box12268_2_gram5_run0Rows.map Grid.ofRows
private theorem box12268_2_gram5_run0_eq : (box12268_2_gram3_right.bind (run row12268Orientation.signs 2 0xb68565b8)) = box12268_2_gram5_run0 := by decide +kernel

private theorem box12268_2_gram5_run : box12268_2_gram3_right.bind (run row12268Orientation.signs 2 0xb68565b8) = box12268_2_gram5_run0 :=
  box12268_2_gram5_run0_eq

private def box12268_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram5_run0 0 0 6 11 (-154586213964989) false).map Grid.toRows)
private def box12268_2_gram5_left : Option (Grid 12) := box12268_2_gram5_leftRows.map Grid.ofRows
private theorem box12268_2_gram5_left_eq : splitChild? row12268Orientation.signs box12268_2_gram5_run0 0 0 6 11 (-154586213964989) false = box12268_2_gram5_left := by decide +kernel

private def box12268_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram5_run0 0 0 6 11 (-154586213964989) true).map Grid.toRows)
private def box12268_2_gram5_right : Option (Grid 12) := box12268_2_gram5_rightRows.map Grid.ofRows
private theorem box12268_2_gram5_right_eq : splitChild? row12268Orientation.signs box12268_2_gram5_run0 0 0 6 11 (-154586213964989) true = box12268_2_gram5_right := by decide +kernel

private def box12268_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram5_left.bind (run row12268Orientation.signs 19 0x4321213042b932b843b6b4a64296b37682b5b685b28564ba64b965b863b792b682b6b4a6b386))).map Grid.toRows)
private def box12268_2_gram6_run0 : Option (Grid 12) := box12268_2_gram6_run0Rows.map Grid.ofRows
private theorem box12268_2_gram6_run0_eq : (box12268_2_gram5_left.bind (run row12268Orientation.signs 19 0x4321213042b932b843b6b4a64296b37682b5b685b28564ba64b965b863b792b682b6b4a6b386)) = box12268_2_gram6_run0 := by decide +kernel

private theorem box12268_2_gram6_run : box12268_2_gram5_left.bind (run row12268Orientation.signs 19 0x4321213042b932b843b6b4a64296b37682b5b685b28564ba64b965b863b792b682b6b4a6b386) = box12268_2_gram6_run0 :=
  box12268_2_gram6_run0_eq

def box12268_2_gram6 : Tree 12 := .close 19 0x4321213042b932b843b6b4a64296b37682b5b685b28564ba64b965b863b792b682b6b4a6b386
private theorem box12268_2_gram6_checked : box12268_2_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram6_run (by decide +kernel)

private def box12268_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6))).map Grid.toRows)
private def box12268_2_gram7_run0 : Option (Grid 12) := box12268_2_gram7_run0Rows.map Grid.ofRows
private theorem box12268_2_gram7_run0_eq : (box12268_2_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6)) = box12268_2_gram7_run0 := by decide +kernel

private theorem box12268_2_gram7_run : box12268_2_gram5_right.bind (run row12268Orientation.signs 3 0xa3b7a7b692b6) = box12268_2_gram7_run0 :=
  box12268_2_gram7_run0_eq

private def box12268_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram7_run0 0 0 6 8 (-39396362540815) false).map Grid.toRows)
private def box12268_2_gram7_left : Option (Grid 12) := box12268_2_gram7_leftRows.map Grid.ofRows
private theorem box12268_2_gram7_left_eq : splitChild? row12268Orientation.signs box12268_2_gram7_run0 0 0 6 8 (-39396362540815) false = box12268_2_gram7_left := by decide +kernel

private def box12268_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram7_run0 0 0 6 8 (-39396362540815) true).map Grid.toRows)
private def box12268_2_gram7_right : Option (Grid 12) := box12268_2_gram7_rightRows.map Grid.ofRows
private theorem box12268_2_gram7_right_eq : splitChild? row12268Orientation.signs box12268_2_gram7_run0 0 0 6 8 (-39396362540815) true = box12268_2_gram7_right := by decide +kernel

private def box12268_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram7_left.bind (run row12268Orientation.signs 32 0x9271726197212130321061ba72b9b19721969286a17682b5b285b1a491a461a4a194a9b291b2a132613221303210a2869286328682b5b285b1a4a1322130a386328682b5b285617363b782b6b386))).map Grid.toRows)
private def box12268_2_gram8_run0 : Option (Grid 12) := box12268_2_gram8_run0Rows.map Grid.ofRows
private theorem box12268_2_gram8_run0_eq : (box12268_2_gram7_left.bind (run row12268Orientation.signs 32 0x9271726197212130321061ba72b9b19721969286a17682b5b285b1a491a461a4a194a9b291b2a132613221303210a2869286328682b5b285b1a4a1322130a386328682b5b285617363b782b6b386)) = box12268_2_gram8_run0 := by decide +kernel

private def box12268_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram8_run0.bind (run row12268Orientation.signs 7 0x9271726197212130321061ba72b9))).map Grid.toRows)
private def box12268_2_gram8_run32 : Option (Grid 12) := box12268_2_gram8_run32Rows.map Grid.ofRows
private theorem box12268_2_gram8_run32_eq : (box12268_2_gram8_run0.bind (run row12268Orientation.signs 7 0x9271726197212130321061ba72b9)) = box12268_2_gram8_run32 := by decide +kernel

private theorem box12268_2_gram8_run : box12268_2_gram7_left.bind (run row12268Orientation.signs 39 0x9271726197212130321061ba72b9b19721969286a17682b5b285b1a491a461a4a194a9b291b2a132613221303210a2869286328682b5b285b1a4a1322130a386328682b5b285617363b782b6b386) = box12268_2_gram8_run32 :=
  run_from_eq row12268Orientation.signs 32 7 0x9271726197212130321061ba72b9b19721969286a17682b5b285b1a491a461a4a194a9b291b2a132613221303210a2869286328682b5b285b1a4a1322130a386328682b5b285617363b782b6b386 box12268_2_gram8_run0_eq (box12268_2_gram8_run32_eq)

def box12268_2_gram8 : Tree 12 := .close 39 0x9271726197212130321061ba72b9b19721969286a17682b5b285b1a491a461a4a194a9b291b2a132613221303210a2869286328682b5b285b1a4a1322130a386328682b5b285617363b782b6b386
private theorem box12268_2_gram8_checked : box12268_2_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram8_run (by decide +kernel)

private theorem box12268_2_gram9_run : box12268_2_gram7_right.bind (run row12268Orientation.signs 0 0x0) = box12268_2_gram7_right :=
  run_from_zero row12268Orientation.signs 0 box12268_2_gram7_right

private def box12268_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram7_right 0 0 6 11 (-132455537178294) false).map Grid.toRows)
private def box12268_2_gram9_left : Option (Grid 12) := box12268_2_gram9_leftRows.map Grid.ofRows
private theorem box12268_2_gram9_left_eq : splitChild? row12268Orientation.signs box12268_2_gram7_right 0 0 6 11 (-132455537178294) false = box12268_2_gram9_left := by decide +kernel

private def box12268_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram7_right 0 0 6 11 (-132455537178294) true).map Grid.toRows)
private def box12268_2_gram9_right : Option (Grid 12) := box12268_2_gram9_rightRows.map Grid.ofRows
private theorem box12268_2_gram9_right_eq : splitChild? row12268Orientation.signs box12268_2_gram7_right 0 0 6 11 (-132455537178294) true = box12268_2_gram9_right := by decide +kernel

private def box12268_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram9_left.bind (run row12268Orientation.signs 31 0x631061bab186b176a176b1a461a46082a142a13260323241213043b6b4a64296b386a386a2863286b37682b5b285617364ba64b963b7a7b692b682b6b386))).map Grid.toRows)
private def box12268_2_gram10_run0 : Option (Grid 12) := box12268_2_gram10_run0Rows.map Grid.ofRows
private theorem box12268_2_gram10_run0_eq : (box12268_2_gram9_left.bind (run row12268Orientation.signs 31 0x631061bab186b176a176b1a461a46082a142a13260323241213043b6b4a64296b386a386a2863286b37682b5b285617364ba64b963b7a7b692b682b6b386)) = box12268_2_gram10_run0 := by decide +kernel

private theorem box12268_2_gram10_run : box12268_2_gram9_left.bind (run row12268Orientation.signs 31 0x631061bab186b176a176b1a461a46082a142a13260323241213043b6b4a64296b386a386a2863286b37682b5b285617364ba64b963b7a7b692b682b6b386) = box12268_2_gram10_run0 :=
  box12268_2_gram10_run0_eq

def box12268_2_gram10 : Tree 12 := .close 31 0x631061bab186b176a176b1a461a46082a142a13260323241213043b6b4a64296b386a386a2863286b37682b5b285617364ba64b963b7a7b692b682b6b386
private theorem box12268_2_gram10_checked : box12268_2_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram10_run (by decide +kernel)

private def box12268_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram9_right.bind (run row12268Orientation.signs 4 0x74a665b8a9b7a7b6))).map Grid.toRows)
private def box12268_2_gram11_run0 : Option (Grid 12) := box12268_2_gram11_run0Rows.map Grid.ofRows
private theorem box12268_2_gram11_run0_eq : (box12268_2_gram9_right.bind (run row12268Orientation.signs 4 0x74a665b8a9b7a7b6)) = box12268_2_gram11_run0 := by decide +kernel

private theorem box12268_2_gram11_run : box12268_2_gram9_right.bind (run row12268Orientation.signs 4 0x74a665b8a9b7a7b6) = box12268_2_gram11_run0 :=
  box12268_2_gram11_run0_eq

private def box12268_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram11_run0 0 0 6 8 (-27574946232351) false).map Grid.toRows)
private def box12268_2_gram11_left : Option (Grid 12) := box12268_2_gram11_leftRows.map Grid.ofRows
private theorem box12268_2_gram11_left_eq : splitChild? row12268Orientation.signs box12268_2_gram11_run0 0 0 6 8 (-27574946232351) false = box12268_2_gram11_left := by decide +kernel

private def box12268_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram11_run0 0 0 6 8 (-27574946232351) true).map Grid.toRows)
private def box12268_2_gram11_right : Option (Grid 12) := box12268_2_gram11_rightRows.map Grid.ofRows
private theorem box12268_2_gram11_right_eq : splitChild? row12268Orientation.signs box12268_2_gram11_run0 0 0 6 8 (-27574946232351) true = box12268_2_gram11_right := by decide +kernel

private def box12268_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram11_left.bind (run row12268Orientation.signs 32 0x219661a491747453a142a1329271a34142a0648061302130431032103286a086437591a460826052a132a0414031213043103210a3b763b75497b3863286508643756052a1324031213054ba72a863b7549787a684a64296a5869586b386a3865386a2869286328650864375826554ba65b863b75497a8b682b6a5869586b386))).map Grid.toRows)
private def box12268_2_gram12_run0 : Option (Grid 12) := box12268_2_gram12_run0Rows.map Grid.ofRows
private theorem box12268_2_gram12_run0_eq : (box12268_2_gram11_left.bind (run row12268Orientation.signs 32 0x219661a491747453a142a1329271a34142a0648061302130431032103286a086437591a460826052a132a0414031213043103210a3b763b75497b3863286508643756052a1324031213054ba72a863b7549787a684a64296a5869586b386a3865386a2869286328650864375826554ba65b863b75497a8b682b6a5869586b386)) = box12268_2_gram12_run0 := by decide +kernel

private def box12268_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram12_run0.bind (run row12268Orientation.signs 32 0x219661a491747453a142a1329271a34142a0648061302130431032103286a086437591a460826052a132a0414031213043103210a3b763b75497b38632865086))).map Grid.toRows)
private def box12268_2_gram12_run32 : Option (Grid 12) := box12268_2_gram12_run32Rows.map Grid.ofRows
private theorem box12268_2_gram12_run32_eq : (box12268_2_gram12_run0.bind (run row12268Orientation.signs 32 0x219661a491747453a142a1329271a34142a0648061302130431032103286a086437591a460826052a132a0414031213043103210a3b763b75497b38632865086)) = box12268_2_gram12_run32 := by decide +kernel

private theorem box12268_2_gram12_run : box12268_2_gram11_left.bind (run row12268Orientation.signs 64 0x219661a491747453a142a1329271a34142a0648061302130431032103286a086437591a460826052a132a0414031213043103210a3b763b75497b3863286508643756052a1324031213054ba72a863b7549787a684a64296a5869586b386a3865386a2869286328650864375826554ba65b863b75497a8b682b6a5869586b386) = box12268_2_gram12_run32 :=
  run_from_eq row12268Orientation.signs 32 32 0x219661a491747453a142a1329271a34142a0648061302130431032103286a086437591a460826052a132a0414031213043103210a3b763b75497b3863286508643756052a1324031213054ba72a863b7549787a684a64296a5869586b386a3865386a2869286328650864375826554ba65b863b75497a8b682b6a5869586b386 box12268_2_gram12_run0_eq (box12268_2_gram12_run32_eq)

def box12268_2_gram12 : Tree 12 := .close 64 0x219661a491747453a142a1329271a34142a0648061302130431032103286a086437591a460826052a132a0414031213043103210a3b763b75497b3863286508643756052a1324031213054ba72a863b7549787a684a64296a5869586b386a3865386a2869286328650864375826554ba65b863b75497a8b682b6a5869586b386
private theorem box12268_2_gram12_checked : box12268_2_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram12_run (by decide +kernel)

private def box12268_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram11_right.bind (run row12268Orientation.signs 32 0x61949174918371836183745343a281a2a14242a06480613021304310321093b83286a0866082a0524031213063b7549787a69586b386a386a28632865086a5764375826565b8549863b75497a8b684a68496429695869286))).map Grid.toRows)
private def box12268_2_gram13_run0 : Option (Grid 12) := box12268_2_gram13_run0Rows.map Grid.ofRows
private theorem box12268_2_gram13_run0_eq : (box12268_2_gram11_right.bind (run row12268Orientation.signs 32 0x61949174918371836183745343a281a2a14242a06480613021304310321093b83286a0866082a0524031213063b7549787a69586b386a386a28632865086a5764375826565b8549863b75497a8b684a68496429695869286)) = box12268_2_gram13_run0 := by decide +kernel

private def box12268_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram13_run0.bind (run row12268Orientation.signs 12 0x61949174918371836183745343a281a2a14242a064806130))).map Grid.toRows)
private def box12268_2_gram13_run32 : Option (Grid 12) := box12268_2_gram13_run32Rows.map Grid.ofRows
private theorem box12268_2_gram13_run32_eq : (box12268_2_gram13_run0.bind (run row12268Orientation.signs 12 0x61949174918371836183745343a281a2a14242a064806130)) = box12268_2_gram13_run32 := by decide +kernel

private theorem box12268_2_gram13_run : box12268_2_gram11_right.bind (run row12268Orientation.signs 44 0x61949174918371836183745343a281a2a14242a06480613021304310321093b83286a0866082a0524031213063b7549787a69586b386a386a28632865086a5764375826565b8549863b75497a8b684a68496429695869286) = box12268_2_gram13_run32 :=
  run_from_eq row12268Orientation.signs 32 12 0x61949174918371836183745343a281a2a14242a06480613021304310321093b83286a0866082a0524031213063b7549787a69586b386a386a28632865086a5764375826565b8549863b75497a8b684a68496429695869286 box12268_2_gram13_run0_eq (box12268_2_gram13_run32_eq)

def box12268_2_gram13 : Tree 12 := .close 44 0x61949174918371836183745343a281a2a14242a06480613021304310321093b83286a0866082a0524031213063b7549787a69586b386a386a28632865086a5764375826565b8549863b75497a8b684a68496429695869286
private theorem box12268_2_gram13_checked : box12268_2_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box12268_2_gram13_run (by decide +kernel)

def box12268_2_gram11 : Tree 12 := .split 4 0x74a665b8a9b7a7b6 6 8 (-27574946232351) box12268_2_gram12 box12268_2_gram13
private theorem box12268_2_gram11_checked : box12268_2_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram11_run box12268_2_gram11_left_eq box12268_2_gram11_right_eq box12268_2_gram12_checked box12268_2_gram13_checked

def box12268_2_gram9 : Tree 12 := .split 0 0x0 6 11 (-132455537178294) box12268_2_gram10 box12268_2_gram11
private theorem box12268_2_gram9_checked : box12268_2_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram9_run box12268_2_gram9_left_eq box12268_2_gram9_right_eq box12268_2_gram10_checked box12268_2_gram11_checked

def box12268_2_gram7 : Tree 12 := .split 3 0xa3b7a7b692b6 6 8 (-39396362540815) box12268_2_gram8 box12268_2_gram9
private theorem box12268_2_gram7_checked : box12268_2_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram7_run box12268_2_gram7_left_eq box12268_2_gram7_right_eq box12268_2_gram8_checked box12268_2_gram9_checked

def box12268_2_gram5 : Tree 12 := .split 2 0xb68565b8 6 11 (-154586213964989) box12268_2_gram6 box12268_2_gram7
private theorem box12268_2_gram5_checked : box12268_2_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram5_run box12268_2_gram5_left_eq box12268_2_gram5_right_eq box12268_2_gram6_checked box12268_2_gram7_checked

def box12268_2_gram3 : Tree 12 := .split 3 0x64ba64b9b386 6 8 (-63039195157743) box12268_2_gram4 box12268_2_gram5
private theorem box12268_2_gram3_checked : box12268_2_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_2_gram3_run box12268_2_gram3_left_eq box12268_2_gram3_right_eq box12268_2_gram4_checked box12268_2_gram5_checked

private theorem box12268_2_gram14_run : box12268_2_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_2_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_2_gram2_right

private def box12268_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram2_right 0 0 6 8 (-63039195157743) false).map Grid.toRows)
private def box12268_2_gram14_left : Option (Grid 12) := box12268_2_gram14_leftRows.map Grid.ofRows
private theorem box12268_2_gram14_left_eq : splitChild? row12268Orientation.signs box12268_2_gram2_right 0 0 6 8 (-63039195157743) false = box12268_2_gram14_left := by decide +kernel

private def box12268_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram2_right 0 0 6 8 (-63039195157743) true).map Grid.toRows)
private def box12268_2_gram14_right : Option (Grid 12) := box12268_2_gram14_rightRows.map Grid.ofRows
private theorem box12268_2_gram14_right_eq : splitChild? row12268Orientation.signs box12268_2_gram2_right 0 0 6 8 (-63039195157743) true = box12268_2_gram14_right := by decide +kernel

private theorem box12268_2_gram15_run : box12268_2_gram14_left.bind (run row12268Orientation.signs 0 0x0) = box12268_2_gram14_left :=
  run_from_zero row12268Orientation.signs 0 box12268_2_gram14_left

private def box12268_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram14_left 0 0 6 11 (-63039195157743) false).map Grid.toRows)
private def box12268_2_gram15_left : Option (Grid 12) := box12268_2_gram15_leftRows.map Grid.ofRows
private theorem box12268_2_gram15_left_eq : splitChild? row12268Orientation.signs box12268_2_gram14_left 0 0 6 11 (-63039195157743) false = box12268_2_gram15_left := by decide +kernel

private def box12268_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram14_left 0 0 6 11 (-63039195157743) true).map Grid.toRows)
private def box12268_2_gram15_right : Option (Grid 12) := box12268_2_gram15_rightRows.map Grid.ofRows
private theorem box12268_2_gram15_right_eq : splitChild? row12268Orientation.signs box12268_2_gram14_left 0 0 6 11 (-63039195157743) true = box12268_2_gram15_right := by decide +kernel

private def box12268_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram15_left.bind (run row12268Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12268_2_gram16_run0 : Option (Grid 12) := box12268_2_gram16_run0Rows.map Grid.ofRows
private theorem box12268_2_gram16_run0_eq : (box12268_2_gram15_left.bind (run row12268Orientation.signs 1 0xb386)) = box12268_2_gram16_run0 := by decide +kernel

private theorem box12268_2_gram16_run : box12268_2_gram15_left.bind (run row12268Orientation.signs 1 0xb386) = box12268_2_gram16_run0 :=
  box12268_2_gram16_run0_eq

private def box12268_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram16_run0 0 0 6 8 (-86682027774671) false).map Grid.toRows)
private def box12268_2_gram16_left : Option (Grid 12) := box12268_2_gram16_leftRows.map Grid.ofRows
private theorem box12268_2_gram16_left_eq : splitChild? row12268Orientation.signs box12268_2_gram16_run0 0 0 6 8 (-86682027774671) false = box12268_2_gram16_left := by decide +kernel

private def box12268_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram16_run0 0 0 6 8 (-86682027774671) true).map Grid.toRows)
private def box12268_2_gram16_right : Option (Grid 12) := box12268_2_gram16_rightRows.map Grid.ofRows
private theorem box12268_2_gram16_right_eq : splitChild? row12268Orientation.signs box12268_2_gram16_run0 0 0 6 8 (-86682027774671) true = box12268_2_gram16_right := by decide +kernel

private def box12268_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram16_left.bind (run row12268Orientation.signs 5 0x82b5b296b386a3869286))).map Grid.toRows)
private def box12268_2_gram17_run0 : Option (Grid 12) := box12268_2_gram17_run0Rows.map Grid.ofRows
private theorem box12268_2_gram17_run0_eq : (box12268_2_gram16_left.bind (run row12268Orientation.signs 5 0x82b5b296b386a3869286)) = box12268_2_gram17_run0 := by decide +kernel

private theorem box12268_2_gram17_run : box12268_2_gram16_left.bind (run row12268Orientation.signs 5 0x82b5b296b386a3869286) = box12268_2_gram17_run0 :=
  box12268_2_gram17_run0_eq

private def box12268_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram17_run0 0 0 6 11 (-86682027774671) false).map Grid.toRows)
private def box12268_2_gram17_left : Option (Grid 12) := box12268_2_gram17_leftRows.map Grid.ofRows
private theorem box12268_2_gram17_left_eq : splitChild? row12268Orientation.signs box12268_2_gram17_run0 0 0 6 11 (-86682027774671) false = box12268_2_gram17_left := by decide +kernel

private def box12268_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram17_run0 0 0 6 11 (-86682027774671) true).map Grid.toRows)
private def box12268_2_gram17_right : Option (Grid 12) := box12268_2_gram17_rightRows.map Grid.ofRows
private theorem box12268_2_gram17_right_eq : splitChild? row12268Orientation.signs box12268_2_gram17_run0 0 0 6 11 (-86682027774671) true = box12268_2_gram17_right := by decide +kernel

private def box12268_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram17_left.bind (run row12268Orientation.signs 17 0x312032b8219772b67296928682b5b28591a4a1838173a9b7a3b7a7b687b682b6b386))).map Grid.toRows)
private def box12268_2_gram18_run0 : Option (Grid 12) := box12268_2_gram18_run0Rows.map Grid.ofRows
private theorem box12268_2_gram18_run0_eq : (box12268_2_gram17_left.bind (run row12268Orientation.signs 17 0x312032b8219772b67296928682b5b28591a4a1838173a9b7a3b7a7b687b682b6b386)) = box12268_2_gram18_run0 := by decide +kernel

private theorem box12268_2_gram18_run : box12268_2_gram17_left.bind (run row12268Orientation.signs 17 0x312032b8219772b67296928682b5b28591a4a1838173a9b7a3b7a7b687b682b6b386) = box12268_2_gram18_run0 :=
  box12268_2_gram18_run0_eq

def box12268_2_gram18 : Tree 12 := .close 17 0x312032b8219772b67296928682b5b28591a4a1838173a9b7a3b7a7b687b682b6b386
private theorem box12268_2_gram18_checked : box12268_2_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram18_run (by decide +kernel)

private def box12268_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram17_right.bind (run row12268Orientation.signs 30 0x97212130321032a82197928682b5b28591a482a3a1322130321021977296928682b5b28591a4a9b697a6a98682b5b285a9b7a3b7a9b6a7b682b672b6))).map Grid.toRows)
private def box12268_2_gram19_run0 : Option (Grid 12) := box12268_2_gram19_run0Rows.map Grid.ofRows
private theorem box12268_2_gram19_run0_eq : (box12268_2_gram17_right.bind (run row12268Orientation.signs 30 0x97212130321032a82197928682b5b28591a482a3a1322130321021977296928682b5b28591a4a9b697a6a98682b5b285a9b7a3b7a9b6a7b682b672b6)) = box12268_2_gram19_run0 := by decide +kernel

private theorem box12268_2_gram19_run : box12268_2_gram17_right.bind (run row12268Orientation.signs 30 0x97212130321032a82197928682b5b28591a482a3a1322130321021977296928682b5b28591a4a9b697a6a98682b5b285a9b7a3b7a9b6a7b682b672b6) = box12268_2_gram19_run0 :=
  box12268_2_gram19_run0_eq

def box12268_2_gram19 : Tree 12 := .close 30 0x97212130321032a82197928682b5b28591a482a3a1322130321021977296928682b5b28591a4a9b697a6a98682b5b285a9b7a3b7a9b6a7b682b672b6
private theorem box12268_2_gram19_checked : box12268_2_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box12268_2_gram19_run (by decide +kernel)

def box12268_2_gram17 : Tree 12 := .split 5 0x82b5b296b386a3869286 6 11 (-86682027774671) box12268_2_gram18 box12268_2_gram19
private theorem box12268_2_gram17_checked : box12268_2_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box12268_2_gram17_run box12268_2_gram17_left_eq box12268_2_gram17_right_eq box12268_2_gram18_checked box12268_2_gram19_checked

private theorem box12268_2_gram20_run : box12268_2_gram16_right.bind (run row12268Orientation.signs 0 0x0) = box12268_2_gram16_right :=
  run_from_zero row12268Orientation.signs 0 box12268_2_gram16_right

private def box12268_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram16_right 0 0 6 11 (-86682027774671) false).map Grid.toRows)
private def box12268_2_gram20_left : Option (Grid 12) := box12268_2_gram20_leftRows.map Grid.ofRows
private theorem box12268_2_gram20_left_eq : splitChild? row12268Orientation.signs box12268_2_gram16_right 0 0 6 11 (-86682027774671) false = box12268_2_gram20_left := by decide +kernel

private def box12268_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram16_right 0 0 6 11 (-86682027774671) true).map Grid.toRows)
private def box12268_2_gram20_right : Option (Grid 12) := box12268_2_gram20_rightRows.map Grid.ofRows
private theorem box12268_2_gram20_right_eq : splitChild? row12268Orientation.signs box12268_2_gram16_right 0 0 6 11 (-86682027774671) true = box12268_2_gram20_right := by decide +kernel

private def box12268_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram20_left.bind (run row12268Orientation.signs 11 0x328682b5b28582b5b2856173a9b763b7a7b682b6b386))).map Grid.toRows)
private def box12268_2_gram21_run0 : Option (Grid 12) := box12268_2_gram21_run0Rows.map Grid.ofRows
private theorem box12268_2_gram21_run0_eq : (box12268_2_gram20_left.bind (run row12268Orientation.signs 11 0x328682b5b28582b5b2856173a9b763b7a7b682b6b386)) = box12268_2_gram21_run0 := by decide +kernel

private theorem box12268_2_gram21_run : box12268_2_gram20_left.bind (run row12268Orientation.signs 11 0x328682b5b28582b5b2856173a9b763b7a7b682b6b386) = box12268_2_gram21_run0 :=
  box12268_2_gram21_run0_eq

private def box12268_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram21_run0 0 0 6 8 (-74860611466207) false).map Grid.toRows)
private def box12268_2_gram21_left : Option (Grid 12) := box12268_2_gram21_leftRows.map Grid.ofRows
private theorem box12268_2_gram21_left_eq : splitChild? row12268Orientation.signs box12268_2_gram21_run0 0 0 6 8 (-74860611466207) false = box12268_2_gram21_left := by decide +kernel

private def box12268_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram21_run0 0 0 6 8 (-74860611466207) true).map Grid.toRows)
private def box12268_2_gram21_right : Option (Grid 12) := box12268_2_gram21_rightRows.map Grid.ofRows
private theorem box12268_2_gram21_right_eq : splitChild? row12268Orientation.signs box12268_2_gram21_run0 0 0 6 8 (-74860611466207) true = box12268_2_gram21_right := by decide +kernel

private def box12268_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram21_left.bind (run row12268Orientation.signs 20 0xa17661a4a194617391b2b1a2a1322130321064b964a9a3b763b7b296b986a986b386928632862130))).map Grid.toRows)
private def box12268_2_gram22_run0 : Option (Grid 12) := box12268_2_gram22_run0Rows.map Grid.ofRows
private theorem box12268_2_gram22_run0_eq : (box12268_2_gram21_left.bind (run row12268Orientation.signs 20 0xa17661a4a194617391b2b1a2a1322130321064b964a9a3b763b7b296b986a986b386928632862130)) = box12268_2_gram22_run0 := by decide +kernel

private theorem box12268_2_gram22_run : box12268_2_gram21_left.bind (run row12268Orientation.signs 20 0xa17661a4a194617391b2b1a2a1322130321064b964a9a3b763b7b296b986a986b386928632862130) = box12268_2_gram22_run0 :=
  box12268_2_gram22_run0_eq

def box12268_2_gram22 : Tree 12 := .close 20 0xa17661a4a194617391b2b1a2a1322130321064b964a9a3b763b7b296b986a986b386928632862130
private theorem box12268_2_gram22_checked : box12268_2_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram22_run (by decide +kernel)

private def box12268_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram21_right.bind (run row12268Orientation.signs 18 0xa17661a4a19491b2b1a2a1322130321064b964a9a3b7b986a986b386a386928632862130))).map Grid.toRows)
private def box12268_2_gram23_run0 : Option (Grid 12) := box12268_2_gram23_run0Rows.map Grid.ofRows
private theorem box12268_2_gram23_run0_eq : (box12268_2_gram21_right.bind (run row12268Orientation.signs 18 0xa17661a4a19491b2b1a2a1322130321064b964a9a3b7b986a986b386a386928632862130)) = box12268_2_gram23_run0 := by decide +kernel

private theorem box12268_2_gram23_run : box12268_2_gram21_right.bind (run row12268Orientation.signs 18 0xa17661a4a19491b2b1a2a1322130321064b964a9a3b7b986a986b386a386928632862130) = box12268_2_gram23_run0 :=
  box12268_2_gram23_run0_eq

def box12268_2_gram23 : Tree 12 := .close 18 0xa17661a4a19491b2b1a2a1322130321064b964a9a3b7b986a986b386a386928632862130
private theorem box12268_2_gram23_checked : box12268_2_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box12268_2_gram23_run (by decide +kernel)

def box12268_2_gram21 : Tree 12 := .split 11 0x328682b5b28582b5b2856173a9b763b7a7b682b6b386 6 8 (-74860611466207) box12268_2_gram22 box12268_2_gram23
private theorem box12268_2_gram21_checked : box12268_2_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box12268_2_gram21_run box12268_2_gram21_left_eq box12268_2_gram21_right_eq box12268_2_gram22_checked box12268_2_gram23_checked

private def box12268_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram20_right.bind (run row12268Orientation.signs 3 0xa9b7a3b7a7b6))).map Grid.toRows)
private def box12268_2_gram24_run0 : Option (Grid 12) := box12268_2_gram24_run0Rows.map Grid.ofRows
private theorem box12268_2_gram24_run0_eq : (box12268_2_gram20_right.bind (run row12268Orientation.signs 3 0xa9b7a3b7a7b6)) = box12268_2_gram24_run0 := by decide +kernel

private theorem box12268_2_gram24_run : box12268_2_gram20_right.bind (run row12268Orientation.signs 3 0xa9b7a3b7a7b6) = box12268_2_gram24_run0 :=
  box12268_2_gram24_run0_eq

private def box12268_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram24_run0 0 0 6 8 (-74860611466207) false).map Grid.toRows)
private def box12268_2_gram24_left : Option (Grid 12) := box12268_2_gram24_leftRows.map Grid.ofRows
private theorem box12268_2_gram24_left_eq : splitChild? row12268Orientation.signs box12268_2_gram24_run0 0 0 6 8 (-74860611466207) false = box12268_2_gram24_left := by decide +kernel

private def box12268_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram24_run0 0 0 6 8 (-74860611466207) true).map Grid.toRows)
private def box12268_2_gram24_right : Option (Grid 12) := box12268_2_gram24_rightRows.map Grid.ofRows
private theorem box12268_2_gram24_right_eq : splitChild? row12268Orientation.signs box12268_2_gram24_run0 0 0 6 8 (-74860611466207) true = box12268_2_gram24_right := by decide +kernel

private def box12268_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram24_left.bind (run row12268Orientation.signs 12 0x312032a8219772969286826591a465b8a3b7a8b6a986b386))).map Grid.toRows)
private def box12268_2_gram25_run0 : Option (Grid 12) := box12268_2_gram25_run0Rows.map Grid.ofRows
private theorem box12268_2_gram25_run0_eq : (box12268_2_gram24_left.bind (run row12268Orientation.signs 12 0x312032a8219772969286826591a465b8a3b7a8b6a986b386)) = box12268_2_gram25_run0 := by decide +kernel

private theorem box12268_2_gram25_run : box12268_2_gram24_left.bind (run row12268Orientation.signs 12 0x312032a8219772969286826591a465b8a3b7a8b6a986b386) = box12268_2_gram25_run0 :=
  box12268_2_gram25_run0_eq

def box12268_2_gram25 : Tree 12 := .close 12 0x312032a8219772969286826591a465b8a3b7a8b6a986b386
private theorem box12268_2_gram25_checked : box12268_2_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram25_run (by decide +kernel)

private def box12268_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram24_right.bind (run row12268Orientation.signs 10 0x312032a8219772969286826591a465b8a8b6a986))).map Grid.toRows)
private def box12268_2_gram26_run0 : Option (Grid 12) := box12268_2_gram26_run0Rows.map Grid.ofRows
private theorem box12268_2_gram26_run0_eq : (box12268_2_gram24_right.bind (run row12268Orientation.signs 10 0x312032a8219772969286826591a465b8a8b6a986)) = box12268_2_gram26_run0 := by decide +kernel

private theorem box12268_2_gram26_run : box12268_2_gram24_right.bind (run row12268Orientation.signs 10 0x312032a8219772969286826591a465b8a8b6a986) = box12268_2_gram26_run0 :=
  box12268_2_gram26_run0_eq

def box12268_2_gram26 : Tree 12 := .close 10 0x312032a8219772969286826591a465b8a8b6a986
private theorem box12268_2_gram26_checked : box12268_2_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_2_gram26_run (by decide +kernel)

def box12268_2_gram24 : Tree 12 := .split 3 0xa9b7a3b7a7b6 6 8 (-74860611466207) box12268_2_gram25 box12268_2_gram26
private theorem box12268_2_gram24_checked : box12268_2_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram24_run box12268_2_gram24_left_eq box12268_2_gram24_right_eq box12268_2_gram25_checked box12268_2_gram26_checked

def box12268_2_gram20 : Tree 12 := .split 0 0x0 6 11 (-86682027774671) box12268_2_gram21 box12268_2_gram24
private theorem box12268_2_gram20_checked : box12268_2_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram20_run box12268_2_gram20_left_eq box12268_2_gram20_right_eq box12268_2_gram21_checked box12268_2_gram24_checked

def box12268_2_gram16 : Tree 12 := .split 1 0xb386 6 8 (-86682027774671) box12268_2_gram17 box12268_2_gram20
private theorem box12268_2_gram16_checked : box12268_2_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box12268_2_gram16_run box12268_2_gram16_left_eq box12268_2_gram16_right_eq box12268_2_gram17_checked box12268_2_gram20_checked

private def box12268_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram15_right.bind (run row12268Orientation.signs 16 0xa9b6a5b697a665b8b6a7a9b6a7b6b6a7a7b6b6a7a7b6b6a7a7b6a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_2_gram27_run0 : Option (Grid 12) := box12268_2_gram27_run0Rows.map Grid.ofRows
private theorem box12268_2_gram27_run0_eq : (box12268_2_gram15_right.bind (run row12268Orientation.signs 16 0xa9b6a5b697a665b8b6a7a9b6a7b6b6a7a7b6b6a7a7b6b6a7a7b6a9b7b6a7a7b6)) = box12268_2_gram27_run0 := by decide +kernel

private theorem box12268_2_gram27_run : box12268_2_gram15_right.bind (run row12268Orientation.signs 16 0xa9b6a5b697a665b8b6a7a9b6a7b6b6a7a7b6b6a7a7b6b6a7a7b6a9b7b6a7a7b6) = box12268_2_gram27_run0 :=
  box12268_2_gram27_run0_eq

private def box12268_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram27_run0 0 0 6 8 (-86682027774671) false).map Grid.toRows)
private def box12268_2_gram27_left : Option (Grid 12) := box12268_2_gram27_leftRows.map Grid.ofRows
private theorem box12268_2_gram27_left_eq : splitChild? row12268Orientation.signs box12268_2_gram27_run0 0 0 6 8 (-86682027774671) false = box12268_2_gram27_left := by decide +kernel

private def box12268_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram27_run0 0 0 6 8 (-86682027774671) true).map Grid.toRows)
private def box12268_2_gram27_right : Option (Grid 12) := box12268_2_gram27_rightRows.map Grid.ofRows
private theorem box12268_2_gram27_right_eq : splitChild? row12268Orientation.signs box12268_2_gram27_run0 0 0 6 8 (-86682027774671) true = box12268_2_gram27_right := by decide +kernel

private def box12268_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram27_left.bind (run row12268Orientation.signs 11 0x312032a8a3b72197a8b672b6b386928682b5b2a591a4))).map Grid.toRows)
private def box12268_2_gram28_run0 : Option (Grid 12) := box12268_2_gram28_run0Rows.map Grid.ofRows
private theorem box12268_2_gram28_run0_eq : (box12268_2_gram27_left.bind (run row12268Orientation.signs 11 0x312032a8a3b72197a8b672b6b386928682b5b2a591a4)) = box12268_2_gram28_run0 := by decide +kernel

private theorem box12268_2_gram28_run : box12268_2_gram27_left.bind (run row12268Orientation.signs 11 0x312032a8a3b72197a8b672b6b386928682b5b2a591a4) = box12268_2_gram28_run0 :=
  box12268_2_gram28_run0_eq

def box12268_2_gram28 : Tree 12 := .close 11 0x312032a8a3b72197a8b672b6b386928682b5b2a591a4
private theorem box12268_2_gram28_checked : box12268_2_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram28_run (by decide +kernel)

private def box12268_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram27_right.bind (run row12268Orientation.signs 21 0xa19491a29172a1322130321032a8a3b72197b387a9b6a8b687b672b67296b986928682b5b2a591a4a194))).map Grid.toRows)
private def box12268_2_gram29_run0 : Option (Grid 12) := box12268_2_gram29_run0Rows.map Grid.ofRows
private theorem box12268_2_gram29_run0_eq : (box12268_2_gram27_right.bind (run row12268Orientation.signs 21 0xa19491a29172a1322130321032a8a3b72197b387a9b6a8b687b672b67296b986928682b5b2a591a4a194)) = box12268_2_gram29_run0 := by decide +kernel

private theorem box12268_2_gram29_run : box12268_2_gram27_right.bind (run row12268Orientation.signs 21 0xa19491a29172a1322130321032a8a3b72197b387a9b6a8b687b672b67296b986928682b5b2a591a4a194) = box12268_2_gram29_run0 :=
  box12268_2_gram29_run0_eq

def box12268_2_gram29 : Tree 12 := .close 21 0xa19491a29172a1322130321032a8a3b72197b387a9b6a8b687b672b67296b986928682b5b2a591a4a194
private theorem box12268_2_gram29_checked : box12268_2_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box12268_2_gram29_run (by decide +kernel)

def box12268_2_gram27 : Tree 12 := .split 16 0xa9b6a5b697a665b8b6a7a9b6a7b6b6a7a7b6b6a7a7b6b6a7a7b6a9b7b6a7a7b6 6 8 (-86682027774671) box12268_2_gram28 box12268_2_gram29
private theorem box12268_2_gram27_checked : box12268_2_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram27_run box12268_2_gram27_left_eq box12268_2_gram27_right_eq box12268_2_gram28_checked box12268_2_gram29_checked

def box12268_2_gram15 : Tree 12 := .split 0 0x0 6 11 (-63039195157743) box12268_2_gram16 box12268_2_gram27
private theorem box12268_2_gram15_checked : box12268_2_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box12268_2_gram15_run box12268_2_gram15_left_eq box12268_2_gram15_right_eq box12268_2_gram16_checked box12268_2_gram27_checked

private theorem box12268_2_gram30_run : box12268_2_gram14_right.bind (run row12268Orientation.signs 0 0x0) = box12268_2_gram14_right :=
  run_from_zero row12268Orientation.signs 0 box12268_2_gram14_right

private def box12268_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram14_right 0 0 6 11 (-63039195157743) false).map Grid.toRows)
private def box12268_2_gram30_left : Option (Grid 12) := box12268_2_gram30_leftRows.map Grid.ofRows
private theorem box12268_2_gram30_left_eq : splitChild? row12268Orientation.signs box12268_2_gram14_right 0 0 6 11 (-63039195157743) false = box12268_2_gram30_left := by decide +kernel

private def box12268_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram14_right 0 0 6 11 (-63039195157743) true).map Grid.toRows)
private def box12268_2_gram30_right : Option (Grid 12) := box12268_2_gram30_rightRows.map Grid.ofRows
private theorem box12268_2_gram30_right_eq : splitChild? row12268Orientation.signs box12268_2_gram14_right 0 0 6 11 (-63039195157743) true = box12268_2_gram30_right := by decide +kernel

private theorem box12268_2_gram31_run : box12268_2_gram30_left.bind (run row12268Orientation.signs 0 0x0) = box12268_2_gram30_left :=
  run_from_zero row12268Orientation.signs 0 box12268_2_gram30_left

private def box12268_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram30_left 0 0 6 8 (-39396362540815) false).map Grid.toRows)
private def box12268_2_gram31_left : Option (Grid 12) := box12268_2_gram31_leftRows.map Grid.ofRows
private theorem box12268_2_gram31_left_eq : splitChild? row12268Orientation.signs box12268_2_gram30_left 0 0 6 8 (-39396362540815) false = box12268_2_gram31_left := by decide +kernel

private def box12268_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram30_left 0 0 6 8 (-39396362540815) true).map Grid.toRows)
private def box12268_2_gram31_right : Option (Grid 12) := box12268_2_gram31_rightRows.map Grid.ofRows
private theorem box12268_2_gram31_right_eq : splitChild? row12268Orientation.signs box12268_2_gram30_left 0 0 6 8 (-39396362540815) true = box12268_2_gram31_right := by decide +kernel

private theorem box12268_2_gram32_run : box12268_2_gram31_left.bind (run row12268Orientation.signs 0 0x0) = box12268_2_gram31_left :=
  run_from_zero row12268Orientation.signs 0 box12268_2_gram31_left

private def box12268_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram31_left 0 0 6 11 (-86682027774671) false).map Grid.toRows)
private def box12268_2_gram32_left : Option (Grid 12) := box12268_2_gram32_leftRows.map Grid.ofRows
private theorem box12268_2_gram32_left_eq : splitChild? row12268Orientation.signs box12268_2_gram31_left 0 0 6 11 (-86682027774671) false = box12268_2_gram32_left := by decide +kernel

private def box12268_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram31_left 0 0 6 11 (-86682027774671) true).map Grid.toRows)
private def box12268_2_gram32_right : Option (Grid 12) := box12268_2_gram32_rightRows.map Grid.ofRows
private theorem box12268_2_gram32_right_eq : splitChild? row12268Orientation.signs box12268_2_gram31_left 0 0 6 11 (-86682027774671) true = box12268_2_gram32_right := by decide +kernel

private def box12268_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram32_left.bind (run row12268Orientation.signs 7 0xa9b6a9b763b7a8b6a7b6b986b386))).map Grid.toRows)
private def box12268_2_gram33_run0 : Option (Grid 12) := box12268_2_gram33_run0Rows.map Grid.ofRows
private theorem box12268_2_gram33_run0_eq : (box12268_2_gram32_left.bind (run row12268Orientation.signs 7 0xa9b6a9b763b7a8b6a7b6b986b386)) = box12268_2_gram33_run0 := by decide +kernel

private theorem box12268_2_gram33_run : box12268_2_gram32_left.bind (run row12268Orientation.signs 7 0xa9b6a9b763b7a8b6a7b6b986b386) = box12268_2_gram33_run0 :=
  box12268_2_gram33_run0_eq

private def box12268_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram33_run0 0 0 6 8 (-51217778849279) false).map Grid.toRows)
private def box12268_2_gram33_left : Option (Grid 12) := box12268_2_gram33_leftRows.map Grid.ofRows
private theorem box12268_2_gram33_left_eq : splitChild? row12268Orientation.signs box12268_2_gram33_run0 0 0 6 8 (-51217778849279) false = box12268_2_gram33_left := by decide +kernel

private def box12268_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram33_run0 0 0 6 8 (-51217778849279) true).map Grid.toRows)
private def box12268_2_gram33_right : Option (Grid 12) := box12268_2_gram33_rightRows.map Grid.ofRows
private theorem box12268_2_gram33_right_eq : splitChild? row12268Orientation.signs box12268_2_gram33_run0 0 0 6 8 (-51217778849279) true = box12268_2_gram33_right := by decide +kernel

private def box12268_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram33_left.bind (run row12268Orientation.signs 26 0x217661a4a19491a29172a132213064a9a3b77296a986b386a286928632868265a194617364b965b863b7a8b697a6a986b386a386))).map Grid.toRows)
private def box12268_2_gram34_run0 : Option (Grid 12) := box12268_2_gram34_run0Rows.map Grid.ofRows
private theorem box12268_2_gram34_run0_eq : (box12268_2_gram33_left.bind (run row12268Orientation.signs 26 0x217661a4a19491a29172a132213064a9a3b77296a986b386a286928632868265a194617364b965b863b7a8b697a6a986b386a386)) = box12268_2_gram34_run0 := by decide +kernel

private theorem box12268_2_gram34_run : box12268_2_gram33_left.bind (run row12268Orientation.signs 26 0x217661a4a19491a29172a132213064a9a3b77296a986b386a286928632868265a194617364b965b863b7a8b697a6a986b386a386) = box12268_2_gram34_run0 :=
  box12268_2_gram34_run0_eq

def box12268_2_gram34 : Tree 12 := .close 26 0x217661a4a19491a29172a132213064a9a3b77296a986b386a286928632868265a194617364b965b863b7a8b697a6a986b386a386
private theorem box12268_2_gram34_checked : box12268_2_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram34_run (by decide +kernel)

private def box12268_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram33_right.bind (run row12268Orientation.signs 16 0x91a491a2a1322130a986a286928632868265a19465b8a3b7a8b6a986b386a386))).map Grid.toRows)
private def box12268_2_gram35_run0 : Option (Grid 12) := box12268_2_gram35_run0Rows.map Grid.ofRows
private theorem box12268_2_gram35_run0_eq : (box12268_2_gram33_right.bind (run row12268Orientation.signs 16 0x91a491a2a1322130a986a286928632868265a19465b8a3b7a8b6a986b386a386)) = box12268_2_gram35_run0 := by decide +kernel

private theorem box12268_2_gram35_run : box12268_2_gram33_right.bind (run row12268Orientation.signs 16 0x91a491a2a1322130a986a286928632868265a19465b8a3b7a8b6a986b386a386) = box12268_2_gram35_run0 :=
  box12268_2_gram35_run0_eq

def box12268_2_gram35 : Tree 12 := .close 16 0x91a491a2a1322130a986a286928632868265a19465b8a3b7a8b6a986b386a386
private theorem box12268_2_gram35_checked : box12268_2_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box12268_2_gram35_run (by decide +kernel)

def box12268_2_gram33 : Tree 12 := .split 7 0xa9b6a9b763b7a8b6a7b6b986b386 6 8 (-51217778849279) box12268_2_gram34 box12268_2_gram35
private theorem box12268_2_gram33_checked : box12268_2_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box12268_2_gram33_run box12268_2_gram33_left_eq box12268_2_gram33_right_eq box12268_2_gram34_checked box12268_2_gram35_checked

private def box12268_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram32_right.bind (run row12268Orientation.signs 7 0xa375a9b6a58665b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_2_gram36_run0 : Option (Grid 12) := box12268_2_gram36_run0Rows.map Grid.ofRows
private theorem box12268_2_gram36_run0_eq : (box12268_2_gram32_right.bind (run row12268Orientation.signs 7 0xa375a9b6a58665b8a9b7a3b7a7b6)) = box12268_2_gram36_run0 := by decide +kernel

private theorem box12268_2_gram36_run : box12268_2_gram32_right.bind (run row12268Orientation.signs 7 0xa375a9b6a58665b8a9b7a3b7a7b6) = box12268_2_gram36_run0 :=
  box12268_2_gram36_run0_eq

private def box12268_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram36_run0 0 0 6 8 (-51217778849279) false).map Grid.toRows)
private def box12268_2_gram36_left : Option (Grid 12) := box12268_2_gram36_leftRows.map Grid.ofRows
private theorem box12268_2_gram36_left_eq : splitChild? row12268Orientation.signs box12268_2_gram36_run0 0 0 6 8 (-51217778849279) false = box12268_2_gram36_left := by decide +kernel

private def box12268_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram36_run0 0 0 6 8 (-51217778849279) true).map Grid.toRows)
private def box12268_2_gram36_right : Option (Grid 12) := box12268_2_gram36_rightRows.map Grid.ofRows
private theorem box12268_2_gram36_right_eq : splitChild? row12268Orientation.signs box12268_2_gram36_run0 0 0 6 8 (-51217778849279) true = box12268_2_gram36_right := by decide +kernel

private def box12268_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram36_left.bind (run row12268Orientation.signs 11 0x312032a8219772969286826591a465b8a8b697a6a986))).map Grid.toRows)
private def box12268_2_gram37_run0 : Option (Grid 12) := box12268_2_gram37_run0Rows.map Grid.ofRows
private theorem box12268_2_gram37_run0_eq : (box12268_2_gram36_left.bind (run row12268Orientation.signs 11 0x312032a8219772969286826591a465b8a8b697a6a986)) = box12268_2_gram37_run0 := by decide +kernel

private theorem box12268_2_gram37_run : box12268_2_gram36_left.bind (run row12268Orientation.signs 11 0x312032a8219772969286826591a465b8a8b697a6a986) = box12268_2_gram37_run0 :=
  box12268_2_gram37_run0_eq

def box12268_2_gram37 : Tree 12 := .close 11 0x312032a8219772969286826591a465b8a8b697a6a986
private theorem box12268_2_gram37_checked : box12268_2_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram37_run (by decide +kernel)

private def box12268_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram36_right.bind (run row12268Orientation.signs 24 0xa24142a02130a120321042a932a84296a2869286a086a076826560826052213064b964a965b832a8b986a986a2868265))).map Grid.toRows)
private def box12268_2_gram38_run0 : Option (Grid 12) := box12268_2_gram38_run0Rows.map Grid.ofRows
private theorem box12268_2_gram38_run0_eq : (box12268_2_gram36_right.bind (run row12268Orientation.signs 24 0xa24142a02130a120321042a932a84296a2869286a086a076826560826052213064b964a965b832a8b986a986a2868265)) = box12268_2_gram38_run0 := by decide +kernel

private theorem box12268_2_gram38_run : box12268_2_gram36_right.bind (run row12268Orientation.signs 24 0xa24142a02130a120321042a932a84296a2869286a086a076826560826052213064b964a965b832a8b986a986a2868265) = box12268_2_gram38_run0 :=
  box12268_2_gram38_run0_eq

def box12268_2_gram38 : Tree 12 := .close 24 0xa24142a02130a120321042a932a84296a2869286a086a076826560826052213064b964a965b832a8b986a986a2868265
private theorem box12268_2_gram38_checked : box12268_2_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box12268_2_gram38_run (by decide +kernel)

def box12268_2_gram36 : Tree 12 := .split 7 0xa375a9b6a58665b8a9b7a3b7a7b6 6 8 (-51217778849279) box12268_2_gram37 box12268_2_gram38
private theorem box12268_2_gram36_checked : box12268_2_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram36_run box12268_2_gram36_left_eq box12268_2_gram36_right_eq box12268_2_gram37_checked box12268_2_gram38_checked

def box12268_2_gram32 : Tree 12 := .split 0 0x0 6 11 (-86682027774671) box12268_2_gram33 box12268_2_gram36
private theorem box12268_2_gram32_checked : box12268_2_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box12268_2_gram32_run box12268_2_gram32_left_eq box12268_2_gram32_right_eq box12268_2_gram33_checked box12268_2_gram36_checked

private def box12268_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram31_right.bind (run row12268Orientation.signs 3 0xa58665b8a986))).map Grid.toRows)
private def box12268_2_gram39_run0 : Option (Grid 12) := box12268_2_gram39_run0Rows.map Grid.ofRows
private theorem box12268_2_gram39_run0_eq : (box12268_2_gram31_right.bind (run row12268Orientation.signs 3 0xa58665b8a986)) = box12268_2_gram39_run0 := by decide +kernel

private theorem box12268_2_gram39_run : box12268_2_gram31_right.bind (run row12268Orientation.signs 3 0xa58665b8a986) = box12268_2_gram39_run0 :=
  box12268_2_gram39_run0_eq

private def box12268_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram39_run0 0 0 6 11 (-86682027774671) false).map Grid.toRows)
private def box12268_2_gram39_left : Option (Grid 12) := box12268_2_gram39_leftRows.map Grid.ofRows
private theorem box12268_2_gram39_left_eq : splitChild? row12268Orientation.signs box12268_2_gram39_run0 0 0 6 11 (-86682027774671) false = box12268_2_gram39_left := by decide +kernel

private def box12268_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_2_gram39_run0 0 0 6 11 (-86682027774671) true).map Grid.toRows)
private def box12268_2_gram39_right : Option (Grid 12) := box12268_2_gram39_rightRows.map Grid.ofRows
private theorem box12268_2_gram39_right_eq : splitChild? row12268Orientation.signs box12268_2_gram39_run0 0 0 6 11 (-86682027774671) true = box12268_2_gram39_right := by decide +kernel

private def box12268_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram39_left.bind (run row12268Orientation.signs 32 0x91b6b1a691a6a19691a4618061ba81b9b197a19691a4619460526130a19797a6508691a4a194b120a120a9b6b086a086b0526052a9b797a65086a07660826052a9b797a65086826565b8a9b763b7a8b6a7b6b386))).map Grid.toRows)
private def box12268_2_gram40_run0 : Option (Grid 12) := box12268_2_gram40_run0Rows.map Grid.ofRows
private theorem box12268_2_gram40_run0_eq : (box12268_2_gram39_left.bind (run row12268Orientation.signs 32 0x91b6b1a691a6a19691a4618061ba81b9b197a19691a4619460526130a19797a6508691a4a194b120a120a9b6b086a086b0526052a9b797a65086a07660826052a9b797a65086826565b8a9b763b7a8b6a7b6b386)) = box12268_2_gram40_run0 := by decide +kernel

private def box12268_2_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram40_run0.bind (run row12268Orientation.signs 10 0x91b6b1a691a6a19691a4618061ba81b9b197a196))).map Grid.toRows)
private def box12268_2_gram40_run32 : Option (Grid 12) := box12268_2_gram40_run32Rows.map Grid.ofRows
private theorem box12268_2_gram40_run32_eq : (box12268_2_gram40_run0.bind (run row12268Orientation.signs 10 0x91b6b1a691a6a19691a4618061ba81b9b197a196)) = box12268_2_gram40_run32 := by decide +kernel

private theorem box12268_2_gram40_run : box12268_2_gram39_left.bind (run row12268Orientation.signs 42 0x91b6b1a691a6a19691a4618061ba81b9b197a19691a4619460526130a19797a6508691a4a194b120a120a9b6b086a086b0526052a9b797a65086a07660826052a9b797a65086826565b8a9b763b7a8b6a7b6b386) = box12268_2_gram40_run32 :=
  run_from_eq row12268Orientation.signs 32 10 0x91b6b1a691a6a19691a4618061ba81b9b197a19691a4619460526130a19797a6508691a4a194b120a120a9b6b086a086b0526052a9b797a65086a07660826052a9b797a65086826565b8a9b763b7a8b6a7b6b386 box12268_2_gram40_run0_eq (box12268_2_gram40_run32_eq)

def box12268_2_gram40 : Tree 12 := .close 42 0x91b6b1a691a6a19691a4618061ba81b9b197a19691a4619460526130a19797a6508691a4a194b120a120a9b6b086a086b0526052a9b797a65086a07660826052a9b797a65086826565b8a9b763b7a8b6a7b6b386
private theorem box12268_2_gram40_checked : box12268_2_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box12268_2_gram40_run (by decide +kernel)

private def box12268_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram39_right.bind (run row12268Orientation.signs 29 0x321021b932a8b198b19791a4b1a281a2a3212130a120321032a8a086a076a375a1946082213032a8a9b6a586a286a375826565b8a9b7a3b7a7b6))).map Grid.toRows)
private def box12268_2_gram41_run0 : Option (Grid 12) := box12268_2_gram41_run0Rows.map Grid.ofRows
private theorem box12268_2_gram41_run0_eq : (box12268_2_gram39_right.bind (run row12268Orientation.signs 29 0x321021b932a8b198b19791a4b1a281a2a3212130a120321032a8a086a076a375a1946082213032a8a9b6a586a286a375826565b8a9b7a3b7a7b6)) = box12268_2_gram41_run0 := by decide +kernel

private theorem box12268_2_gram41_run : box12268_2_gram39_right.bind (run row12268Orientation.signs 29 0x321021b932a8b198b19791a4b1a281a2a3212130a120321032a8a086a076a375a1946082213032a8a9b6a586a286a375826565b8a9b7a3b7a7b6) = box12268_2_gram41_run0 :=
  box12268_2_gram41_run0_eq

def box12268_2_gram41 : Tree 12 := .close 29 0x321021b932a8b198b19791a4b1a281a2a3212130a120321032a8a086a076a375a1946082213032a8a9b6a586a286a375826565b8a9b7a3b7a7b6
private theorem box12268_2_gram41_checked : box12268_2_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box12268_2_gram41_run (by decide +kernel)

def box12268_2_gram39 : Tree 12 := .split 3 0xa58665b8a986 6 11 (-86682027774671) box12268_2_gram40 box12268_2_gram41
private theorem box12268_2_gram39_checked : box12268_2_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram39_run box12268_2_gram39_left_eq box12268_2_gram39_right_eq box12268_2_gram40_checked box12268_2_gram41_checked

def box12268_2_gram31 : Tree 12 := .split 0 0x0 6 8 (-39396362540815) box12268_2_gram32 box12268_2_gram39
private theorem box12268_2_gram31_checked : box12268_2_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box12268_2_gram31_run box12268_2_gram31_left_eq box12268_2_gram31_right_eq box12268_2_gram32_checked box12268_2_gram39_checked

private def box12268_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram30_right.bind (run row12268Orientation.signs 32 0x219792b672b697a6b296b285826591a4a19482a3a13292712130321032a865a7a9b6a7b672b697a6826591a4213065b832a8b6a7a9b6a7b6a375826565b8b6a7a7b6a5b665b8a9b7b6a7a7b6))).map Grid.toRows)
private def box12268_2_gram42_run0 : Option (Grid 12) := box12268_2_gram42_run0Rows.map Grid.ofRows
private theorem box12268_2_gram42_run0_eq : (box12268_2_gram30_right.bind (run row12268Orientation.signs 32 0x219792b672b697a6b296b285826591a4a19482a3a13292712130321032a865a7a9b6a7b672b697a6826591a4213065b832a8b6a7a9b6a7b6a375826565b8b6a7a7b6a5b665b8a9b7b6a7a7b6)) = box12268_2_gram42_run0 := by decide +kernel

private def box12268_2_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_2_gram42_run0.bind (run row12268Orientation.signs 6 0x219792b672b697a6b296b285))).map Grid.toRows)
private def box12268_2_gram42_run32 : Option (Grid 12) := box12268_2_gram42_run32Rows.map Grid.ofRows
private theorem box12268_2_gram42_run32_eq : (box12268_2_gram42_run0.bind (run row12268Orientation.signs 6 0x219792b672b697a6b296b285)) = box12268_2_gram42_run32 := by decide +kernel

private theorem box12268_2_gram42_run : box12268_2_gram30_right.bind (run row12268Orientation.signs 38 0x219792b672b697a6b296b285826591a4a19482a3a13292712130321032a865a7a9b6a7b672b697a6826591a4213065b832a8b6a7a9b6a7b6a375826565b8b6a7a7b6a5b665b8a9b7b6a7a7b6) = box12268_2_gram42_run32 :=
  run_from_eq row12268Orientation.signs 32 6 0x219792b672b697a6b296b285826591a4a19482a3a13292712130321032a865a7a9b6a7b672b697a6826591a4213065b832a8b6a7a9b6a7b6a375826565b8b6a7a7b6a5b665b8a9b7b6a7a7b6 box12268_2_gram42_run0_eq (box12268_2_gram42_run32_eq)

def box12268_2_gram42 : Tree 12 := .close 38 0x219792b672b697a6b296b285826591a4a19482a3a13292712130321032a865a7a9b6a7b672b697a6826591a4213065b832a8b6a7a9b6a7b6a375826565b8b6a7a7b6a5b665b8a9b7b6a7a7b6
private theorem box12268_2_gram42_checked : box12268_2_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box12268_2_gram42_run (by decide +kernel)

def box12268_2_gram30 : Tree 12 := .split 0 0x0 6 11 (-63039195157743) box12268_2_gram31 box12268_2_gram42
private theorem box12268_2_gram30_checked : box12268_2_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram30_run box12268_2_gram30_left_eq box12268_2_gram30_right_eq box12268_2_gram31_checked box12268_2_gram42_checked

def box12268_2_gram14 : Tree 12 := .split 0 0x0 6 8 (-63039195157743) box12268_2_gram15 box12268_2_gram30
private theorem box12268_2_gram14_checked : box12268_2_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram14_run box12268_2_gram14_left_eq box12268_2_gram14_right_eq box12268_2_gram15_checked box12268_2_gram30_checked

def box12268_2_gram2 : Tree 12 := .split 0 0x0 6 11 (-110324860391599) box12268_2_gram3 box12268_2_gram14
private theorem box12268_2_gram2_checked : box12268_2_gram2.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12268_2_gram2_run box12268_2_gram2_left_eq box12268_2_gram2_right_eq box12268_2_gram3_checked box12268_2_gram14_checked

def box12268_2_gram0 : Tree 12 := .split 11 0x32102130321021303210213074b9b19782b5b2a58753 6 8 (-110324860391599) box12268_2_gram1 box12268_2_gram2
private theorem box12268_2_gram0_checked : box12268_2_gram0.checkToFrom row12268Orientation.signs (fun _ => false) box12268_2_start = true :=
  Tree.checkToFrom_split_eq box12268_2_gram0_run box12268_2_gram0_left_eq box12268_2_gram0_right_eq box12268_2_gram1_checked box12268_2_gram2_checked

def box12268_2 : CoherenceTree 12 := .box box12268_2_gram0

theorem box12268_2_checked : box12268_2.withAngles row12268Pattern row12268Orientation.signs row12268Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12268Pattern) (s := row12268Orientation.signs) (cuts := row12268Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12268_2_gram0)
    box12268_2_start_eq box12268_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
