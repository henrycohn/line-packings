module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12263_8_start : Option (Grid 12) := box12263_8_startRows.map Grid.ofRows
private theorem box12263_8_start_eq : (some (angleStart row12263Pattern row12263Cuts (206743370393976, 207112806300908))) = box12263_8_start := by decide +kernel

private def box12263_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_start.bind (run row12263Orientation.signs 18 0x213032109271213032102130321021303210439193712130321072b6b976a97491742130))).map Grid.toRows)
private def box12263_8_gram0_run0 : Option (Grid 12) := box12263_8_gram0_run0Rows.map Grid.ofRows
private theorem box12263_8_gram0_run0_eq : (box12263_8_start.bind (run row12263Orientation.signs 18 0x213032109271213032102130321021303210439193712130321072b6b976a97491742130)) = box12263_8_gram0_run0 := by decide +kernel

private theorem box12263_8_gram0_run : box12263_8_start.bind (run row12263Orientation.signs 18 0x213032109271213032102130321021303210439193712130321072b6b976a97491742130) = box12263_8_gram0_run0 :=
  box12263_8_gram0_run0_eq

private def box12263_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram0_run0 0 0 6 8 (-114671920349500) false).map Grid.toRows)
private def box12263_8_gram0_left : Option (Grid 12) := box12263_8_gram0_leftRows.map Grid.ofRows
private theorem box12263_8_gram0_left_eq : splitChild? row12263Orientation.signs box12263_8_gram0_run0 0 0 6 8 (-114671920349500) false = box12263_8_gram0_left := by decide +kernel

private def box12263_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram0_run0 0 0 6 8 (-114671920349500) true).map Grid.toRows)
private def box12263_8_gram0_right : Option (Grid 12) := box12263_8_gram0_rightRows.map Grid.ofRows
private theorem box12263_8_gram0_right_eq : splitChild? row12263Orientation.signs box12263_8_gram0_run0 0 0 6 8 (-114671920349500) true = box12263_8_gram0_right := by decide +kernel

private def box12263_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram0_left.bind (run row12263Orientation.signs 29 0x32808296927121303280829692712130328082969271213032808296927195802130904140313280431082969271403121304310403132808296))).map Grid.toRows)
private def box12263_8_gram1_run0 : Option (Grid 12) := box12263_8_gram1_run0Rows.map Grid.ofRows
private theorem box12263_8_gram1_run0_eq : (box12263_8_gram0_left.bind (run row12263Orientation.signs 29 0x32808296927121303280829692712130328082969271213032808296927195802130904140313280431082969271403121304310403132808296)) = box12263_8_gram1_run0 := by decide +kernel

private theorem box12263_8_gram1_run : box12263_8_gram0_left.bind (run row12263Orientation.signs 29 0x32808296927121303280829692712130328082969271213032808296927195802130904140313280431082969271403121304310403132808296) = box12263_8_gram1_run0 :=
  box12263_8_gram1_run0_eq

private def box12263_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram1_run0 0 0 8 11 (-114671920349500) false).map Grid.toRows)
private def box12263_8_gram1_left : Option (Grid 12) := box12263_8_gram1_leftRows.map Grid.ofRows
private theorem box12263_8_gram1_left_eq : splitChild? row12263Orientation.signs box12263_8_gram1_run0 0 0 8 11 (-114671920349500) false = box12263_8_gram1_left := by decide +kernel

private def box12263_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram1_run0 0 0 8 11 (-114671920349500) true).map Grid.toRows)
private def box12263_8_gram1_right : Option (Grid 12) := box12263_8_gram1_rightRows.map Grid.ofRows
private theorem box12263_8_gram1_right_eq : splitChild? row12263Orientation.signs box12263_8_gram1_run0 0 0 8 11 (-114671920349500) true = box12263_8_gram1_right := by decide +kernel

private def box12263_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram1_left.bind (run row12263Orientation.signs 18 0x312032a7219792b672b6b985b2859582b962b852927172baa2b6829682b5b28592712130))).map Grid.toRows)
private def box12263_8_gram2_run0 : Option (Grid 12) := box12263_8_gram2_run0Rows.map Grid.ofRows
private theorem box12263_8_gram2_run0_eq : (box12263_8_gram1_left.bind (run row12263Orientation.signs 18 0x312032a7219792b672b6b985b2859582b962b852927172baa2b6829682b5b28592712130)) = box12263_8_gram2_run0 := by decide +kernel

private theorem box12263_8_gram2_run : box12263_8_gram1_left.bind (run row12263Orientation.signs 18 0x312032a7219792b672b6b985b2859582b962b852927172baa2b6829682b5b28592712130) = box12263_8_gram2_run0 :=
  box12263_8_gram2_run0_eq

def box12263_8_gram2 : Tree 12 := .close 18 0x312032a7219792b672b6b985b2859582b962b852927172baa2b6829682b5b28592712130
private theorem box12263_8_gram2_checked : box12263_8_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box12263_8_gram2_run (by decide +kernel)

private def box12263_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram1_right.bind (run row12263Orientation.signs 26 0x64a86498a8b786b7849787b6b896a896b876b9858794a98295828471a8b786b7a8968794a9828491a8b7819787b6a896829686b7))).map Grid.toRows)
private def box12263_8_gram3_run0 : Option (Grid 12) := box12263_8_gram3_run0Rows.map Grid.ofRows
private theorem box12263_8_gram3_run0_eq : (box12263_8_gram1_right.bind (run row12263Orientation.signs 26 0x64a86498a8b786b7849787b6b896a896b876b9858794a98295828471a8b786b7a8968794a9828491a8b7819787b6a896829686b7)) = box12263_8_gram3_run0 := by decide +kernel

private theorem box12263_8_gram3_run : box12263_8_gram1_right.bind (run row12263Orientation.signs 26 0x64a86498a8b786b7849787b6b896a896b876b9858794a98295828471a8b786b7a8968794a9828491a8b7819787b6a896829686b7) = box12263_8_gram3_run0 :=
  box12263_8_gram3_run0_eq

def box12263_8_gram3 : Tree 12 := .close 26 0x64a86498a8b786b7849787b6b896a896b876b9858794a98295828471a8b786b7a8968794a9828491a8b7819787b6a896829686b7
private theorem box12263_8_gram3_checked : box12263_8_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box12263_8_gram3_run (by decide +kernel)

def box12263_8_gram1 : Tree 12 := .split 29 0x32808296927121303280829692712130328082969271213032808296927195802130904140313280431082969271403121304310403132808296 8 11 (-114671920349500) box12263_8_gram2 box12263_8_gram3
private theorem box12263_8_gram1_checked : box12263_8_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_8_gram1_run box12263_8_gram1_left_eq box12263_8_gram1_right_eq box12263_8_gram2_checked box12263_8_gram3_checked

private def box12263_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram0_right.bind (run row12263Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box12263_8_gram4_run0 : Option (Grid 12) := box12263_8_gram4_run0Rows.map Grid.ofRows
private theorem box12263_8_gram4_run0_eq : (box12263_8_gram0_right.bind (run row12263Orientation.signs 2 0x43104031)) = box12263_8_gram4_run0 := by decide +kernel

private theorem box12263_8_gram4_run : box12263_8_gram0_right.bind (run row12263Orientation.signs 2 0x43104031) = box12263_8_gram4_run0 :=
  box12263_8_gram4_run0_eq

private def box12263_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram4_run0 0 0 8 11 (-114671920349500) false).map Grid.toRows)
private def box12263_8_gram4_left : Option (Grid 12) := box12263_8_gram4_leftRows.map Grid.ofRows
private theorem box12263_8_gram4_left_eq : splitChild? row12263Orientation.signs box12263_8_gram4_run0 0 0 8 11 (-114671920349500) false = box12263_8_gram4_left := by decide +kernel

private def box12263_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram4_run0 0 0 8 11 (-114671920349500) true).map Grid.toRows)
private def box12263_8_gram4_right : Option (Grid 12) := box12263_8_gram4_rightRows.map Grid.ofRows
private theorem box12263_8_gram4_right_eq : splitChild? row12263Orientation.signs box12263_8_gram4_run0 0 0 8 11 (-114671920349500) true = box12263_8_gram4_right := by decide +kernel

private def box12263_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram4_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_8_gram5_run0 : Option (Grid 12) := box12263_8_gram5_run0Rows.map Grid.ofRows
private theorem box12263_8_gram5_run0_eq : (box12263_8_gram4_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_8_gram5_run0 := by decide +kernel

private theorem box12263_8_gram5_run : box12263_8_gram4_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_8_gram5_run0 :=
  box12263_8_gram5_run0_eq

private def box12263_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram5_run0 0 0 6 8 (-68451477373796) false).map Grid.toRows)
private def box12263_8_gram5_left : Option (Grid 12) := box12263_8_gram5_leftRows.map Grid.ofRows
private theorem box12263_8_gram5_left_eq : splitChild? row12263Orientation.signs box12263_8_gram5_run0 0 0 6 8 (-68451477373796) false = box12263_8_gram5_left := by decide +kernel

private def box12263_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram5_run0 0 0 6 8 (-68451477373796) true).map Grid.toRows)
private def box12263_8_gram5_right : Option (Grid 12) := box12263_8_gram5_rightRows.map Grid.ofRows
private theorem box12263_8_gram5_right_eq : splitChild? row12263Orientation.signs box12263_8_gram5_run0 0 0 6 8 (-68451477373796) true = box12263_8_gram5_right := by decide +kernel

private def box12263_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram5_left.bind (run row12263Orientation.signs 23 0x8296927172b6b2858296927172b6b2858296927172b6b2858296927172b672baa2b6b2858296927172bab2858296))).map Grid.toRows)
private def box12263_8_gram6_run0 : Option (Grid 12) := box12263_8_gram6_run0Rows.map Grid.ofRows
private theorem box12263_8_gram6_run0_eq : (box12263_8_gram5_left.bind (run row12263Orientation.signs 23 0x8296927172b6b2858296927172b6b2858296927172b6b2858296927172b672baa2b6b2858296927172bab2858296)) = box12263_8_gram6_run0 := by decide +kernel

private theorem box12263_8_gram6_run : box12263_8_gram5_left.bind (run row12263Orientation.signs 23 0x8296927172b6b2858296927172b6b2858296927172b6b2858296927172b672baa2b6b2858296927172bab2858296) = box12263_8_gram6_run0 :=
  box12263_8_gram6_run0_eq

private def box12263_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram6_run0 0 0 8 11 (-160892363325204) false).map Grid.toRows)
private def box12263_8_gram6_left : Option (Grid 12) := box12263_8_gram6_leftRows.map Grid.ofRows
private theorem box12263_8_gram6_left_eq : splitChild? row12263Orientation.signs box12263_8_gram6_run0 0 0 8 11 (-160892363325204) false = box12263_8_gram6_left := by decide +kernel

private def box12263_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram6_run0 0 0 8 11 (-160892363325204) true).map Grid.toRows)
private def box12263_8_gram6_right : Option (Grid 12) := box12263_8_gram6_rightRows.map Grid.ofRows
private theorem box12263_8_gram6_right_eq : splitChild? row12263Orientation.signs box12263_8_gram6_run0 0 0 8 11 (-160892363325204) true = box12263_8_gram6_right := by decide +kernel

private def box12263_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram6_left.bind (run row12263Orientation.signs 6 0x9721213032102197928682b5))).map Grid.toRows)
private def box12263_8_gram7_run0 : Option (Grid 12) := box12263_8_gram7_run0Rows.map Grid.ofRows
private theorem box12263_8_gram7_run0_eq : (box12263_8_gram6_left.bind (run row12263Orientation.signs 6 0x9721213032102197928682b5)) = box12263_8_gram7_run0 := by decide +kernel

private theorem box12263_8_gram7_run : box12263_8_gram6_left.bind (run row12263Orientation.signs 6 0x9721213032102197928682b5) = box12263_8_gram7_run0 :=
  box12263_8_gram7_run0_eq

def box12263_8_gram7 : Tree 12 := .close 6 0x9721213032102197928682b5
private theorem box12263_8_gram7_checked : box12263_8_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box12263_8_gram7_run (by decide +kernel)

private def box12263_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram6_right.bind (run row12263Orientation.signs 16 0x7192713272919271972121303210219792b6b985b9629562927165b872b6b285))).map Grid.toRows)
private def box12263_8_gram8_run0 : Option (Grid 12) := box12263_8_gram8_run0Rows.map Grid.ofRows
private theorem box12263_8_gram8_run0_eq : (box12263_8_gram6_right.bind (run row12263Orientation.signs 16 0x7192713272919271972121303210219792b6b985b9629562927165b872b6b285)) = box12263_8_gram8_run0 := by decide +kernel

private theorem box12263_8_gram8_run : box12263_8_gram6_right.bind (run row12263Orientation.signs 16 0x7192713272919271972121303210219792b6b985b9629562927165b872b6b285) = box12263_8_gram8_run0 :=
  box12263_8_gram8_run0_eq

def box12263_8_gram8 : Tree 12 := .close 16 0x7192713272919271972121303210219792b6b985b9629562927165b872b6b285
private theorem box12263_8_gram8_checked : box12263_8_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box12263_8_gram8_run (by decide +kernel)

def box12263_8_gram6 : Tree 12 := .split 23 0x8296927172b6b2858296927172b6b2858296927172b6b2858296927172b672baa2b6b2858296927172bab2858296 8 11 (-160892363325204) box12263_8_gram7 box12263_8_gram8
private theorem box12263_8_gram6_checked : box12263_8_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box12263_8_gram6_run box12263_8_gram6_left_eq box12263_8_gram6_right_eq box12263_8_gram7_checked box12263_8_gram8_checked

private theorem box12263_8_gram9_run : box12263_8_gram5_right.bind (run row12263Orientation.signs 0 0x0) = box12263_8_gram5_right :=
  run_from_zero row12263Orientation.signs 0 box12263_8_gram5_right

private def box12263_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram5_right 0 0 8 11 (-160892363325204) false).map Grid.toRows)
private def box12263_8_gram9_left : Option (Grid 12) := box12263_8_gram9_leftRows.map Grid.ofRows
private theorem box12263_8_gram9_left_eq : splitChild? row12263Orientation.signs box12263_8_gram5_right 0 0 8 11 (-160892363325204) false = box12263_8_gram9_left := by decide +kernel

private def box12263_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram5_right 0 0 8 11 (-160892363325204) true).map Grid.toRows)
private def box12263_8_gram9_right : Option (Grid 12) := box12263_8_gram9_rightRows.map Grid.ofRows
private theorem box12263_8_gram9_right_eq : splitChild? row12263Orientation.signs box12263_8_gram5_right 0 0 8 11 (-160892363325204) true = box12263_8_gram9_right := by decide +kernel

private def box12263_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram9_left.bind (run row12263Orientation.signs 6 0x82b5b2a5a5b6658282b5b2a5))).map Grid.toRows)
private def box12263_8_gram10_run0 : Option (Grid 12) := box12263_8_gram10_run0Rows.map Grid.ofRows
private theorem box12263_8_gram10_run0_eq : (box12263_8_gram9_left.bind (run row12263Orientation.signs 6 0x82b5b2a5a5b6658282b5b2a5)) = box12263_8_gram10_run0 := by decide +kernel

private theorem box12263_8_gram10_run : box12263_8_gram9_left.bind (run row12263Orientation.signs 6 0x82b5b2a5a5b6658282b5b2a5) = box12263_8_gram10_run0 :=
  box12263_8_gram10_run0_eq

private def box12263_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram10_run0 0 0 6 8 (-45341255885944) false).map Grid.toRows)
private def box12263_8_gram10_left : Option (Grid 12) := box12263_8_gram10_leftRows.map Grid.ofRows
private theorem box12263_8_gram10_left_eq : splitChild? row12263Orientation.signs box12263_8_gram10_run0 0 0 6 8 (-45341255885944) false = box12263_8_gram10_left := by decide +kernel

private def box12263_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram10_run0 0 0 6 8 (-45341255885944) true).map Grid.toRows)
private def box12263_8_gram10_right : Option (Grid 12) := box12263_8_gram10_rightRows.map Grid.ofRows
private theorem box12263_8_gram10_right_eq : splitChild? row12263Orientation.signs box12263_8_gram10_run0 0 0 6 8 (-45341255885944) true = box12263_8_gram10_right := by decide +kernel

private def box12263_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram10_left.bind (run row12263Orientation.signs 32 0x327663823210219782b672b68296928682b5b285729192712130321072ba21978296928682b5b28592712130321072ba21978296928682b5b28592712130321021978296928682b5b2859271213032102197829692712130321021979286))).map Grid.toRows)
private def box12263_8_gram11_run0 : Option (Grid 12) := box12263_8_gram11_run0Rows.map Grid.ofRows
private theorem box12263_8_gram11_run0_eq : (box12263_8_gram10_left.bind (run row12263Orientation.signs 32 0x327663823210219782b672b68296928682b5b285729192712130321072ba21978296928682b5b28592712130321072ba21978296928682b5b28592712130321021978296928682b5b2859271213032102197829692712130321021979286)) = box12263_8_gram11_run0 := by decide +kernel

private def box12263_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram11_run0.bind (run row12263Orientation.signs 15 0x327663823210219782b672b68296928682b5b285729192712130321072ba))).map Grid.toRows)
private def box12263_8_gram11_run32 : Option (Grid 12) := box12263_8_gram11_run32Rows.map Grid.ofRows
private theorem box12263_8_gram11_run32_eq : (box12263_8_gram11_run0.bind (run row12263Orientation.signs 15 0x327663823210219782b672b68296928682b5b285729192712130321072ba)) = box12263_8_gram11_run32 := by decide +kernel

private theorem box12263_8_gram11_run : box12263_8_gram10_left.bind (run row12263Orientation.signs 47 0x327663823210219782b672b68296928682b5b285729192712130321072ba21978296928682b5b28592712130321072ba21978296928682b5b28592712130321021978296928682b5b2859271213032102197829692712130321021979286) = box12263_8_gram11_run32 :=
  run_from_eq row12263Orientation.signs 32 15 0x327663823210219782b672b68296928682b5b285729192712130321072ba21978296928682b5b28592712130321072ba21978296928682b5b28592712130321021978296928682b5b2859271213032102197829692712130321021979286 box12263_8_gram11_run0_eq (box12263_8_gram11_run32_eq)

def box12263_8_gram11 : Tree 12 := .close 47 0x327663823210219782b672b68296928682b5b285729192712130321072ba21978296928682b5b28592712130321072ba21978296928682b5b28592712130321021978296928682b5b2859271213032102197829692712130321021979286
private theorem box12263_8_gram11_checked : box12263_8_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box12263_8_gram11_run (by decide +kernel)

private theorem box12263_8_gram12_run : box12263_8_gram10_right.bind (run row12263Orientation.signs 0 0x0) = box12263_8_gram10_right :=
  run_from_zero row12263Orientation.signs 0 box12263_8_gram10_right

private def box12263_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram10_right 0 0 8 11 (-184002584813056) false).map Grid.toRows)
private def box12263_8_gram12_left : Option (Grid 12) := box12263_8_gram12_leftRows.map Grid.ofRows
private theorem box12263_8_gram12_left_eq : splitChild? row12263Orientation.signs box12263_8_gram10_right 0 0 8 11 (-184002584813056) false = box12263_8_gram12_left := by decide +kernel

private def box12263_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram10_right 0 0 8 11 (-184002584813056) true).map Grid.toRows)
private def box12263_8_gram12_right : Option (Grid 12) := box12263_8_gram12_rightRows.map Grid.ofRows
private theorem box12263_8_gram12_right_eq : splitChild? row12263Orientation.signs box12263_8_gram10_right 0 0 8 11 (-184002584813056) true = box12263_8_gram12_right := by decide +kernel

private def box12263_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram12_left.bind (run row12263Orientation.signs 2 0x658265b8))).map Grid.toRows)
private def box12263_8_gram13_run0 : Option (Grid 12) := box12263_8_gram13_run0Rows.map Grid.ofRows
private theorem box12263_8_gram13_run0_eq : (box12263_8_gram12_left.bind (run row12263Orientation.signs 2 0x658265b8)) = box12263_8_gram13_run0 := by decide +kernel

private theorem box12263_8_gram13_run : box12263_8_gram12_left.bind (run row12263Orientation.signs 2 0x658265b8) = box12263_8_gram13_run0 :=
  box12263_8_gram13_run0_eq

private def box12263_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram13_run0 0 0 6 8 (-33786145142018) false).map Grid.toRows)
private def box12263_8_gram13_left : Option (Grid 12) := box12263_8_gram13_leftRows.map Grid.ofRows
private theorem box12263_8_gram13_left_eq : splitChild? row12263Orientation.signs box12263_8_gram13_run0 0 0 6 8 (-33786145142018) false = box12263_8_gram13_left := by decide +kernel

private def box12263_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram13_run0 0 0 6 8 (-33786145142018) true).map Grid.toRows)
private def box12263_8_gram13_right : Option (Grid 12) := box12263_8_gram13_rightRows.map Grid.ofRows
private theorem box12263_8_gram13_right_eq : splitChild? row12263Orientation.signs box12263_8_gram13_run0 0 0 6 8 (-33786145142018) true = box12263_8_gram13_right := by decide +kernel

private def box12263_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram13_left.bind (run row12263Orientation.signs 32 0x219797b692b672b6b296b986928682b5b985b28582a395627291927121303210a8b7219772b6b286928687b582b521303210219775b672b6b286928682b5b2a5a5b6b28682656582826565b887b6))).map Grid.toRows)
private def box12263_8_gram14_run0 : Option (Grid 12) := box12263_8_gram14_run0Rows.map Grid.ofRows
private theorem box12263_8_gram14_run0_eq : (box12263_8_gram13_left.bind (run row12263Orientation.signs 32 0x219797b692b672b6b296b986928682b5b985b28582a395627291927121303210a8b7219772b6b286928687b582b521303210219775b672b6b286928682b5b2a5a5b6b28682656582826565b887b6)) = box12263_8_gram14_run0 := by decide +kernel

private def box12263_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram14_run0.bind (run row12263Orientation.signs 7 0x219797b692b672b6b296b9869286))).map Grid.toRows)
private def box12263_8_gram14_run32 : Option (Grid 12) := box12263_8_gram14_run32Rows.map Grid.ofRows
private theorem box12263_8_gram14_run32_eq : (box12263_8_gram14_run0.bind (run row12263Orientation.signs 7 0x219797b692b672b6b296b9869286)) = box12263_8_gram14_run32 := by decide +kernel

private theorem box12263_8_gram14_run : box12263_8_gram13_left.bind (run row12263Orientation.signs 39 0x219797b692b672b6b296b986928682b5b985b28582a395627291927121303210a8b7219772b6b286928687b582b521303210219775b672b6b286928682b5b2a5a5b6b28682656582826565b887b6) = box12263_8_gram14_run32 :=
  run_from_eq row12263Orientation.signs 32 7 0x219797b692b672b6b296b986928682b5b985b28582a395627291927121303210a8b7219772b6b286928687b582b521303210219775b672b6b286928682b5b2a5a5b6b28682656582826565b887b6 box12263_8_gram14_run0_eq (box12263_8_gram14_run32_eq)

def box12263_8_gram14 : Tree 12 := .close 39 0x219797b692b672b6b296b986928682b5b985b28582a395627291927121303210a8b7219772b6b286928687b582b521303210219775b672b6b286928682b5b2a5a5b6b28682656582826565b887b6
private theorem box12263_8_gram14_checked : box12263_8_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box12263_8_gram14_run (by decide +kernel)

private def box12263_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram13_right.bind (run row12263Orientation.signs 18 0x312032a82197a8b697b672b6b28682b5b985a8b787b68796b9869586b286928682656582))).map Grid.toRows)
private def box12263_8_gram15_run0 : Option (Grid 12) := box12263_8_gram15_run0Rows.map Grid.ofRows
private theorem box12263_8_gram15_run0_eq : (box12263_8_gram13_right.bind (run row12263Orientation.signs 18 0x312032a82197a8b697b672b6b28682b5b985a8b787b68796b9869586b286928682656582)) = box12263_8_gram15_run0 := by decide +kernel

private theorem box12263_8_gram15_run : box12263_8_gram13_right.bind (run row12263Orientation.signs 18 0x312032a82197a8b697b672b6b28682b5b985a8b787b68796b9869586b286928682656582) = box12263_8_gram15_run0 :=
  box12263_8_gram15_run0_eq

def box12263_8_gram15 : Tree 12 := .close 18 0x312032a82197a8b697b672b6b28682b5b985a8b787b68796b9869586b286928682656582
private theorem box12263_8_gram15_checked : box12263_8_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box12263_8_gram15_run (by decide +kernel)

def box12263_8_gram13 : Tree 12 := .split 2 0x658265b8 6 8 (-33786145142018) box12263_8_gram14 box12263_8_gram15
private theorem box12263_8_gram13_checked : box12263_8_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box12263_8_gram13_run box12263_8_gram13_left_eq box12263_8_gram13_right_eq box12263_8_gram14_checked box12263_8_gram15_checked

private def box12263_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram12_right.bind (run row12263Orientation.signs 12 0x97212130321032a82197a8b672b6b28682b5a8b787b6b286))).map Grid.toRows)
private def box12263_8_gram16_run0 : Option (Grid 12) := box12263_8_gram16_run0Rows.map Grid.ofRows
private theorem box12263_8_gram16_run0_eq : (box12263_8_gram12_right.bind (run row12263Orientation.signs 12 0x97212130321032a82197a8b672b6b28682b5a8b787b6b286)) = box12263_8_gram16_run0 := by decide +kernel

private theorem box12263_8_gram16_run : box12263_8_gram12_right.bind (run row12263Orientation.signs 12 0x97212130321032a82197a8b672b6b28682b5a8b787b6b286) = box12263_8_gram16_run0 :=
  box12263_8_gram16_run0_eq

def box12263_8_gram16 : Tree 12 := .close 12 0x97212130321032a82197a8b672b6b28682b5a8b787b6b286
private theorem box12263_8_gram16_checked : box12263_8_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box12263_8_gram16_run (by decide +kernel)

def box12263_8_gram12 : Tree 12 := .split 0 0x0 8 11 (-184002584813056) box12263_8_gram13 box12263_8_gram16
private theorem box12263_8_gram12_checked : box12263_8_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box12263_8_gram12_run box12263_8_gram12_left_eq box12263_8_gram12_right_eq box12263_8_gram13_checked box12263_8_gram16_checked

def box12263_8_gram10 : Tree 12 := .split 6 0x82b5b2a5a5b6658282b5b2a5 6 8 (-45341255885944) box12263_8_gram11 box12263_8_gram12
private theorem box12263_8_gram10_checked : box12263_8_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box12263_8_gram10_run box12263_8_gram10_left_eq box12263_8_gram10_right_eq box12263_8_gram11_checked box12263_8_gram12_checked

private def box12263_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram9_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_8_gram17_run0 : Option (Grid 12) := box12263_8_gram17_run0Rows.map Grid.ofRows
private theorem box12263_8_gram17_run0_eq : (box12263_8_gram9_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_8_gram17_run0 := by decide +kernel

private theorem box12263_8_gram17_run : box12263_8_gram9_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_8_gram17_run0 :=
  box12263_8_gram17_run0_eq

private def box12263_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram17_run0 0 0 6 8 (-45341255885944) false).map Grid.toRows)
private def box12263_8_gram17_left : Option (Grid 12) := box12263_8_gram17_leftRows.map Grid.ofRows
private theorem box12263_8_gram17_left_eq : splitChild? row12263Orientation.signs box12263_8_gram17_run0 0 0 6 8 (-45341255885944) false = box12263_8_gram17_left := by decide +kernel

private def box12263_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram17_run0 0 0 6 8 (-45341255885944) true).map Grid.toRows)
private def box12263_8_gram17_right : Option (Grid 12) := box12263_8_gram17_rightRows.map Grid.ofRows
private theorem box12263_8_gram17_right_eq : splitChild? row12263Orientation.signs box12263_8_gram17_run0 0 0 6 8 (-45341255885944) true = box12263_8_gram17_right := by decide +kernel

private def box12263_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram17_left.bind (run row12263Orientation.signs 5 0x9586826565b865a8a8b6))).map Grid.toRows)
private def box12263_8_gram18_run0 : Option (Grid 12) := box12263_8_gram18_run0Rows.map Grid.ofRows
private theorem box12263_8_gram18_run0_eq : (box12263_8_gram17_left.bind (run row12263Orientation.signs 5 0x9586826565b865a8a8b6)) = box12263_8_gram18_run0 := by decide +kernel

private theorem box12263_8_gram18_run : box12263_8_gram17_left.bind (run row12263Orientation.signs 5 0x9586826565b865a8a8b6) = box12263_8_gram18_run0 :=
  box12263_8_gram18_run0_eq

private def box12263_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram18_run0 0 0 8 11 (-137782141837352) false).map Grid.toRows)
private def box12263_8_gram18_left : Option (Grid 12) := box12263_8_gram18_leftRows.map Grid.ofRows
private theorem box12263_8_gram18_left_eq : splitChild? row12263Orientation.signs box12263_8_gram18_run0 0 0 8 11 (-137782141837352) false = box12263_8_gram18_left := by decide +kernel

private def box12263_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram18_run0 0 0 8 11 (-137782141837352) true).map Grid.toRows)
private def box12263_8_gram18_right : Option (Grid 12) := box12263_8_gram18_rightRows.map Grid.ofRows
private theorem box12263_8_gram18_right_eq : splitChild? row12263Orientation.signs box12263_8_gram18_run0 0 0 8 11 (-137782141837352) true = box12263_8_gram18_right := by decide +kernel

private def box12263_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram18_left.bind (run row12263Orientation.signs 9 0xb28582a332102197a8b672b6b296b986b985))).map Grid.toRows)
private def box12263_8_gram19_run0 : Option (Grid 12) := box12263_8_gram19_run0Rows.map Grid.ofRows
private theorem box12263_8_gram19_run0_eq : (box12263_8_gram18_left.bind (run row12263Orientation.signs 9 0xb28582a332102197a8b672b6b296b986b985)) = box12263_8_gram19_run0 := by decide +kernel

private theorem box12263_8_gram19_run : box12263_8_gram18_left.bind (run row12263Orientation.signs 9 0xb28582a332102197a8b672b6b296b986b985) = box12263_8_gram19_run0 :=
  box12263_8_gram19_run0_eq

def box12263_8_gram19 : Tree 12 := .close 9 0xb28582a332102197a8b672b6b296b986b985
private theorem box12263_8_gram19_checked : box12263_8_gram19.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box12263_8_gram19_run (by decide +kernel)

private def box12263_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram18_right.bind (run row12263Orientation.signs 25 0x985495628462546292714271423121304210321064ba54ba43ba65b8b497649742972197b38797b687b672b6b296b986b985))).map Grid.toRows)
private def box12263_8_gram20_run0 : Option (Grid 12) := box12263_8_gram20_run0Rows.map Grid.ofRows
private theorem box12263_8_gram20_run0_eq : (box12263_8_gram18_right.bind (run row12263Orientation.signs 25 0x985495628462546292714271423121304210321064ba54ba43ba65b8b497649742972197b38797b687b672b6b296b986b985)) = box12263_8_gram20_run0 := by decide +kernel

private theorem box12263_8_gram20_run : box12263_8_gram18_right.bind (run row12263Orientation.signs 25 0x985495628462546292714271423121304210321064ba54ba43ba65b8b497649742972197b38797b687b672b6b296b986b985) = box12263_8_gram20_run0 :=
  box12263_8_gram20_run0_eq

def box12263_8_gram20 : Tree 12 := .close 25 0x985495628462546292714271423121304210321064ba54ba43ba65b8b497649742972197b38797b687b672b6b296b986b985
private theorem box12263_8_gram20_checked : box12263_8_gram20.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box12263_8_gram20_run (by decide +kernel)

def box12263_8_gram18 : Tree 12 := .split 5 0x9586826565b865a8a8b6 8 11 (-137782141837352) box12263_8_gram19 box12263_8_gram20
private theorem box12263_8_gram18_checked : box12263_8_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box12263_8_gram18_run box12263_8_gram18_left_eq box12263_8_gram18_right_eq box12263_8_gram19_checked box12263_8_gram20_checked

private def box12263_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram17_right.bind (run row12263Orientation.signs 13 0x312032a8219772b6b28682b5b28682b5b286826565b865a8a8b6))).map Grid.toRows)
private def box12263_8_gram21_run0 : Option (Grid 12) := box12263_8_gram21_run0Rows.map Grid.ofRows
private theorem box12263_8_gram21_run0_eq : (box12263_8_gram17_right.bind (run row12263Orientation.signs 13 0x312032a8219772b6b28682b5b28682b5b286826565b865a8a8b6)) = box12263_8_gram21_run0 := by decide +kernel

private theorem box12263_8_gram21_run : box12263_8_gram17_right.bind (run row12263Orientation.signs 13 0x312032a8219772b6b28682b5b28682b5b286826565b865a8a8b6) = box12263_8_gram21_run0 :=
  box12263_8_gram21_run0_eq

def box12263_8_gram21 : Tree 12 := .close 13 0x312032a8219772b6b28682b5b28682b5b286826565b865a8a8b6
private theorem box12263_8_gram21_checked : box12263_8_gram21.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box12263_8_gram21_run (by decide +kernel)

def box12263_8_gram17 : Tree 12 := .split 2 0xa8b787b6 6 8 (-45341255885944) box12263_8_gram18 box12263_8_gram21
private theorem box12263_8_gram17_checked : box12263_8_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box12263_8_gram17_run box12263_8_gram17_left_eq box12263_8_gram17_right_eq box12263_8_gram18_checked box12263_8_gram21_checked

def box12263_8_gram9 : Tree 12 := .split 0 0x0 8 11 (-160892363325204) box12263_8_gram10 box12263_8_gram17
private theorem box12263_8_gram9_checked : box12263_8_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box12263_8_gram9_run box12263_8_gram9_left_eq box12263_8_gram9_right_eq box12263_8_gram10_checked box12263_8_gram17_checked

def box12263_8_gram5 : Tree 12 := .split 1 0x82b5 6 8 (-68451477373796) box12263_8_gram6 box12263_8_gram9
private theorem box12263_8_gram5_checked : box12263_8_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box12263_8_gram5_run box12263_8_gram5_left_eq box12263_8_gram5_right_eq box12263_8_gram6_checked box12263_8_gram9_checked

private theorem box12263_8_gram22_run : box12263_8_gram4_right.bind (run row12263Orientation.signs 0 0x0) = box12263_8_gram4_right :=
  run_from_zero row12263Orientation.signs 0 box12263_8_gram4_right

private def box12263_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram4_right 0 0 6 8 (-68451477373796) false).map Grid.toRows)
private def box12263_8_gram22_left : Option (Grid 12) := box12263_8_gram22_leftRows.map Grid.ofRows
private theorem box12263_8_gram22_left_eq : splitChild? row12263Orientation.signs box12263_8_gram4_right 0 0 6 8 (-68451477373796) false = box12263_8_gram22_left := by decide +kernel

private def box12263_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram4_right 0 0 6 8 (-68451477373796) true).map Grid.toRows)
private def box12263_8_gram22_right : Option (Grid 12) := box12263_8_gram22_rightRows.map Grid.ofRows
private theorem box12263_8_gram22_right_eq : splitChild? row12263Orientation.signs box12263_8_gram4_right 0 0 6 8 (-68451477373796) true = box12263_8_gram22_right := by decide +kernel

private def box12263_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram22_left.bind (run row12263Orientation.signs 7 0xb8a687a6a8b6b8a6a8b787b6a896))).map Grid.toRows)
private def box12263_8_gram23_run0 : Option (Grid 12) := box12263_8_gram23_run0Rows.map Grid.ofRows
private theorem box12263_8_gram23_run0_eq : (box12263_8_gram22_left.bind (run row12263Orientation.signs 7 0xb8a687a6a8b6b8a6a8b787b6a896)) = box12263_8_gram23_run0 := by decide +kernel

private theorem box12263_8_gram23_run : box12263_8_gram22_left.bind (run row12263Orientation.signs 7 0xb8a687a6a8b6b8a6a8b787b6a896) = box12263_8_gram23_run0 :=
  box12263_8_gram23_run0_eq

private def box12263_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram23_run0 0 0 8 11 (-82891130789449) false).map Grid.toRows)
private def box12263_8_gram23_left : Option (Grid 12) := box12263_8_gram23_leftRows.map Grid.ofRows
private theorem box12263_8_gram23_left_eq : splitChild? row12263Orientation.signs box12263_8_gram23_run0 0 0 8 11 (-82891130789449) false = box12263_8_gram23_left := by decide +kernel

private def box12263_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram23_run0 0 0 8 11 (-82891130789449) true).map Grid.toRows)
private def box12263_8_gram23_right : Option (Grid 12) := box12263_8_gram23_rightRows.map Grid.ofRows
private theorem box12263_8_gram23_right_eq : splitChild? row12263Orientation.signs box12263_8_gram23_run0 0 0 8 11 (-82891130789449) true = box12263_8_gram23_right := by decide +kernel

private def box12263_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram23_left.bind (run row12263Orientation.signs 9 0xb986b985956286b965b8b896b985956265b8))).map Grid.toRows)
private def box12263_8_gram24_run0 : Option (Grid 12) := box12263_8_gram24_run0Rows.map Grid.ofRows
private theorem box12263_8_gram24_run0_eq : (box12263_8_gram23_left.bind (run row12263Orientation.signs 9 0xb986b985956286b965b8b896b985956265b8)) = box12263_8_gram24_run0 := by decide +kernel

private theorem box12263_8_gram24_run : box12263_8_gram23_left.bind (run row12263Orientation.signs 9 0xb986b985956286b965b8b896b985956265b8) = box12263_8_gram24_run0 :=
  box12263_8_gram24_run0_eq

def box12263_8_gram24 : Tree 12 := .close 9 0xb986b985956286b965b8b896b985956265b8
private theorem box12263_8_gram24_checked : box12263_8_gram24.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box12263_8_gram24_run (by decide +kernel)

private def box12263_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram23_right.bind (run row12263Orientation.signs 9 0xa894a964649884b7b497a9b6a8b687b6b986))).map Grid.toRows)
private def box12263_8_gram25_run0 : Option (Grid 12) := box12263_8_gram25_run0Rows.map Grid.ofRows
private theorem box12263_8_gram25_run0_eq : (box12263_8_gram23_right.bind (run row12263Orientation.signs 9 0xa894a964649884b7b497a9b6a8b687b6b986)) = box12263_8_gram25_run0 := by decide +kernel

private theorem box12263_8_gram25_run : box12263_8_gram23_right.bind (run row12263Orientation.signs 9 0xa894a964649884b7b497a9b6a8b687b6b986) = box12263_8_gram25_run0 :=
  box12263_8_gram25_run0_eq

def box12263_8_gram25 : Tree 12 := .close 9 0xa894a964649884b7b497a9b6a8b687b6b986
private theorem box12263_8_gram25_checked : box12263_8_gram25.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box12263_8_gram25_run (by decide +kernel)

def box12263_8_gram23 : Tree 12 := .split 7 0xb8a687a6a8b6b8a6a8b787b6a896 8 11 (-82891130789449) box12263_8_gram24 box12263_8_gram25
private theorem box12263_8_gram23_checked : box12263_8_gram23.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box12263_8_gram23_run box12263_8_gram23_left_eq box12263_8_gram23_right_eq box12263_8_gram24_checked box12263_8_gram25_checked

private def box12263_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram22_right.bind (run row12263Orientation.signs 3 0x9586a8b787b6))).map Grid.toRows)
private def box12263_8_gram26_run0 : Option (Grid 12) := box12263_8_gram26_run0Rows.map Grid.ofRows
private theorem box12263_8_gram26_run0_eq : (box12263_8_gram22_right.bind (run row12263Orientation.signs 3 0x9586a8b787b6)) = box12263_8_gram26_run0 := by decide +kernel

private theorem box12263_8_gram26_run : box12263_8_gram22_right.bind (run row12263Orientation.signs 3 0x9586a8b787b6) = box12263_8_gram26_run0 :=
  box12263_8_gram26_run0_eq

private def box12263_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram26_run0 0 0 8 11 (-68451477373796) false).map Grid.toRows)
private def box12263_8_gram26_left : Option (Grid 12) := box12263_8_gram26_leftRows.map Grid.ofRows
private theorem box12263_8_gram26_left_eq : splitChild? row12263Orientation.signs box12263_8_gram26_run0 0 0 8 11 (-68451477373796) false = box12263_8_gram26_left := by decide +kernel

private def box12263_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram26_run0 0 0 8 11 (-68451477373796) true).map Grid.toRows)
private def box12263_8_gram26_right : Option (Grid 12) := box12263_8_gram26_rightRows.map Grid.ofRows
private theorem box12263_8_gram26_right_eq : splitChild? row12263Orientation.signs box12263_8_gram26_run0 0 0 8 11 (-68451477373796) true = box12263_8_gram26_right := by decide +kernel

private def box12263_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram26_left.bind (run row12263Orientation.signs 10 0xa9b7b9859580903165b893b8b387a8b687b6b985))).map Grid.toRows)
private def box12263_8_gram27_run0 : Option (Grid 12) := box12263_8_gram27_run0Rows.map Grid.ofRows
private theorem box12263_8_gram27_run0_eq : (box12263_8_gram26_left.bind (run row12263Orientation.signs 10 0xa9b7b9859580903165b893b8b387a8b687b6b985)) = box12263_8_gram27_run0 := by decide +kernel

private theorem box12263_8_gram27_run : box12263_8_gram26_left.bind (run row12263Orientation.signs 10 0xa9b7b9859580903165b893b8b387a8b687b6b985) = box12263_8_gram27_run0 :=
  box12263_8_gram27_run0_eq

private def box12263_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram27_run0 0 0 6 8 (-45341255885944) false).map Grid.toRows)
private def box12263_8_gram27_left : Option (Grid 12) := box12263_8_gram27_leftRows.map Grid.ofRows
private theorem box12263_8_gram27_left_eq : splitChild? row12263Orientation.signs box12263_8_gram27_run0 0 0 6 8 (-45341255885944) false = box12263_8_gram27_left := by decide +kernel

private def box12263_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram27_run0 0 0 6 8 (-45341255885944) true).map Grid.toRows)
private def box12263_8_gram27_right : Option (Grid 12) := box12263_8_gram27_rightRows.map Grid.ofRows
private theorem box12263_8_gram27_right_eq : splitChild? row12263Orientation.signs box12263_8_gram27_run0 0 0 6 8 (-45341255885944) true = box12263_8_gram27_right := by decide +kernel

private def box12263_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram27_left.bind (run row12263Orientation.signs 17 0xb698b986b985b8969586b98595b365b893b853b865a8b387a8b687b6b8a687a6a896))).map Grid.toRows)
private def box12263_8_gram28_run0 : Option (Grid 12) := box12263_8_gram28_run0Rows.map Grid.ofRows
private theorem box12263_8_gram28_run0_eq : (box12263_8_gram27_left.bind (run row12263Orientation.signs 17 0xb698b986b985b8969586b98595b365b893b853b865a8b387a8b687b6b8a687a6a896)) = box12263_8_gram28_run0 := by decide +kernel

private theorem box12263_8_gram28_run : box12263_8_gram27_left.bind (run row12263Orientation.signs 17 0xb698b986b985b8969586b98595b365b893b853b865a8b387a8b687b6b8a687a6a896) = box12263_8_gram28_run0 :=
  box12263_8_gram28_run0_eq

def box12263_8_gram28 : Tree 12 := .close 17 0xb698b986b985b8969586b98595b365b893b853b865a8b387a8b687b6b8a687a6a896
private theorem box12263_8_gram28_checked : box12263_8_gram28.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box12263_8_gram28_run (by decide +kernel)

private def box12263_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram27_right.bind (run row12263Orientation.signs 32 0x729192319721213093103210219772b6b296917490626032923121303210219772b697a6b296917492712130321093b82197a9b672b697a6b296b9859271a9b672b6a9869586b28682b5b2a5b985826565b865a863a8b387a8b687b6a5869586))).map Grid.toRows)
private def box12263_8_gram29_run0 : Option (Grid 12) := box12263_8_gram29_run0Rows.map Grid.ofRows
private theorem box12263_8_gram29_run0_eq : (box12263_8_gram27_right.bind (run row12263Orientation.signs 32 0x729192319721213093103210219772b6b296917490626032923121303210219772b697a6b296917492712130321093b82197a9b672b697a6b296b9859271a9b672b6a9869586b28682b5b2a5b985826565b865a863a8b387a8b687b6a5869586)) = box12263_8_gram29_run0 := by decide +kernel

private def box12263_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram29_run0.bind (run row12263Orientation.signs 16 0x729192319721213093103210219772b6b2969174906260329231213032102197))).map Grid.toRows)
private def box12263_8_gram29_run32 : Option (Grid 12) := box12263_8_gram29_run32Rows.map Grid.ofRows
private theorem box12263_8_gram29_run32_eq : (box12263_8_gram29_run0.bind (run row12263Orientation.signs 16 0x729192319721213093103210219772b6b2969174906260329231213032102197)) = box12263_8_gram29_run32 := by decide +kernel

private theorem box12263_8_gram29_run : box12263_8_gram27_right.bind (run row12263Orientation.signs 48 0x729192319721213093103210219772b6b296917490626032923121303210219772b697a6b296917492712130321093b82197a9b672b697a6b296b9859271a9b672b6a9869586b28682b5b2a5b985826565b865a863a8b387a8b687b6a5869586) = box12263_8_gram29_run32 :=
  run_from_eq row12263Orientation.signs 32 16 0x729192319721213093103210219772b6b296917490626032923121303210219772b697a6b296917492712130321093b82197a9b672b697a6b296b9859271a9b672b6a9869586b28682b5b2a5b985826565b865a863a8b387a8b687b6a5869586 box12263_8_gram29_run0_eq (box12263_8_gram29_run32_eq)

def box12263_8_gram29 : Tree 12 := .close 48 0x729192319721213093103210219772b6b296917490626032923121303210219772b697a6b296917492712130321093b82197a9b672b697a6b296b9859271a9b672b6a9869586b28682b5b2a5b985826565b865a863a8b387a8b687b6a5869586
private theorem box12263_8_gram29_checked : box12263_8_gram29.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box12263_8_gram29_run (by decide +kernel)

def box12263_8_gram27 : Tree 12 := .split 10 0xa9b7b9859580903165b893b8b387a8b687b6b985 6 8 (-45341255885944) box12263_8_gram28 box12263_8_gram29
private theorem box12263_8_gram27_checked : box12263_8_gram27.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box12263_8_gram27_run box12263_8_gram27_left_eq box12263_8_gram27_right_eq box12263_8_gram28_checked box12263_8_gram29_checked

private def box12263_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram26_right.bind (run row12263Orientation.signs 28 0x65b732a075baa5b7a0b550a275baa5b775baa5b7a0b275baa5b7b2a575baa5b775baa5b775baa586a08375b865b8a8b687b6b086b085b083))).map Grid.toRows)
private def box12263_8_gram30_run0 : Option (Grid 12) := box12263_8_gram30_run0Rows.map Grid.ofRows
private theorem box12263_8_gram30_run0_eq : (box12263_8_gram26_right.bind (run row12263Orientation.signs 28 0x65b732a075baa5b7a0b550a275baa5b775baa5b7a0b275baa5b7b2a575baa5b775baa5b775baa586a08375b865b8a8b687b6b086b085b083)) = box12263_8_gram30_run0 := by decide +kernel

private theorem box12263_8_gram30_run : box12263_8_gram26_right.bind (run row12263Orientation.signs 28 0x65b732a075baa5b7a0b550a275baa5b775baa5b7a0b275baa5b7b2a575baa5b775baa5b775baa586a08375b865b8a8b687b6b086b085b083) = box12263_8_gram30_run0 :=
  box12263_8_gram30_run0_eq

private def box12263_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram30_run0 0 0 6 8 (-45341255885944) false).map Grid.toRows)
private def box12263_8_gram30_left : Option (Grid 12) := box12263_8_gram30_leftRows.map Grid.ofRows
private theorem box12263_8_gram30_left_eq : splitChild? row12263Orientation.signs box12263_8_gram30_run0 0 0 6 8 (-45341255885944) false = box12263_8_gram30_left := by decide +kernel

private def box12263_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_8_gram30_run0 0 0 6 8 (-45341255885944) true).map Grid.toRows)
private def box12263_8_gram30_right : Option (Grid 12) := box12263_8_gram30_rightRows.map Grid.ofRows
private theorem box12263_8_gram30_right_eq : splitChild? row12263Orientation.signs box12263_8_gram30_run0 0 0 6 8 (-45341255885944) true = box12263_8_gram30_right := by decide +kernel

private def box12263_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram30_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986))).map Grid.toRows)
private def box12263_8_gram31_run0 : Option (Grid 12) := box12263_8_gram31_run0Rows.map Grid.ofRows
private theorem box12263_8_gram31_run0_eq : (box12263_8_gram30_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986)) = box12263_8_gram31_run0 := by decide +kernel

private theorem box12263_8_gram31_run : box12263_8_gram30_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986) = box12263_8_gram31_run0 :=
  box12263_8_gram31_run0_eq

def box12263_8_gram31 : Tree 12 := .close 3 0xb8a6a896a986
private theorem box12263_8_gram31_checked : box12263_8_gram31.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box12263_8_gram31_run (by decide +kernel)

private def box12263_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram30_right.bind (run row12263Orientation.signs 32 0x9062923190319130213093103210219772b6b28682b5b2a59062927190312130321093b860b82197b38787b672b6b9a682a6b986a986b286a286928682b5b2a582652130))).map Grid.toRows)
private def box12263_8_gram32_run0 : Option (Grid 12) := box12263_8_gram32_run0Rows.map Grid.ofRows
private theorem box12263_8_gram32_run0_eq : (box12263_8_gram30_right.bind (run row12263Orientation.signs 32 0x9062923190319130213093103210219772b6b28682b5b2a59062927190312130321093b860b82197b38787b672b6b9a682a6b986a986b286a286928682b5b2a582652130)) = box12263_8_gram32_run0 := by decide +kernel

private def box12263_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_8_gram32_run0.bind (run row12263Orientation.signs 2 0x90629231))).map Grid.toRows)
private def box12263_8_gram32_run32 : Option (Grid 12) := box12263_8_gram32_run32Rows.map Grid.ofRows
private theorem box12263_8_gram32_run32_eq : (box12263_8_gram32_run0.bind (run row12263Orientation.signs 2 0x90629231)) = box12263_8_gram32_run32 := by decide +kernel

private theorem box12263_8_gram32_run : box12263_8_gram30_right.bind (run row12263Orientation.signs 34 0x9062923190319130213093103210219772b6b28682b5b2a59062927190312130321093b860b82197b38787b672b6b9a682a6b986a986b286a286928682b5b2a582652130) = box12263_8_gram32_run32 :=
  run_from_eq row12263Orientation.signs 32 2 0x9062923190319130213093103210219772b6b28682b5b2a59062927190312130321093b860b82197b38787b672b6b9a682a6b986a986b286a286928682b5b2a582652130 box12263_8_gram32_run0_eq (box12263_8_gram32_run32_eq)

def box12263_8_gram32 : Tree 12 := .close 34 0x9062923190319130213093103210219772b6b28682b5b2a59062927190312130321093b860b82197b38787b672b6b9a682a6b986a986b286a286928682b5b2a582652130
private theorem box12263_8_gram32_checked : box12263_8_gram32.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box12263_8_gram32_run (by decide +kernel)

def box12263_8_gram30 : Tree 12 := .split 28 0x65b732a075baa5b7a0b550a275baa5b775baa5b7a0b275baa5b7b2a575baa5b775baa5b775baa586a08375b865b8a8b687b6b086b085b083 6 8 (-45341255885944) box12263_8_gram31 box12263_8_gram32
private theorem box12263_8_gram30_checked : box12263_8_gram30.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box12263_8_gram30_run box12263_8_gram30_left_eq box12263_8_gram30_right_eq box12263_8_gram31_checked box12263_8_gram32_checked

def box12263_8_gram26 : Tree 12 := .split 3 0x9586a8b787b6 8 11 (-68451477373796) box12263_8_gram27 box12263_8_gram30
private theorem box12263_8_gram26_checked : box12263_8_gram26.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box12263_8_gram26_run box12263_8_gram26_left_eq box12263_8_gram26_right_eq box12263_8_gram27_checked box12263_8_gram30_checked

def box12263_8_gram22 : Tree 12 := .split 0 0x0 6 8 (-68451477373796) box12263_8_gram23 box12263_8_gram26
private theorem box12263_8_gram22_checked : box12263_8_gram22.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box12263_8_gram22_run box12263_8_gram22_left_eq box12263_8_gram22_right_eq box12263_8_gram23_checked box12263_8_gram26_checked

def box12263_8_gram4 : Tree 12 := .split 2 0x43104031 8 11 (-114671920349500) box12263_8_gram5 box12263_8_gram22
private theorem box12263_8_gram4_checked : box12263_8_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_8_gram4_run box12263_8_gram4_left_eq box12263_8_gram4_right_eq box12263_8_gram5_checked box12263_8_gram22_checked

def box12263_8_gram0 : Tree 12 := .split 18 0x213032109271213032102130321021303210439193712130321072b6b976a97491742130 6 8 (-114671920349500) box12263_8_gram1 box12263_8_gram4
private theorem box12263_8_gram0_checked : box12263_8_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_8_start = true :=
  Tree.checkToFrom_split_eq box12263_8_gram0_run box12263_8_gram0_left_eq box12263_8_gram0_right_eq box12263_8_gram1_checked box12263_8_gram4_checked

def box12263_8 : CoherenceTree 12 := .box box12263_8_gram0

theorem box12263_8_checked : box12263_8.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12263_8_gram0)
    box12263_8_start_eq box12263_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
