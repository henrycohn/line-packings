module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box11.Bounds

/-! # Gram checks for row 17606 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_11_gram1_run : box17606_11_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_11_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_11_gram0_left

private def box17606_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram0_left 0 0 1 5 (118922601472234) false).map Grid.toRows)
private def box17606_11_gram1_left : Option (Grid 12) := box17606_11_gram1_leftRows.map Grid.ofRows
private theorem box17606_11_gram1_left_eq : splitChild? row17606Orientation.signs box17606_11_gram0_left 0 0 1 5 (118922601472234) false = box17606_11_gram1_left := by decide +kernel

private def box17606_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram0_left 0 0 1 5 (118922601472234) true).map Grid.toRows)
private def box17606_11_gram1_right : Option (Grid 12) := box17606_11_gram1_rightRows.map Grid.ofRows
private theorem box17606_11_gram1_right_eq : splitChild? row17606Orientation.signs box17606_11_gram0_left 0 0 1 5 (118922601472234) true = box17606_11_gram1_right := by decide +kernel

private theorem box17606_11_gram2_run : box17606_11_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_11_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_11_gram1_left

private def box17606_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram1_left 0 0 0 5 (74273345197498) false).map Grid.toRows)
private def box17606_11_gram2_left : Option (Grid 12) := box17606_11_gram2_leftRows.map Grid.ofRows
private theorem box17606_11_gram2_left_eq : splitChild? row17606Orientation.signs box17606_11_gram1_left 0 0 0 5 (74273345197498) false = box17606_11_gram2_left := by decide +kernel

private def box17606_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram1_left 0 0 0 5 (74273345197498) true).map Grid.toRows)
private def box17606_11_gram2_right : Option (Grid 12) := box17606_11_gram2_rightRows.map Grid.ofRows
private theorem box17606_11_gram2_right_eq : splitChild? row17606Orientation.signs box17606_11_gram1_left 0 0 0 5 (74273345197498) true = box17606_11_gram2_right := by decide +kernel

private def box17606_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram2_left.bind (run row17606Orientation.signs 7 0x512082b121303210213032102150))).map Grid.toRows)
private def box17606_11_gram3_run0 : Option (Grid 12) := box17606_11_gram3_run0Rows.map Grid.ofRows
private theorem box17606_11_gram3_run0_eq : (box17606_11_gram2_left.bind (run row17606Orientation.signs 7 0x512082b121303210213032102150)) = box17606_11_gram3_run0 := by decide +kernel

private theorem box17606_11_gram3_run : box17606_11_gram2_left.bind (run row17606Orientation.signs 7 0x512082b121303210213032102150) = box17606_11_gram3_run0 :=
  box17606_11_gram3_run0_eq

private def box17606_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram3_run0 0 0 1 5 (68914157960322) false).map Grid.toRows)
private def box17606_11_gram3_left : Option (Grid 12) := box17606_11_gram3_leftRows.map Grid.ofRows
private theorem box17606_11_gram3_left_eq : splitChild? row17606Orientation.signs box17606_11_gram3_run0 0 0 1 5 (68914157960322) false = box17606_11_gram3_left := by decide +kernel

private def box17606_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram3_run0 0 0 1 5 (68914157960322) true).map Grid.toRows)
private def box17606_11_gram3_right : Option (Grid 12) := box17606_11_gram3_rightRows.map Grid.ofRows
private theorem box17606_11_gram3_right_eq : splitChild? row17606Orientation.signs box17606_11_gram3_run0 0 0 1 5 (68914157960322) true = box17606_11_gram3_right := by decide +kernel

private def box17606_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram3_left.bind (run row17606Orientation.signs 12 0x985185909560915098539562805192659583985385b15310))).map Grid.toRows)
private def box17606_11_gram4_run0 : Option (Grid 12) := box17606_11_gram4_run0Rows.map Grid.ofRows
private theorem box17606_11_gram4_run0_eq : (box17606_11_gram3_left.bind (run row17606Orientation.signs 12 0x985185909560915098539562805192659583985385b15310)) = box17606_11_gram4_run0 := by decide +kernel

private theorem box17606_11_gram4_run : box17606_11_gram3_left.bind (run row17606Orientation.signs 12 0x985185909560915098539562805192659583985385b15310) = box17606_11_gram4_run0 :=
  box17606_11_gram4_run0_eq

def box17606_11_gram4 : Tree 12 := .close 12 0x985185909560915098539562805192659583985385b15310
private theorem box17606_11_gram4_checked : box17606_11_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box17606_11_gram4_run (by decide +kernel)

private def box17606_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram3_right.bind (run row17606Orientation.signs 15 0x509695868693958398538653635285b15321213053203210b15485212150))).map Grid.toRows)
private def box17606_11_gram5_run0 : Option (Grid 12) := box17606_11_gram5_run0Rows.map Grid.ofRows
private theorem box17606_11_gram5_run0_eq : (box17606_11_gram3_right.bind (run row17606Orientation.signs 15 0x509695868693958398538653635285b15321213053203210b15485212150)) = box17606_11_gram5_run0 := by decide +kernel

private theorem box17606_11_gram5_run : box17606_11_gram3_right.bind (run row17606Orientation.signs 15 0x509695868693958398538653635285b15321213053203210b15485212150) = box17606_11_gram5_run0 :=
  box17606_11_gram5_run0_eq

def box17606_11_gram5 : Tree 12 := .close 15 0x509695868693958398538653635285b15321213053203210b15485212150
private theorem box17606_11_gram5_checked : box17606_11_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box17606_11_gram5_run (by decide +kernel)

def box17606_11_gram3 : Tree 12 := .split 7 0x512082b121303210213032102150 1 5 (68914157960322) box17606_11_gram4 box17606_11_gram5
private theorem box17606_11_gram3_checked : box17606_11_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box17606_11_gram3_run box17606_11_gram3_left_eq box17606_11_gram3_right_eq box17606_11_gram4_checked box17606_11_gram5_checked

private def box17606_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram2_right.bind (run row17606Orientation.signs 2 0x40316052))).map Grid.toRows)
private def box17606_11_gram6_run0 : Option (Grid 12) := box17606_11_gram6_run0Rows.map Grid.ofRows
private theorem box17606_11_gram6_run0_eq : (box17606_11_gram2_right.bind (run row17606Orientation.signs 2 0x40316052)) = box17606_11_gram6_run0 := by decide +kernel

private theorem box17606_11_gram6_run : box17606_11_gram2_right.bind (run row17606Orientation.signs 2 0x40316052) = box17606_11_gram6_run0 :=
  box17606_11_gram6_run0_eq

private def box17606_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram6_run0 0 0 1 5 (74273345197498) false).map Grid.toRows)
private def box17606_11_gram6_left : Option (Grid 12) := box17606_11_gram6_leftRows.map Grid.ofRows
private theorem box17606_11_gram6_left_eq : splitChild? row17606Orientation.signs box17606_11_gram6_run0 0 0 1 5 (74273345197498) false = box17606_11_gram6_left := by decide +kernel

private def box17606_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram6_run0 0 0 1 5 (74273345197498) true).map Grid.toRows)
private def box17606_11_gram6_right : Option (Grid 12) := box17606_11_gram6_rightRows.map Grid.ofRows
private theorem box17606_11_gram6_right_eq : splitChild? row17606Orientation.signs box17606_11_gram6_run0 0 0 1 5 (74273345197498) true = box17606_11_gram6_right := by decide +kernel

private def box17606_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram6_left.bind (run row17606Orientation.signs 14 0x98539851534153909560954085b1403185219460431082b140512150))).map Grid.toRows)
private def box17606_11_gram7_run0 : Option (Grid 12) := box17606_11_gram7_run0Rows.map Grid.ofRows
private theorem box17606_11_gram7_run0_eq : (box17606_11_gram6_left.bind (run row17606Orientation.signs 14 0x98539851534153909560954085b1403185219460431082b140512150)) = box17606_11_gram7_run0 := by decide +kernel

private theorem box17606_11_gram7_run : box17606_11_gram6_left.bind (run row17606Orientation.signs 14 0x98539851534153909560954085b1403185219460431082b140512150) = box17606_11_gram7_run0 :=
  box17606_11_gram7_run0_eq

def box17606_11_gram7 : Tree 12 := .close 14 0x98539851534153909560954085b1403185219460431082b140512150
private theorem box17606_11_gram7_checked : box17606_11_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box17606_11_gram7_run (by decide +kernel)

private def box17606_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram6_right.bind (run row17606Orientation.signs 6 0x82b194603210b15440512150))).map Grid.toRows)
private def box17606_11_gram8_run0 : Option (Grid 12) := box17606_11_gram8_run0Rows.map Grid.ofRows
private theorem box17606_11_gram8_run0_eq : (box17606_11_gram6_right.bind (run row17606Orientation.signs 6 0x82b194603210b15440512150)) = box17606_11_gram8_run0 := by decide +kernel

private theorem box17606_11_gram8_run : box17606_11_gram6_right.bind (run row17606Orientation.signs 6 0x82b194603210b15440512150) = box17606_11_gram8_run0 :=
  box17606_11_gram8_run0_eq

private def box17606_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram8_run0 0 0 0 5 (96597973334866) false).map Grid.toRows)
private def box17606_11_gram8_left : Option (Grid 12) := box17606_11_gram8_leftRows.map Grid.ofRows
private theorem box17606_11_gram8_left_eq : splitChild? row17606Orientation.signs box17606_11_gram8_run0 0 0 0 5 (96597973334866) false = box17606_11_gram8_left := by decide +kernel

private def box17606_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram8_run0 0 0 0 5 (96597973334866) true).map Grid.toRows)
private def box17606_11_gram8_right : Option (Grid 12) := box17606_11_gram8_rightRows.map Grid.ofRows
private theorem box17606_11_gram8_right_eq : splitChild? row17606Orientation.signs box17606_11_gram8_run0 0 0 0 5 (96597973334866) true = box17606_11_gram8_right := by decide +kernel

private def box17606_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram8_left.bind (run row17606Orientation.signs 8 0x90659583605285b18521956021505310))).map Grid.toRows)
private def box17606_11_gram9_run0 : Option (Grid 12) := box17606_11_gram9_run0Rows.map Grid.ofRows
private theorem box17606_11_gram9_run0_eq : (box17606_11_gram8_left.bind (run row17606Orientation.signs 8 0x90659583605285b18521956021505310)) = box17606_11_gram9_run0 := by decide +kernel

private theorem box17606_11_gram9_run : box17606_11_gram8_left.bind (run row17606Orientation.signs 8 0x90659583605285b18521956021505310) = box17606_11_gram9_run0 :=
  box17606_11_gram9_run0_eq

def box17606_11_gram9 : Tree 12 := .close 8 0x90659583605285b18521956021505310
private theorem box17606_11_gram9_checked : box17606_11_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box17606_11_gram9_run (by decide +kernel)

private def box17606_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram8_right.bind (run row17606Orientation.signs 16 0x51b881958593985395609540605285b140514031852143214350425021505310))).map Grid.toRows)
private def box17606_11_gram10_run0 : Option (Grid 12) := box17606_11_gram10_run0Rows.map Grid.ofRows
private theorem box17606_11_gram10_run0_eq : (box17606_11_gram8_right.bind (run row17606Orientation.signs 16 0x51b881958593985395609540605285b140514031852143214350425021505310)) = box17606_11_gram10_run0 := by decide +kernel

private theorem box17606_11_gram10_run : box17606_11_gram8_right.bind (run row17606Orientation.signs 16 0x51b881958593985395609540605285b140514031852143214350425021505310) = box17606_11_gram10_run0 :=
  box17606_11_gram10_run0_eq

def box17606_11_gram10 : Tree 12 := .close 16 0x51b881958593985395609540605285b140514031852143214350425021505310
private theorem box17606_11_gram10_checked : box17606_11_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box17606_11_gram10_run (by decide +kernel)

def box17606_11_gram8 : Tree 12 := .split 6 0x82b194603210b15440512150 0 5 (96597973334866) box17606_11_gram9 box17606_11_gram10
private theorem box17606_11_gram8_checked : box17606_11_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box17606_11_gram8_run box17606_11_gram8_left_eq box17606_11_gram8_right_eq box17606_11_gram9_checked box17606_11_gram10_checked

def box17606_11_gram6 : Tree 12 := .split 2 0x40316052 1 5 (74273345197498) box17606_11_gram7 box17606_11_gram8
private theorem box17606_11_gram6_checked : box17606_11_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box17606_11_gram6_run box17606_11_gram6_left_eq box17606_11_gram6_right_eq box17606_11_gram7_checked box17606_11_gram8_checked

def box17606_11_gram2 : Tree 12 := .split 0 0x0 0 5 (74273345197498) box17606_11_gram3 box17606_11_gram6
private theorem box17606_11_gram2_checked : box17606_11_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_11_gram2_run box17606_11_gram2_left_eq box17606_11_gram2_right_eq box17606_11_gram3_checked box17606_11_gram6_checked

private def box17606_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram1_right.bind (run row17606Orientation.signs 15 0xb15421303210405121502130512032105021213051203210213032102150))).map Grid.toRows)
private def box17606_11_gram11_run0 : Option (Grid 12) := box17606_11_gram11_run0Rows.map Grid.ofRows
private theorem box17606_11_gram11_run0_eq : (box17606_11_gram1_right.bind (run row17606Orientation.signs 15 0xb15421303210405121502130512032105021213051203210213032102150)) = box17606_11_gram11_run0 := by decide +kernel

private theorem box17606_11_gram11_run : box17606_11_gram1_right.bind (run row17606Orientation.signs 15 0xb15421303210405121502130512032105021213051203210213032102150) = box17606_11_gram11_run0 :=
  box17606_11_gram11_run0_eq

private def box17606_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram11_run0 0 0 0 5 (82571063215561) false).map Grid.toRows)
private def box17606_11_gram11_left : Option (Grid 12) := box17606_11_gram11_leftRows.map Grid.ofRows
private theorem box17606_11_gram11_left_eq : splitChild? row17606Orientation.signs box17606_11_gram11_run0 0 0 0 5 (82571063215561) false = box17606_11_gram11_left := by decide +kernel

private def box17606_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram11_run0 0 0 0 5 (82571063215561) true).map Grid.toRows)
private def box17606_11_gram11_right : Option (Grid 12) := box17606_11_gram11_rightRows.map Grid.ofRows
private theorem box17606_11_gram11_right_eq : splitChild? row17606Orientation.signs box17606_11_gram11_run0 0 0 0 5 (82571063215561) true = box17606_11_gram11_right := by decide +kernel

private def box17606_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram11_left.bind (run row17606Orientation.signs 9 0xb054b083805140518521b321502121505120))).map Grid.toRows)
private def box17606_11_gram12_run0 : Option (Grid 12) := box17606_11_gram12_run0Rows.map Grid.ofRows
private theorem box17606_11_gram12_run0_eq : (box17606_11_gram11_left.bind (run row17606Orientation.signs 9 0xb054b083805140518521b321502121505120)) = box17606_11_gram12_run0 := by decide +kernel

private theorem box17606_11_gram12_run : box17606_11_gram11_left.bind (run row17606Orientation.signs 9 0xb054b083805140518521b321502121505120) = box17606_11_gram12_run0 :=
  box17606_11_gram12_run0_eq

def box17606_11_gram12 : Tree 12 := .close 9 0xb054b083805140518521b321502121505120
private theorem box17606_11_gram12_checked : box17606_11_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_11_gram12_run (by decide +kernel)

private def box17606_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram11_right.bind (run row17606Orientation.signs 28 0x432182b14251b1544253213051203210213053203210a395213053203210a095a375956095402130321060524051a0419460215051205310))).map Grid.toRows)
private def box17606_11_gram13_run0 : Option (Grid 12) := box17606_11_gram13_run0Rows.map Grid.ofRows
private theorem box17606_11_gram13_run0_eq : (box17606_11_gram11_right.bind (run row17606Orientation.signs 28 0x432182b14251b1544253213051203210213053203210a395213053203210a095a375956095402130321060524051a0419460215051205310)) = box17606_11_gram13_run0 := by decide +kernel

private theorem box17606_11_gram13_run : box17606_11_gram11_right.bind (run row17606Orientation.signs 28 0x432182b14251b1544253213051203210213053203210a395213053203210a095a375956095402130321060524051a0419460215051205310) = box17606_11_gram13_run0 :=
  box17606_11_gram13_run0_eq

private def box17606_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram13_run0 0 0 1 5 (143047835276913) false).map Grid.toRows)
private def box17606_11_gram13_left : Option (Grid 12) := box17606_11_gram13_leftRows.map Grid.ofRows
private theorem box17606_11_gram13_left_eq : splitChild? row17606Orientation.signs box17606_11_gram13_run0 0 0 1 5 (143047835276913) false = box17606_11_gram13_left := by decide +kernel

private def box17606_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram13_run0 0 0 1 5 (143047835276913) true).map Grid.toRows)
private def box17606_11_gram13_right : Option (Grid 12) := box17606_11_gram13_rightRows.map Grid.ofRows
private theorem box17606_11_gram13_right_eq : splitChild? row17606Orientation.signs box17606_11_gram13_run0 0 0 1 5 (143047835276913) true = box17606_11_gram13_right := by decide +kernel

private def box17606_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram13_left.bind (run row17606Orientation.signs 27 0xa154a182a872a562a65282b1a69021508130509882a7a287a087a8958095709597859085a875b15480939853a24385b1425185215310))).map Grid.toRows)
private def box17606_11_gram14_run0 : Option (Grid 12) := box17606_11_gram14_run0Rows.map Grid.ofRows
private theorem box17606_11_gram14_run0_eq : (box17606_11_gram13_left.bind (run row17606Orientation.signs 27 0xa154a182a872a562a65282b1a69021508130509882a7a287a087a8958095709597859085a875b15480939853a24385b1425185215310)) = box17606_11_gram14_run0 := by decide +kernel

private theorem box17606_11_gram14_run : box17606_11_gram13_left.bind (run row17606Orientation.signs 27 0xa154a182a872a562a65282b1a69021508130509882a7a287a087a8958095709597859085a875b15480939853a24385b1425185215310) = box17606_11_gram14_run0 :=
  box17606_11_gram14_run0_eq

def box17606_11_gram14 : Tree 12 := .close 27 0xa154a182a872a562a65282b1a69021508130509882a7a287a087a8958095709597859085a875b15480939853a24385b1425185215310
private theorem box17606_11_gram14_checked : box17606_11_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box17606_11_gram14_run (by decide +kernel)

private def box17606_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram13_right.bind (run row17606Orientation.signs 12 0x215442a321303210a287a395a85385b18521432121505310))).map Grid.toRows)
private def box17606_11_gram15_run0 : Option (Grid 12) := box17606_11_gram15_run0Rows.map Grid.ofRows
private theorem box17606_11_gram15_run0_eq : (box17606_11_gram13_right.bind (run row17606Orientation.signs 12 0x215442a321303210a287a395a85385b18521432121505310)) = box17606_11_gram15_run0 := by decide +kernel

private theorem box17606_11_gram15_run : box17606_11_gram13_right.bind (run row17606Orientation.signs 12 0x215442a321303210a287a395a85385b18521432121505310) = box17606_11_gram15_run0 :=
  box17606_11_gram15_run0_eq

def box17606_11_gram15 : Tree 12 := .close 12 0x215442a321303210a287a395a85385b18521432121505310
private theorem box17606_11_gram15_checked : box17606_11_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box17606_11_gram15_run (by decide +kernel)

def box17606_11_gram13 : Tree 12 := .split 28 0x432182b14251b1544253213051203210213053203210a395213053203210a095a375956095402130321060524051a0419460215051205310 1 5 (143047835276913) box17606_11_gram14 box17606_11_gram15
private theorem box17606_11_gram13_checked : box17606_11_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box17606_11_gram13_run box17606_11_gram13_left_eq box17606_11_gram13_right_eq box17606_11_gram14_checked box17606_11_gram15_checked

def box17606_11_gram11 : Tree 12 := .split 15 0xb15421303210405121502130512032105021213051203210213032102150 0 5 (82571063215561) box17606_11_gram12 box17606_11_gram13
private theorem box17606_11_gram11_checked : box17606_11_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_11_gram11_run box17606_11_gram11_left_eq box17606_11_gram11_right_eq box17606_11_gram12_checked box17606_11_gram13_checked

def box17606_11_gram1 : Tree 12 := .split 0 0x0 1 5 (118922601472234) box17606_11_gram2 box17606_11_gram11
theorem box17606_11_gram1_checked : box17606_11_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_11_gram1_run box17606_11_gram1_left_eq box17606_11_gram1_right_eq box17606_11_gram2_checked box17606_11_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
