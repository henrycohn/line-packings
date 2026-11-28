module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box08.Bounds

/-! # Gram checks for row 11104 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_8_gram3_run : box11104_8_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_8_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_8_gram2_left

private def box11104_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram2_left 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11104_8_gram3_left : Option (Grid 12) := box11104_8_gram3_leftRows.map Grid.ofRows
private theorem box11104_8_gram3_left_eq : splitChild? row11104Orientation.signs box11104_8_gram2_left 0 0 3 4 (62456216840595) false = box11104_8_gram3_left := by decide +kernel

private def box11104_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram2_left 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11104_8_gram3_right : Option (Grid 12) := box11104_8_gram3_rightRows.map Grid.ofRows
private theorem box11104_8_gram3_right_eq : splitChild? row11104Orientation.signs box11104_8_gram2_left 0 0 3 4 (62456216840595) true = box11104_8_gram3_right := by decide +kernel

private theorem box11104_8_gram4_run : box11104_8_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_8_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_8_gram3_left

private def box11104_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram3_left 0 0 3 6 (44871623439105) false).map Grid.toRows)
private def box11104_8_gram4_left : Option (Grid 12) := box11104_8_gram4_leftRows.map Grid.ofRows
private theorem box11104_8_gram4_left_eq : splitChild? row11104Orientation.signs box11104_8_gram3_left 0 0 3 6 (44871623439105) false = box11104_8_gram4_left := by decide +kernel

private def box11104_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram3_left 0 0 3 6 (44871623439105) true).map Grid.toRows)
private def box11104_8_gram4_right : Option (Grid 12) := box11104_8_gram4_rightRows.map Grid.ofRows
private theorem box11104_8_gram4_right_eq : splitChild? row11104Orientation.signs box11104_8_gram3_left 0 0 3 6 (44871623439105) true = box11104_8_gram4_right := by decide +kernel

private def box11104_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram4_left.bind (run row11104Orientation.signs 20 0x21303210216332102163213032102163213032102163213032102163326021407063406360326031))).map Grid.toRows)
private def box11104_8_gram5_run0 : Option (Grid 12) := box11104_8_gram5_run0Rows.map Grid.ofRows
private theorem box11104_8_gram5_run0_eq : (box11104_8_gram4_left.bind (run row11104Orientation.signs 20 0x21303210216332102163213032102163213032102163213032102163326021407063406360326031)) = box11104_8_gram5_run0 := by decide +kernel

private theorem box11104_8_gram5_run : box11104_8_gram4_left.bind (run row11104Orientation.signs 20 0x21303210216332102163213032102163213032102163213032102163326021407063406360326031) = box11104_8_gram5_run0 :=
  box11104_8_gram5_run0_eq

private def box11104_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram5_run0 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11104_8_gram5_left : Option (Grid 12) := box11104_8_gram5_leftRows.map Grid.ofRows
private theorem box11104_8_gram5_left_eq : splitChild? row11104Orientation.signs box11104_8_gram5_run0 0 0 3 4 (42343625619343) false = box11104_8_gram5_left := by decide +kernel

private def box11104_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram5_run0 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11104_8_gram5_right : Option (Grid 12) := box11104_8_gram5_rightRows.map Grid.ofRows
private theorem box11104_8_gram5_right_eq : splitChild? row11104Orientation.signs box11104_8_gram5_run0 0 0 3 4 (42343625619343) true = box11104_8_gram5_right := by decide +kernel

private def box11104_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram5_left.bind (run row11104Orientation.signs 32 0xb2a3a253b243a3b2b4a2b342a3425342b432b2717261b280324054bab4a5b5a4b2a4b1a4b584a254a154b4835463726342635163216382435143214365328490324054bab584b483b18354634263804365329031849032408193b0734263406390439341903160313210a3b7b397a394936491647163216391438143614321439341634140313210))).map Grid.toRows)
private def box11104_8_gram6_run0 : Option (Grid 12) := box11104_8_gram6_run0Rows.map Grid.ofRows
private theorem box11104_8_gram6_run0_eq : (box11104_8_gram5_left.bind (run row11104Orientation.signs 32 0xb2a3a253b243a3b2b4a2b342a3425342b432b2717261b280324054bab4a5b5a4b2a4b1a4b584a254a154b4835463726342635163216382435143214365328490324054bab584b483b18354634263804365329031849032408193b0734263406390439341903160313210a3b7b397a394936491647163216391438143614321439341634140313210)) = box11104_8_gram6_run0 := by decide +kernel

private def box11104_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram6_run0.bind (run row11104Orientation.signs 32 0xb2a3a253b243a3b2b4a2b342a3425342b432b2717261b280324054bab4a5b5a4b2a4b1a4b584a254a154b4835463726342635163216382435143214365328490324054bab584b483))).map Grid.toRows)
private def box11104_8_gram6_run32 : Option (Grid 12) := box11104_8_gram6_run32Rows.map Grid.ofRows
private theorem box11104_8_gram6_run32_eq : (box11104_8_gram6_run0.bind (run row11104Orientation.signs 32 0xb2a3a253b243a3b2b4a2b342a3425342b432b2717261b280324054bab4a5b5a4b2a4b1a4b584a254a154b4835463726342635163216382435143214365328490324054bab584b483)) = box11104_8_gram6_run32 := by decide +kernel

private def box11104_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram6_run32.bind (run row11104Orientation.signs 4 0xb2a3a253b243a3b2))).map Grid.toRows)
private def box11104_8_gram6_run64 : Option (Grid 12) := box11104_8_gram6_run64Rows.map Grid.ofRows
private theorem box11104_8_gram6_run64_eq : (box11104_8_gram6_run32.bind (run row11104Orientation.signs 4 0xb2a3a253b243a3b2)) = box11104_8_gram6_run64 := by decide +kernel

private theorem box11104_8_gram6_run : box11104_8_gram5_left.bind (run row11104Orientation.signs 68 0xb2a3a253b243a3b2b4a2b342a3425342b432b2717261b280324054bab4a5b5a4b2a4b1a4b584a254a154b4835463726342635163216382435143214365328490324054bab584b483b18354634263804365329031849032408193b0734263406390439341903160313210a3b7b397a394936491647163216391438143614321439341634140313210) = box11104_8_gram6_run64 :=
  run_from_eq row11104Orientation.signs 32 36 0xb2a3a253b243a3b2b4a2b342a3425342b432b2717261b280324054bab4a5b5a4b2a4b1a4b584a254a154b4835463726342635163216382435143214365328490324054bab584b483b18354634263804365329031849032408193b0734263406390439341903160313210a3b7b397a394936491647163216391438143614321439341634140313210 box11104_8_gram6_run0_eq (run_from_eq row11104Orientation.signs 32 4 0xb2a3a253b243a3b2b4a2b342a3425342b432b2717261b280324054bab4a5b5a4b2a4b1a4b584a254a154b4835463726342635163216382435143214365328490324054bab584b483 box11104_8_gram6_run32_eq (box11104_8_gram6_run64_eq))

def box11104_8_gram6 : Tree 12 := .close 68 0xb2a3a253b243a3b2b4a2b342a3425342b432b2717261b280324054bab4a5b5a4b2a4b1a4b584a254a154b4835463726342635163216382435143214365328490324054bab584b483b18354634263804365329031849032408193b0734263406390439341903160313210a3b7b397a394936491647163216391438143614321439341634140313210
private theorem box11104_8_gram6_checked : box11104_8_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box11104_8_gram6_run (by decide +kernel)

private def box11104_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram5_right.bind (run row11104Orientation.signs 16 0xa253a243a3b7a764a3644263a653653232407430a3b7b39793644263a3414031))).map Grid.toRows)
private def box11104_8_gram7_run0 : Option (Grid 12) := box11104_8_gram7_run0Rows.map Grid.ofRows
private theorem box11104_8_gram7_run0_eq : (box11104_8_gram5_right.bind (run row11104Orientation.signs 16 0xa253a243a3b7a764a3644263a653653232407430a3b7b39793644263a3414031)) = box11104_8_gram7_run0 := by decide +kernel

private theorem box11104_8_gram7_run : box11104_8_gram5_right.bind (run row11104Orientation.signs 16 0xa253a243a3b7a764a3644263a653653232407430a3b7b39793644263a3414031) = box11104_8_gram7_run0 :=
  box11104_8_gram7_run0_eq

def box11104_8_gram7 : Tree 12 := .close 16 0xa253a243a3b7a764a3644263a653653232407430a3b7b39793644263a3414031
private theorem box11104_8_gram7_checked : box11104_8_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram7_run (by decide +kernel)

def box11104_8_gram5 : Tree 12 := .split 20 0x21303210216332102163213032102163213032102163213032102163326021407063406360326031 3 4 (42343625619343) box11104_8_gram6 box11104_8_gram7
private theorem box11104_8_gram5_checked : box11104_8_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram5_run box11104_8_gram5_left_eq box11104_8_gram5_right_eq box11104_8_gram6_checked box11104_8_gram7_checked

private theorem box11104_8_gram8_run : box11104_8_gram4_right.bind (run row11104Orientation.signs 0 0x0) = box11104_8_gram4_right :=
  run_from_zero row11104Orientation.signs 0 box11104_8_gram4_right

private def box11104_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram4_right 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11104_8_gram8_left : Option (Grid 12) := box11104_8_gram8_leftRows.map Grid.ofRows
private theorem box11104_8_gram8_left_eq : splitChild? row11104Orientation.signs box11104_8_gram4_right 0 0 3 4 (42343625619343) false = box11104_8_gram8_left := by decide +kernel

private def box11104_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram4_right 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11104_8_gram8_right : Option (Grid 12) := box11104_8_gram8_rightRows.map Grid.ofRows
private theorem box11104_8_gram8_right_eq : splitChild? row11104Orientation.signs box11104_8_gram4_right 0 0 3 4 (42343625619343) true = box11104_8_gram8_right := by decide +kernel

private def box11104_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram8_left.bind (run row11104Orientation.signs 4 0x65436143a3414031))).map Grid.toRows)
private def box11104_8_gram9_run0 : Option (Grid 12) := box11104_8_gram9_run0Rows.map Grid.ofRows
private theorem box11104_8_gram9_run0_eq : (box11104_8_gram8_left.bind (run row11104Orientation.signs 4 0x65436143a3414031)) = box11104_8_gram9_run0 := by decide +kernel

private theorem box11104_8_gram9_run : box11104_8_gram8_left.bind (run row11104Orientation.signs 4 0x65436143a3414031) = box11104_8_gram9_run0 :=
  box11104_8_gram9_run0_eq

private def box11104_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram9_run0 0 0 3 6 (56191917959612) false).map Grid.toRows)
private def box11104_8_gram9_left : Option (Grid 12) := box11104_8_gram9_leftRows.map Grid.ofRows
private theorem box11104_8_gram9_left_eq : splitChild? row11104Orientation.signs box11104_8_gram9_run0 0 0 3 6 (56191917959612) false = box11104_8_gram9_left := by decide +kernel

private def box11104_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram9_run0 0 0 3 6 (56191917959612) true).map Grid.toRows)
private def box11104_8_gram9_right : Option (Grid 12) := box11104_8_gram9_rightRows.map Grid.ofRows
private theorem box11104_8_gram9_right_eq : splitChild? row11104Orientation.signs box11104_8_gram9_run0 0 0 3 6 (56191917959612) true = box11104_8_gram9_right := by decide +kernel

private def box11104_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram9_left.bind (run row11104Orientation.signs 32 0x325454a3a3425432a3613240a37642a5a25454a35463a643a24365323240a7b9a376a674976474634263743232407263426332404263406360313240a3949364406361436031))).map Grid.toRows)
private def box11104_8_gram10_run0 : Option (Grid 12) := box11104_8_gram10_run0Rows.map Grid.ofRows
private theorem box11104_8_gram10_run0_eq : (box11104_8_gram9_left.bind (run row11104Orientation.signs 32 0x325454a3a3425432a3613240a37642a5a25454a35463a643a24365323240a7b9a376a674976474634263743232407263426332404263406360313240a3949364406361436031)) = box11104_8_gram10_run0 := by decide +kernel

private def box11104_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram10_run0.bind (run row11104Orientation.signs 3 0x325454a3a342))).map Grid.toRows)
private def box11104_8_gram10_run32 : Option (Grid 12) := box11104_8_gram10_run32Rows.map Grid.ofRows
private theorem box11104_8_gram10_run32_eq : (box11104_8_gram10_run0.bind (run row11104Orientation.signs 3 0x325454a3a342)) = box11104_8_gram10_run32 := by decide +kernel

private theorem box11104_8_gram10_run : box11104_8_gram9_left.bind (run row11104Orientation.signs 35 0x325454a3a3425432a3613240a37642a5a25454a35463a643a24365323240a7b9a376a674976474634263743232407263426332404263406360313240a3949364406361436031) = box11104_8_gram10_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0x325454a3a3425432a3613240a37642a5a25454a35463a643a24365323240a7b9a376a674976474634263743232407263426332404263406360313240a3949364406361436031 box11104_8_gram10_run0_eq (box11104_8_gram10_run32_eq)

def box11104_8_gram10 : Tree 12 := .close 35 0x325454a3a3425432a3613240a37642a5a25454a35463a643a24365323240a7b9a376a674976474634263743232407263426332404263406360313240a3949364406361436031
private theorem box11104_8_gram10_checked : box11104_8_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box11104_8_gram10_run (by decide +kernel)

private def box11104_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram9_right.bind (run row11104Orientation.signs 24 0x42a5a24342a5a365a643a243a376a643a37654634263a64365323260a376a67474636031743070634063614360436031))).map Grid.toRows)
private def box11104_8_gram11_run0 : Option (Grid 12) := box11104_8_gram11_run0Rows.map Grid.ofRows
private theorem box11104_8_gram11_run0_eq : (box11104_8_gram9_right.bind (run row11104Orientation.signs 24 0x42a5a24342a5a365a643a243a376a643a37654634263a64365323260a376a67474636031743070634063614360436031)) = box11104_8_gram11_run0 := by decide +kernel

private theorem box11104_8_gram11_run : box11104_8_gram9_right.bind (run row11104Orientation.signs 24 0x42a5a24342a5a365a643a243a376a643a37654634263a64365323260a376a67474636031743070634063614360436031) = box11104_8_gram11_run0 :=
  box11104_8_gram11_run0_eq

def box11104_8_gram11 : Tree 12 := .close 24 0x42a5a24342a5a365a643a243a376a643a37654634263a64365323260a376a67474636031743070634063614360436031
private theorem box11104_8_gram11_checked : box11104_8_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram11_run (by decide +kernel)

def box11104_8_gram9 : Tree 12 := .split 4 0x65436143a3414031 3 6 (56191917959612) box11104_8_gram10 box11104_8_gram11
private theorem box11104_8_gram9_checked : box11104_8_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram9_run box11104_8_gram9_left_eq box11104_8_gram9_right_eq box11104_8_gram10_checked box11104_8_gram11_checked

private def box11104_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram8_right.bind (run row11104Orientation.signs 21 0xa764a65454a3a653a376a674a764a36474635463a653653232407430a3b7b397936470636043a3414031))).map Grid.toRows)
private def box11104_8_gram12_run0 : Option (Grid 12) := box11104_8_gram12_run0Rows.map Grid.ofRows
private theorem box11104_8_gram12_run0_eq : (box11104_8_gram8_right.bind (run row11104Orientation.signs 21 0xa764a65454a3a653a376a674a764a36474635463a653653232407430a3b7b397936470636043a3414031)) = box11104_8_gram12_run0 := by decide +kernel

private theorem box11104_8_gram12_run : box11104_8_gram8_right.bind (run row11104Orientation.signs 21 0xa764a65454a3a653a376a674a764a36474635463a653653232407430a3b7b397936470636043a3414031) = box11104_8_gram12_run0 :=
  box11104_8_gram12_run0_eq

def box11104_8_gram12 : Tree 12 := .close 21 0xa764a65454a3a653a376a674a764a36474635463a653653232407430a3b7b397936470636043a3414031
private theorem box11104_8_gram12_checked : box11104_8_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram12_run (by decide +kernel)

def box11104_8_gram8 : Tree 12 := .split 0 0x0 3 4 (42343625619343) box11104_8_gram9 box11104_8_gram12
private theorem box11104_8_gram8_checked : box11104_8_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_8_gram8_run box11104_8_gram8_left_eq box11104_8_gram8_right_eq box11104_8_gram9_checked box11104_8_gram12_checked

def box11104_8_gram4 : Tree 12 := .split 0 0x0 3 6 (44871623439105) box11104_8_gram5 box11104_8_gram8
private theorem box11104_8_gram4_checked : box11104_8_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram4_run box11104_8_gram4_left_eq box11104_8_gram4_right_eq box11104_8_gram5_checked box11104_8_gram8_checked

private def box11104_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram3_right.bind (run row11104Orientation.signs 7 0x7562653232409364a342a3414031))).map Grid.toRows)
private def box11104_8_gram13_run0 : Option (Grid 12) := box11104_8_gram13_run0Rows.map Grid.ofRows
private theorem box11104_8_gram13_run0_eq : (box11104_8_gram3_right.bind (run row11104Orientation.signs 7 0x7562653232409364a342a3414031)) = box11104_8_gram13_run0 := by decide +kernel

private theorem box11104_8_gram13_run : box11104_8_gram3_right.bind (run row11104Orientation.signs 7 0x7562653232409364a342a3414031) = box11104_8_gram13_run0 :=
  box11104_8_gram13_run0_eq

private def box11104_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram13_run0 0 0 3 6 (44871623439105) false).map Grid.toRows)
private def box11104_8_gram13_left : Option (Grid 12) := box11104_8_gram13_leftRows.map Grid.ofRows
private theorem box11104_8_gram13_left_eq : splitChild? row11104Orientation.signs box11104_8_gram13_run0 0 0 3 6 (44871623439105) false = box11104_8_gram13_left := by decide +kernel

private def box11104_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram13_run0 0 0 3 6 (44871623439105) true).map Grid.toRows)
private def box11104_8_gram13_right : Option (Grid 12) := box11104_8_gram13_rightRows.map Grid.ofRows
private theorem box11104_8_gram13_right_eq : splitChild? row11104Orientation.signs box11104_8_gram13_run0 0 0 3 6 (44871623439105) true = box11104_8_gram13_right := by decide +kernel

private def box11104_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram13_left.bind (run row11104Orientation.signs 7 0xa3b7b397a26593647063a6536031))).map Grid.toRows)
private def box11104_8_gram14_run0 : Option (Grid 12) := box11104_8_gram14_run0Rows.map Grid.ofRows
private theorem box11104_8_gram14_run0_eq : (box11104_8_gram13_left.bind (run row11104Orientation.signs 7 0xa3b7b397a26593647063a6536031)) = box11104_8_gram14_run0 := by decide +kernel

private theorem box11104_8_gram14_run : box11104_8_gram13_left.bind (run row11104Orientation.signs 7 0xa3b7b397a26593647063a6536031) = box11104_8_gram14_run0 :=
  box11104_8_gram14_run0_eq

private def box11104_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram14_run0 0 0 3 4 (82568808061846) false).map Grid.toRows)
private def box11104_8_gram14_left : Option (Grid 12) := box11104_8_gram14_leftRows.map Grid.ofRows
private theorem box11104_8_gram14_left_eq : splitChild? row11104Orientation.signs box11104_8_gram14_run0 0 0 3 4 (82568808061846) false = box11104_8_gram14_left := by decide +kernel

private def box11104_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram14_run0 0 0 3 4 (82568808061846) true).map Grid.toRows)
private def box11104_8_gram14_right : Option (Grid 12) := box11104_8_gram14_rightRows.map Grid.ofRows
private theorem box11104_8_gram14_right_eq : splitChild? row11104Orientation.signs box11104_8_gram14_run0 0 0 3 4 (82568808061846) true = box11104_8_gram14_right := by decide +kernel

private def box11104_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram14_left.bind (run row11104Orientation.signs 31 0xa352a342a2403240a3b7a097a964a7644263a653a2539043a342a042653232407430a3b7b397a6749364746342637063a2536043a3419041403132407430))).map Grid.toRows)
private def box11104_8_gram15_run0 : Option (Grid 12) := box11104_8_gram15_run0Rows.map Grid.ofRows
private theorem box11104_8_gram15_run0_eq : (box11104_8_gram14_left.bind (run row11104Orientation.signs 31 0xa352a342a2403240a3b7a097a964a7644263a653a2539043a342a042653232407430a3b7b397a6749364746342637063a2536043a3419041403132407430)) = box11104_8_gram15_run0 := by decide +kernel

private theorem box11104_8_gram15_run : box11104_8_gram14_left.bind (run row11104Orientation.signs 31 0xa352a342a2403240a3b7a097a964a7644263a653a2539043a342a042653232407430a3b7b397a6749364746342637063a2536043a3419041403132407430) = box11104_8_gram15_run0 :=
  box11104_8_gram15_run0_eq

def box11104_8_gram15 : Tree 12 := .close 31 0xa352a342a2403240a3b7a097a964a7644263a653a2539043a342a042653232407430a3b7b397a6749364746342637063a2536043a3419041403132407430
private theorem box11104_8_gram15_checked : box11104_8_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box11104_8_gram15_run (by decide +kernel)

private def box11104_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram14_right.bind (run row11104Orientation.signs 29 0xa073a352a342a042a240a7b9a097a964a764a653a2539043a342a042a6326532a34032407430a0979364a2539043a342a042a341904140313240))).map Grid.toRows)
private def box11104_8_gram16_run0 : Option (Grid 12) := box11104_8_gram16_run0Rows.map Grid.ofRows
private theorem box11104_8_gram16_run0_eq : (box11104_8_gram14_right.bind (run row11104Orientation.signs 29 0xa073a352a342a042a240a7b9a097a964a764a653a2539043a342a042a6326532a34032407430a0979364a2539043a342a042a341904140313240)) = box11104_8_gram16_run0 := by decide +kernel

private theorem box11104_8_gram16_run : box11104_8_gram14_right.bind (run row11104Orientation.signs 29 0xa073a352a342a042a240a7b9a097a964a764a653a2539043a342a042a6326532a34032407430a0979364a2539043a342a042a341904140313240) = box11104_8_gram16_run0 :=
  box11104_8_gram16_run0_eq

def box11104_8_gram16 : Tree 12 := .close 29 0xa073a352a342a042a240a7b9a097a964a764a653a2539043a342a042a6326532a34032407430a0979364a2539043a342a042a341904140313240
private theorem box11104_8_gram16_checked : box11104_8_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram16_run (by decide +kernel)

def box11104_8_gram14 : Tree 12 := .split 7 0xa3b7b397a26593647063a6536031 3 4 (82568808061846) box11104_8_gram15 box11104_8_gram16
private theorem box11104_8_gram14_checked : box11104_8_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram14_run box11104_8_gram14_left_eq box11104_8_gram14_right_eq box11104_8_gram15_checked box11104_8_gram16_checked

private def box11104_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram13_right.bind (run row11104Orientation.signs 8 0xa2537561a2655163a653924393626532))).map Grid.toRows)
private def box11104_8_gram17_run0 : Option (Grid 12) := box11104_8_gram17_run0Rows.map Grid.ofRows
private theorem box11104_8_gram17_run0_eq : (box11104_8_gram13_right.bind (run row11104Orientation.signs 8 0xa2537561a2655163a653924393626532)) = box11104_8_gram17_run0 := by decide +kernel

private theorem box11104_8_gram17_run : box11104_8_gram13_right.bind (run row11104Orientation.signs 8 0xa2537561a2655163a653924393626532) = box11104_8_gram17_run0 :=
  box11104_8_gram17_run0_eq

private def box11104_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram17_run0 0 0 3 4 (82568808061846) false).map Grid.toRows)
private def box11104_8_gram17_left : Option (Grid 12) := box11104_8_gram17_leftRows.map Grid.ofRows
private theorem box11104_8_gram17_left_eq : splitChild? row11104Orientation.signs box11104_8_gram17_run0 0 0 3 4 (82568808061846) false = box11104_8_gram17_left := by decide +kernel

private def box11104_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram17_run0 0 0 3 4 (82568808061846) true).map Grid.toRows)
private def box11104_8_gram17_right : Option (Grid 12) := box11104_8_gram17_rightRows.map Grid.ofRows
private theorem box11104_8_gram17_right_eq : splitChild? row11104Orientation.signs box11104_8_gram17_run0 0 0 3 4 (82568808061846) true = box11104_8_gram17_right := by decide +kernel

private def box11104_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram17_left.bind (run row11104Orientation.signs 27 0x437674a5637575a4a76454a375637463a653a34265325432a34032407430a09742637063a253904360439362a342a042904140313240))).map Grid.toRows)
private def box11104_8_gram18_run0 : Option (Grid 12) := box11104_8_gram18_run0Rows.map Grid.ofRows
private theorem box11104_8_gram18_run0_eq : (box11104_8_gram17_left.bind (run row11104Orientation.signs 27 0x437674a5637575a4a76454a375637463a653a34265325432a34032407430a09742637063a253904360439362a342a042904140313240)) = box11104_8_gram18_run0 := by decide +kernel

private theorem box11104_8_gram18_run : box11104_8_gram17_left.bind (run row11104Orientation.signs 27 0x437674a5637575a4a76454a375637463a653a34265325432a34032407430a09742637063a253904360439362a342a042904140313240) = box11104_8_gram18_run0 :=
  box11104_8_gram18_run0_eq

def box11104_8_gram18 : Tree 12 := .close 27 0x437674a5637575a4a76454a375637463a653a34265325432a34032407430a09742637063a253904360439362a342a042904140313240
private theorem box11104_8_gram18_checked : box11104_8_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box11104_8_gram18_run (by decide +kernel)

private def box11104_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram17_right.bind (run row11104Orientation.signs 30 0xa372a3423240a7b972a9a96472634263a653a253a342a6326532a340a2403240a09742637063a253904360439062a342a0426032a341904140313240))).map Grid.toRows)
private def box11104_8_gram19_run0 : Option (Grid 12) := box11104_8_gram19_run0Rows.map Grid.ofRows
private theorem box11104_8_gram19_run0_eq : (box11104_8_gram17_right.bind (run row11104Orientation.signs 30 0xa372a3423240a7b972a9a96472634263a653a253a342a6326532a340a2403240a09742637063a253904360439062a342a0426032a341904140313240)) = box11104_8_gram19_run0 := by decide +kernel

private theorem box11104_8_gram19_run : box11104_8_gram17_right.bind (run row11104Orientation.signs 30 0xa372a3423240a7b972a9a96472634263a653a253a342a6326532a340a2403240a09742637063a253904360439062a342a0426032a341904140313240) = box11104_8_gram19_run0 :=
  box11104_8_gram19_run0_eq

def box11104_8_gram19 : Tree 12 := .close 30 0xa372a3423240a7b972a9a96472634263a653a253a342a6326532a340a2403240a09742637063a253904360439062a342a0426032a341904140313240
private theorem box11104_8_gram19_checked : box11104_8_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box11104_8_gram19_run (by decide +kernel)

def box11104_8_gram17 : Tree 12 := .split 8 0xa2537561a2655163a653924393626532 3 4 (82568808061846) box11104_8_gram18 box11104_8_gram19
private theorem box11104_8_gram17_checked : box11104_8_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box11104_8_gram17_run box11104_8_gram17_left_eq box11104_8_gram17_right_eq box11104_8_gram18_checked box11104_8_gram19_checked

def box11104_8_gram13 : Tree 12 := .split 7 0x7562653232409364a342a3414031 3 6 (44871623439105) box11104_8_gram14 box11104_8_gram17
private theorem box11104_8_gram13_checked : box11104_8_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11104_8_gram13_run box11104_8_gram13_left_eq box11104_8_gram13_right_eq box11104_8_gram14_checked box11104_8_gram17_checked

def box11104_8_gram3 : Tree 12 := .split 0 0x0 3 4 (62456216840595) box11104_8_gram4 box11104_8_gram13
theorem box11104_8_gram3_checked : box11104_8_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_8_gram3_run box11104_8_gram3_left_eq box11104_8_gram3_right_eq box11104_8_gram4_checked box11104_8_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
