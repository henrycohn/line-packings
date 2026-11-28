module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box19567_12_start : Option (Grid 12) := box19567_12_startRows.map Grid.ofRows
private theorem box19567_12_start_eq : (some (angleStart row19567Pattern row19567Cuts (208221114021707, 208590549928640))) = box19567_12_start := by decide +kernel

private def box19567_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_start.bind (run row19567Orientation.signs 11 0x2130321091a4a174215387b1ba716351325121303210))).map Grid.toRows)
private def box19567_12_gram0_run0 : Option (Grid 12) := box19567_12_gram0_run0Rows.map Grid.ofRows
private theorem box19567_12_gram0_run0_eq : (box19567_12_start.bind (run row19567Orientation.signs 11 0x2130321091a4a174215387b1ba716351325121303210)) = box19567_12_gram0_run0 := by decide +kernel

private theorem box19567_12_gram0_run : box19567_12_start.bind (run row19567Orientation.signs 11 0x2130321091a4a174215387b1ba716351325121303210) = box19567_12_gram0_run0 :=
  box19567_12_gram0_run0_eq

private def box19567_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram0_run0 0 0 3 9 (117589355706549) false).map Grid.toRows)
private def box19567_12_gram0_left : Option (Grid 12) := box19567_12_gram0_leftRows.map Grid.ofRows
private theorem box19567_12_gram0_left_eq : splitChild? row19567Orientation.signs box19567_12_gram0_run0 0 0 3 9 (117589355706549) false = box19567_12_gram0_left := by decide +kernel

private def box19567_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram0_run0 0 0 3 9 (117589355706549) true).map Grid.toRows)
private def box19567_12_gram0_right : Option (Grid 12) := box19567_12_gram0_rightRows.map Grid.ofRows
private theorem box19567_12_gram0_right_eq : splitChild? row19567Orientation.signs box19567_12_gram0_run0 0 0 3 9 (117589355706549) true = box19567_12_gram0_right := by decide +kernel

private def box19567_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram0_left.bind (run row19567Orientation.signs 5 0x321043a9215321303210))).map Grid.toRows)
private def box19567_12_gram1_run0 : Option (Grid 12) := box19567_12_gram1_run0Rows.map Grid.ofRows
private theorem box19567_12_gram1_run0_eq : (box19567_12_gram0_left.bind (run row19567Orientation.signs 5 0x321043a9215321303210)) = box19567_12_gram1_run0 := by decide +kernel

private theorem box19567_12_gram1_run : box19567_12_gram0_left.bind (run row19567Orientation.signs 5 0x321043a9215321303210) = box19567_12_gram1_run0 :=
  box19567_12_gram1_run0_eq

private def box19567_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram1_run0 0 0 3 4 (100010732100952) false).map Grid.toRows)
private def box19567_12_gram1_left : Option (Grid 12) := box19567_12_gram1_leftRows.map Grid.ofRows
private theorem box19567_12_gram1_left_eq : splitChild? row19567Orientation.signs box19567_12_gram1_run0 0 0 3 4 (100010732100952) false = box19567_12_gram1_left := by decide +kernel

private def box19567_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram1_run0 0 0 3 4 (100010732100952) true).map Grid.toRows)
private def box19567_12_gram1_right : Option (Grid 12) := box19567_12_gram1_rightRows.map Grid.ofRows
private theorem box19567_12_gram1_right_eq : splitChild? row19567Orientation.signs box19567_12_gram1_run0 0 0 3 4 (100010732100952) true = box19567_12_gram1_right := by decide +kernel

private def box19567_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram1_left.bind (run row19567Orientation.signs 12 0x924332102153213032102153502121303210215353616394))).map Grid.toRows)
private def box19567_12_gram2_run0 : Option (Grid 12) := box19567_12_gram2_run0Rows.map Grid.ofRows
private theorem box19567_12_gram2_run0_eq : (box19567_12_gram1_left.bind (run row19567Orientation.signs 12 0x924332102153213032102153502121303210215353616394)) = box19567_12_gram2_run0 := by decide +kernel

private theorem box19567_12_gram2_run : box19567_12_gram1_left.bind (run row19567Orientation.signs 12 0x924332102153213032102153502121303210215353616394) = box19567_12_gram2_run0 :=
  box19567_12_gram2_run0_eq

private def box19567_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram2_run0 0 0 3 9 (72088758595503) false).map Grid.toRows)
private def box19567_12_gram2_left : Option (Grid 12) := box19567_12_gram2_leftRows.map Grid.ofRows
private theorem box19567_12_gram2_left_eq : splitChild? row19567Orientation.signs box19567_12_gram2_run0 0 0 3 9 (72088758595503) false = box19567_12_gram2_left := by decide +kernel

private def box19567_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram2_run0 0 0 3 9 (72088758595503) true).map Grid.toRows)
private def box19567_12_gram2_right : Option (Grid 12) := box19567_12_gram2_rightRows.map Grid.ofRows
private theorem box19567_12_gram2_right_eq : splitChild? row19567Orientation.signs box19567_12_gram2_run0 0 0 3 9 (72088758595503) true = box19567_12_gram2_right := by decide +kernel

private def box19567_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531))).map Grid.toRows)
private def box19567_12_gram3_run0 : Option (Grid 12) := box19567_12_gram3_run0Rows.map Grid.ofRows
private theorem box19567_12_gram3_run0_eq : (box19567_12_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531)) = box19567_12_gram3_run0 := by decide +kernel

private theorem box19567_12_gram3_run : box19567_12_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531) = box19567_12_gram3_run0 :=
  box19567_12_gram3_run0_eq

def box19567_12_gram3 : Tree 12 := .close 6 0x659395639562953265329531
private theorem box19567_12_gram3_checked : box19567_12_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box19567_12_gram3_run (by decide +kernel)

private def box19567_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram2_right.bind (run row19567Orientation.signs 11 0x54969562924365323210215353612130321063942153))).map Grid.toRows)
private def box19567_12_gram4_run0 : Option (Grid 12) := box19567_12_gram4_run0Rows.map Grid.ofRows
private theorem box19567_12_gram4_run0_eq : (box19567_12_gram2_right.bind (run row19567Orientation.signs 11 0x54969562924365323210215353612130321063942153)) = box19567_12_gram4_run0 := by decide +kernel

private theorem box19567_12_gram4_run : box19567_12_gram2_right.bind (run row19567Orientation.signs 11 0x54969562924365323210215353612130321063942153) = box19567_12_gram4_run0 :=
  box19567_12_gram4_run0_eq

private def box19567_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram4_run0 0 0 3 4 (65331674803360) false).map Grid.toRows)
private def box19567_12_gram4_left : Option (Grid 12) := box19567_12_gram4_leftRows.map Grid.ofRows
private theorem box19567_12_gram4_left_eq : splitChild? row19567Orientation.signs box19567_12_gram4_run0 0 0 3 4 (65331674803360) false = box19567_12_gram4_left := by decide +kernel

private def box19567_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram4_run0 0 0 3 4 (65331674803360) true).map Grid.toRows)
private def box19567_12_gram4_right : Option (Grid 12) := box19567_12_gram4_rightRows.map Grid.ofRows
private theorem box19567_12_gram4_right_eq : splitChild? row19567Orientation.signs box19567_12_gram4_run0 0 0 3 4 (65331674803360) true = box19567_12_gram4_right := by decide +kernel

private def box19567_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram4_left.bind (run row19567Orientation.signs 9 0x316461535362653253613240639440515431))).map Grid.toRows)
private def box19567_12_gram5_run0 : Option (Grid 12) := box19567_12_gram5_run0Rows.map Grid.ofRows
private theorem box19567_12_gram5_run0_eq : (box19567_12_gram4_left.bind (run row19567Orientation.signs 9 0x316461535362653253613240639440515431)) = box19567_12_gram5_run0 := by decide +kernel

private theorem box19567_12_gram5_run : box19567_12_gram4_left.bind (run row19567Orientation.signs 9 0x316461535362653253613240639440515431) = box19567_12_gram5_run0 :=
  box19567_12_gram5_run0_eq

def box19567_12_gram5 : Tree 12 := .close 9 0x316461535362653253613240639440515431
private theorem box19567_12_gram5_checked : box19567_12_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box19567_12_gram5_run (by decide +kernel)

private def box19567_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram4_right.bind (run row19567Orientation.signs 6 0x615353625361324063944031))).map Grid.toRows)
private def box19567_12_gram6_run0 : Option (Grid 12) := box19567_12_gram6_run0Rows.map Grid.ofRows
private theorem box19567_12_gram6_run0_eq : (box19567_12_gram4_right.bind (run row19567Orientation.signs 6 0x615353625361324063944031)) = box19567_12_gram6_run0 := by decide +kernel

private theorem box19567_12_gram6_run : box19567_12_gram4_right.bind (run row19567Orientation.signs 6 0x615353625361324063944031) = box19567_12_gram6_run0 :=
  box19567_12_gram6_run0_eq

def box19567_12_gram6 : Tree 12 := .close 6 0x615353625361324063944031
private theorem box19567_12_gram6_checked : box19567_12_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box19567_12_gram6_run (by decide +kernel)

def box19567_12_gram4 : Tree 12 := .split 11 0x54969562924365323210215353612130321063942153 3 4 (65331674803360) box19567_12_gram5 box19567_12_gram6
private theorem box19567_12_gram4_checked : box19567_12_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box19567_12_gram4_run box19567_12_gram4_left_eq box19567_12_gram4_right_eq box19567_12_gram5_checked box19567_12_gram6_checked

def box19567_12_gram2 : Tree 12 := .split 12 0x924332102153213032102153502121303210215353616394 3 9 (72088758595503) box19567_12_gram3 box19567_12_gram4
private theorem box19567_12_gram2_checked : box19567_12_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box19567_12_gram2_run box19567_12_gram2_left_eq box19567_12_gram2_right_eq box19567_12_gram3_checked box19567_12_gram4_checked

private def box19567_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram1_right.bind (run row19567Orientation.signs 11 0x312032a9a29692a3a2632153536163a9a39463949341))).map Grid.toRows)
private def box19567_12_gram7_run0 : Option (Grid 12) := box19567_12_gram7_run0Rows.map Grid.ofRows
private theorem box19567_12_gram7_run0_eq : (box19567_12_gram1_right.bind (run row19567Orientation.signs 11 0x312032a9a29692a3a2632153536163a9a39463949341)) = box19567_12_gram7_run0 := by decide +kernel

private theorem box19567_12_gram7_run : box19567_12_gram1_right.bind (run row19567Orientation.signs 11 0x312032a9a29692a3a2632153536163a9a39463949341) = box19567_12_gram7_run0 :=
  box19567_12_gram7_run0_eq

def box19567_12_gram7 : Tree 12 := .close 11 0x312032a9a29692a3a2632153536163a9a39463949341
private theorem box19567_12_gram7_checked : box19567_12_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_12_gram7_run (by decide +kernel)

def box19567_12_gram1 : Tree 12 := .split 5 0x321043a9215321303210 3 4 (100010732100952) box19567_12_gram2 box19567_12_gram7
private theorem box19567_12_gram1_checked : box19567_12_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_12_gram1_run box19567_12_gram1_left_eq box19567_12_gram1_right_eq box19567_12_gram2_checked box19567_12_gram7_checked

private def box19567_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram0_right.bind (run row19567Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19567_12_gram8_run0 : Option (Grid 12) := box19567_12_gram8_run0Rows.map Grid.ofRows
private theorem box19567_12_gram8_run0_eq : (box19567_12_gram0_right.bind (run row19567Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box19567_12_gram8_run0 := by decide +kernel

private theorem box19567_12_gram8_run : box19567_12_gram0_right.bind (run row19567Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box19567_12_gram8_run0 :=
  box19567_12_gram8_run0_eq

private def box19567_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram8_run0 0 0 3 4 (117166467163331) false).map Grid.toRows)
private def box19567_12_gram8_left : Option (Grid 12) := box19567_12_gram8_leftRows.map Grid.ofRows
private theorem box19567_12_gram8_left_eq : splitChild? row19567Orientation.signs box19567_12_gram8_run0 0 0 3 4 (117166467163331) false = box19567_12_gram8_left := by decide +kernel

private def box19567_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram8_run0 0 0 3 4 (117166467163331) true).map Grid.toRows)
private def box19567_12_gram8_right : Option (Grid 12) := box19567_12_gram8_rightRows.map Grid.ofRows
private theorem box19567_12_gram8_right_eq : splitChild? row19567Orientation.signs box19567_12_gram8_run0 0 0 3 4 (117166467163331) true = box19567_12_gram8_right := by decide +kernel

private theorem box19567_12_gram9_run : box19567_12_gram8_left.bind (run row19567Orientation.signs 0 0x0) = box19567_12_gram8_left :=
  run_from_zero row19567Orientation.signs 0 box19567_12_gram8_left

private def box19567_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram8_left 0 0 3 9 (163089952817594) false).map Grid.toRows)
private def box19567_12_gram9_left : Option (Grid 12) := box19567_12_gram9_leftRows.map Grid.ofRows
private theorem box19567_12_gram9_left_eq : splitChild? row19567Orientation.signs box19567_12_gram8_left 0 0 3 9 (163089952817594) false = box19567_12_gram9_left := by decide +kernel

private def box19567_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram8_left 0 0 3 9 (163089952817594) true).map Grid.toRows)
private def box19567_12_gram9_right : Option (Grid 12) := box19567_12_gram9_rightRows.map Grid.ofRows
private theorem box19567_12_gram9_right_eq : splitChild? row19567Orientation.signs box19567_12_gram8_left 0 0 3 9 (163089952817594) true = box19567_12_gram9_right := by decide +kernel

private def box19567_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram9_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_12_gram10_run0 : Option (Grid 12) := box19567_12_gram10_run0Rows.map Grid.ofRows
private theorem box19567_12_gram10_run0_eq : (box19567_12_gram9_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_12_gram10_run0 := by decide +kernel

private theorem box19567_12_gram10_run : box19567_12_gram9_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_12_gram10_run0 :=
  box19567_12_gram10_run0_eq

private def box19567_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram10_run0 0 0 3 4 (73909542334549) false).map Grid.toRows)
private def box19567_12_gram10_left : Option (Grid 12) := box19567_12_gram10_leftRows.map Grid.ofRows
private theorem box19567_12_gram10_left_eq : splitChild? row19567Orientation.signs box19567_12_gram10_run0 0 0 3 4 (73909542334549) false = box19567_12_gram10_left := by decide +kernel

private def box19567_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram10_run0 0 0 3 4 (73909542334549) true).map Grid.toRows)
private def box19567_12_gram10_right : Option (Grid 12) := box19567_12_gram10_rightRows.map Grid.ofRows
private theorem box19567_12_gram10_right_eq : splitChild? row19567Orientation.signs box19567_12_gram10_run0 0 0 3 4 (73909542334549) true = box19567_12_gram10_right := by decide +kernel

private def box19567_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram10_left.bind (run row19567Orientation.signs 9 0x4051a041a294a19492439143814354325431))).map Grid.toRows)
private def box19567_12_gram11_run0 : Option (Grid 12) := box19567_12_gram11_run0Rows.map Grid.ofRows
private theorem box19567_12_gram11_run0_eq : (box19567_12_gram10_left.bind (run row19567Orientation.signs 9 0x4051a041a294a19492439143814354325431)) = box19567_12_gram11_run0 := by decide +kernel

private theorem box19567_12_gram11_run : box19567_12_gram10_left.bind (run row19567Orientation.signs 9 0x4051a041a294a19492439143814354325431) = box19567_12_gram11_run0 :=
  box19567_12_gram11_run0_eq

private def box19567_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram11_run0 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box19567_12_gram11_left : Option (Grid 12) := box19567_12_gram11_leftRows.map Grid.ofRows
private theorem box19567_12_gram11_left_eq : splitChild? row19567Orientation.signs box19567_12_gram11_run0 0 0 3 9 (140339654262071) false = box19567_12_gram11_left := by decide +kernel

private def box19567_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram11_run0 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box19567_12_gram11_right : Option (Grid 12) := box19567_12_gram11_rightRows.map Grid.ofRows
private theorem box19567_12_gram11_right_eq : splitChild? row19567Orientation.signs box19567_12_gram11_run0 0 0 3 9 (140339654262071) true = box19567_12_gram11_right := by decide +kernel

private def box19567_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram11_left.bind (run row19567Orientation.signs 32 0xa197917697a476a491a471a4976497837483a183a87374a1a89084a9a398a197a094976487b3a873904380434051a398b3a797a65496a873653276a1a39876a497837483a873a89087b380439562a04274a1b3a7a296a894a3946394a194a09484938193924391439043))).map Grid.toRows)
private def box19567_12_gram12_run0 : Option (Grid 12) := box19567_12_gram12_run0Rows.map Grid.ofRows
private theorem box19567_12_gram12_run0_eq : (box19567_12_gram11_left.bind (run row19567Orientation.signs 32 0xa197917697a476a491a471a4976497837483a183a87374a1a89084a9a398a197a094976487b3a873904380434051a398b3a797a65496a873653276a1a39876a497837483a873a89087b380439562a04274a1b3a7a296a894a3946394a194a09484938193924391439043)) = box19567_12_gram12_run0 := by decide +kernel

private def box19567_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram12_run0.bind (run row19567Orientation.signs 21 0xa197917697a476a491a471a4976497837483a183a87374a1a89084a9a398a197a094976487b3a8739043))).map Grid.toRows)
private def box19567_12_gram12_run32 : Option (Grid 12) := box19567_12_gram12_run32Rows.map Grid.ofRows
private theorem box19567_12_gram12_run32_eq : (box19567_12_gram12_run0.bind (run row19567Orientation.signs 21 0xa197917697a476a491a471a4976497837483a183a87374a1a89084a9a398a197a094976487b3a8739043)) = box19567_12_gram12_run32 := by decide +kernel

private theorem box19567_12_gram12_run : box19567_12_gram11_left.bind (run row19567Orientation.signs 53 0xa197917697a476a491a471a4976497837483a183a87374a1a89084a9a398a197a094976487b3a873904380434051a398b3a797a65496a873653276a1a39876a497837483a873a89087b380439562a04274a1b3a7a296a894a3946394a194a09484938193924391439043) = box19567_12_gram12_run32 :=
  run_from_eq row19567Orientation.signs 32 21 0xa197917697a476a491a471a4976497837483a183a87374a1a89084a9a398a197a094976487b3a873904380434051a398b3a797a65496a873653276a1a39876a497837483a873a89087b380439562a04274a1b3a7a296a894a3946394a194a09484938193924391439043 box19567_12_gram12_run0_eq (box19567_12_gram12_run32_eq)

def box19567_12_gram12 : Tree 12 := .close 53 0xa197917697a476a491a471a4976497837483a183a87374a1a89084a9a398a197a094976487b3a873904380434051a398b3a797a65496a873653276a1a39876a497837483a873a89087b380439562a04274a1b3a7a296a894a3946394a194a09484938193924391439043
private theorem box19567_12_gram12_checked : box19567_12_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box19567_12_gram12_run (by decide +kernel)

private def box19567_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram11_right.bind (run row19567Orientation.signs 25 0xa97697a476a476949783748374a1876171a991a7a19797649783748376a176a487b374a1b3a78694a394a194849381939143))).map Grid.toRows)
private def box19567_12_gram13_run0 : Option (Grid 12) := box19567_12_gram13_run0Rows.map Grid.ofRows
private theorem box19567_12_gram13_run0_eq : (box19567_12_gram11_right.bind (run row19567Orientation.signs 25 0xa97697a476a476949783748374a1876171a991a7a19797649783748376a176a487b374a1b3a78694a394a194849381939143)) = box19567_12_gram13_run0 := by decide +kernel

private theorem box19567_12_gram13_run : box19567_12_gram11_right.bind (run row19567Orientation.signs 25 0xa97697a476a476949783748374a1876171a991a7a19797649783748376a176a487b374a1b3a78694a394a194849381939143) = box19567_12_gram13_run0 :=
  box19567_12_gram13_run0_eq

def box19567_12_gram13 : Tree 12 := .close 25 0xa97697a476a476949783748374a1876171a991a7a19797649783748376a176a487b374a1b3a78694a394a194849381939143
private theorem box19567_12_gram13_checked : box19567_12_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box19567_12_gram13_run (by decide +kernel)

def box19567_12_gram11 : Tree 12 := .split 9 0x4051a041a294a19492439143814354325431 3 9 (140339654262071) box19567_12_gram12 box19567_12_gram13
private theorem box19567_12_gram11_checked : box19567_12_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box19567_12_gram11_run box19567_12_gram11_left_eq box19567_12_gram11_right_eq box19567_12_gram12_checked box19567_12_gram13_checked

private def box19567_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram10_right.bind (run row19567Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box19567_12_gram14_run0 : Option (Grid 12) := box19567_12_gram14_run0Rows.map Grid.ofRows
private theorem box19567_12_gram14_run0_eq : (box19567_12_gram10_right.bind (run row19567Orientation.signs 2 0xa0414031)) = box19567_12_gram14_run0 := by decide +kernel

private theorem box19567_12_gram14_run : box19567_12_gram10_right.bind (run row19567Orientation.signs 2 0xa0414031) = box19567_12_gram14_run0 :=
  box19567_12_gram14_run0_eq

private def box19567_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram14_run0 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box19567_12_gram14_left : Option (Grid 12) := box19567_12_gram14_leftRows.map Grid.ofRows
private theorem box19567_12_gram14_left_eq : splitChild? row19567Orientation.signs box19567_12_gram14_run0 0 0 3 9 (140339654262071) false = box19567_12_gram14_left := by decide +kernel

private def box19567_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram14_run0 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box19567_12_gram14_right : Option (Grid 12) := box19567_12_gram14_rightRows.map Grid.ofRows
private theorem box19567_12_gram14_right_eq : splitChild? row19567Orientation.signs box19567_12_gram14_run0 0 0 3 9 (140339654262071) true = box19567_12_gram14_right := by decide +kernel

private def box19567_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram14_left.bind (run row19567Orientation.signs 11 0x60949062605250315361a89463946094849392439043))).map Grid.toRows)
private def box19567_12_gram15_run0 : Option (Grid 12) := box19567_12_gram15_run0Rows.map Grid.ofRows
private theorem box19567_12_gram15_run0_eq : (box19567_12_gram14_left.bind (run row19567Orientation.signs 11 0x60949062605250315361a89463946094849392439043)) = box19567_12_gram15_run0 := by decide +kernel

private theorem box19567_12_gram15_run : box19567_12_gram14_left.bind (run row19567Orientation.signs 11 0x60949062605250315361a89463946094849392439043) = box19567_12_gram15_run0 :=
  box19567_12_gram15_run0_eq

private def box19567_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram15_run0 0 0 3 4 (95538004748940) false).map Grid.toRows)
private def box19567_12_gram15_left : Option (Grid 12) := box19567_12_gram15_leftRows.map Grid.ofRows
private theorem box19567_12_gram15_left_eq : splitChild? row19567Orientation.signs box19567_12_gram15_run0 0 0 3 4 (95538004748940) false = box19567_12_gram15_left := by decide +kernel

private def box19567_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram15_run0 0 0 3 4 (95538004748940) true).map Grid.toRows)
private def box19567_12_gram15_right : Option (Grid 12) := box19567_12_gram15_rightRows.map Grid.ofRows
private theorem box19567_12_gram15_right_eq : splitChild? row19567Orientation.signs box19567_12_gram15_run0 0 0 3 4 (95538004748940) true = box19567_12_gram15_right := by decide +kernel

private def box19567_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram15_left.bind (run row19567Orientation.signs 8 0x53626532536132406394619491434031))).map Grid.toRows)
private def box19567_12_gram16_run0 : Option (Grid 12) := box19567_12_gram16_run0Rows.map Grid.ofRows
private theorem box19567_12_gram16_run0_eq : (box19567_12_gram15_left.bind (run row19567Orientation.signs 8 0x53626532536132406394619491434031)) = box19567_12_gram16_run0 := by decide +kernel

private theorem box19567_12_gram16_run : box19567_12_gram15_left.bind (run row19567Orientation.signs 8 0x53626532536132406394619491434031) = box19567_12_gram16_run0 :=
  box19567_12_gram16_run0_eq

def box19567_12_gram16 : Tree 12 := .close 8 0x53626532536132406394619491434031
private theorem box19567_12_gram16_checked : box19567_12_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box19567_12_gram16_run (by decide +kernel)

private def box19567_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram15_right.bind (run row19567Orientation.signs 28 0xa098a87387538543804353629062605265325361543150218490324021304296a39463946194a09460949243914321439043906240313240))).map Grid.toRows)
private def box19567_12_gram17_run0 : Option (Grid 12) := box19567_12_gram17_run0Rows.map Grid.ofRows
private theorem box19567_12_gram17_run0_eq : (box19567_12_gram15_right.bind (run row19567Orientation.signs 28 0xa098a87387538543804353629062605265325361543150218490324021304296a39463946194a09460949243914321439043906240313240)) = box19567_12_gram17_run0 := by decide +kernel

private theorem box19567_12_gram17_run : box19567_12_gram15_right.bind (run row19567Orientation.signs 28 0xa098a87387538543804353629062605265325361543150218490324021304296a39463946194a09460949243914321439043906240313240) = box19567_12_gram17_run0 :=
  box19567_12_gram17_run0_eq

def box19567_12_gram17 : Tree 12 := .close 28 0xa098a87387538543804353629062605265325361543150218490324021304296a39463946194a09460949243914321439043906240313240
private theorem box19567_12_gram17_checked : box19567_12_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box19567_12_gram17_run (by decide +kernel)

def box19567_12_gram15 : Tree 12 := .split 11 0x60949062605250315361a89463946094849392439043 3 4 (95538004748940) box19567_12_gram16 box19567_12_gram17
private theorem box19567_12_gram15_checked : box19567_12_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box19567_12_gram15_run box19567_12_gram15_left_eq box19567_12_gram15_right_eq box19567_12_gram16_checked box19567_12_gram17_checked

private def box19567_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_12_gram18_run0 : Option (Grid 12) := box19567_12_gram18_run0Rows.map Grid.ofRows
private theorem box19567_12_gram18_run0_eq : (box19567_12_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_12_gram18_run0 := by decide +kernel

private theorem box19567_12_gram18_run : box19567_12_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_12_gram18_run0 :=
  box19567_12_gram18_run0_eq

private def box19567_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram18_run0 0 0 3 4 (95538004748940) false).map Grid.toRows)
private def box19567_12_gram18_left : Option (Grid 12) := box19567_12_gram18_leftRows.map Grid.ofRows
private theorem box19567_12_gram18_left_eq : splitChild? row19567Orientation.signs box19567_12_gram18_run0 0 0 3 4 (95538004748940) false = box19567_12_gram18_left := by decide +kernel

private def box19567_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram18_run0 0 0 3 4 (95538004748940) true).map Grid.toRows)
private def box19567_12_gram18_right : Option (Grid 12) := box19567_12_gram18_rightRows.map Grid.ofRows
private theorem box19567_12_gram18_right_eq : splitChild? row19567Orientation.signs box19567_12_gram18_run0 0 0 3 4 (95538004748940) true = box19567_12_gram18_right := by decide +kernel

private def box19567_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram18_left.bind (run row19567Orientation.signs 20 0xa09880a770a3a873875385435362543270815361a89084903240a3946394a0948143904380434031))).map Grid.toRows)
private def box19567_12_gram19_run0 : Option (Grid 12) := box19567_12_gram19_run0Rows.map Grid.ofRows
private theorem box19567_12_gram19_run0_eq : (box19567_12_gram18_left.bind (run row19567Orientation.signs 20 0xa09880a770a3a873875385435362543270815361a89084903240a3946394a0948143904380434031)) = box19567_12_gram19_run0 := by decide +kernel

private theorem box19567_12_gram19_run : box19567_12_gram18_left.bind (run row19567Orientation.signs 20 0xa09880a770a3a873875385435362543270815361a89084903240a3946394a0948143904380434031) = box19567_12_gram19_run0 :=
  box19567_12_gram19_run0_eq

def box19567_12_gram19 : Tree 12 := .close 20 0xa09880a770a3a873875385435362543270815361a89084903240a3946394a0948143904380434031
private theorem box19567_12_gram19_checked : box19567_12_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box19567_12_gram19_run (by decide +kernel)

private def box19567_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram18_right.bind (run row19567Orientation.signs 10 0xa098a084a8738731a890a394a094849381439043))).map Grid.toRows)
private def box19567_12_gram20_run0 : Option (Grid 12) := box19567_12_gram20_run0Rows.map Grid.ofRows
private theorem box19567_12_gram20_run0_eq : (box19567_12_gram18_right.bind (run row19567Orientation.signs 10 0xa098a084a8738731a890a394a094849381439043)) = box19567_12_gram20_run0 := by decide +kernel

private theorem box19567_12_gram20_run : box19567_12_gram18_right.bind (run row19567Orientation.signs 10 0xa098a084a8738731a890a394a094849381439043) = box19567_12_gram20_run0 :=
  box19567_12_gram20_run0_eq

def box19567_12_gram20 : Tree 12 := .close 10 0xa098a084a8738731a890a394a094849381439043
private theorem box19567_12_gram20_checked : box19567_12_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box19567_12_gram20_run (by decide +kernel)

def box19567_12_gram18 : Tree 12 := .split 2 0xa8948493 3 4 (95538004748940) box19567_12_gram19 box19567_12_gram20
private theorem box19567_12_gram18_checked : box19567_12_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box19567_12_gram18_run box19567_12_gram18_left_eq box19567_12_gram18_right_eq box19567_12_gram19_checked box19567_12_gram20_checked

def box19567_12_gram14 : Tree 12 := .split 2 0xa0414031 3 9 (140339654262071) box19567_12_gram15 box19567_12_gram18
private theorem box19567_12_gram14_checked : box19567_12_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box19567_12_gram14_run box19567_12_gram14_left_eq box19567_12_gram14_right_eq box19567_12_gram15_checked box19567_12_gram18_checked

def box19567_12_gram10 : Tree 12 := .split 1 0x9031 3 4 (73909542334549) box19567_12_gram11 box19567_12_gram14
private theorem box19567_12_gram10_checked : box19567_12_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box19567_12_gram10_run box19567_12_gram10_left_eq box19567_12_gram10_right_eq box19567_12_gram11_checked box19567_12_gram14_checked

private def box19567_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram9_right.bind (run row19567Orientation.signs 1 0x8193))).map Grid.toRows)
private def box19567_12_gram21_run0 : Option (Grid 12) := box19567_12_gram21_run0Rows.map Grid.ofRows
private theorem box19567_12_gram21_run0_eq : (box19567_12_gram9_right.bind (run row19567Orientation.signs 1 0x8193)) = box19567_12_gram21_run0 := by decide +kernel

private theorem box19567_12_gram21_run : box19567_12_gram9_right.bind (run row19567Orientation.signs 1 0x8193) = box19567_12_gram21_run0 :=
  box19567_12_gram21_run0_eq

private def box19567_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram21_run0 0 0 3 4 (73909542334549) false).map Grid.toRows)
private def box19567_12_gram21_left : Option (Grid 12) := box19567_12_gram21_leftRows.map Grid.ofRows
private theorem box19567_12_gram21_left_eq : splitChild? row19567Orientation.signs box19567_12_gram21_run0 0 0 3 4 (73909542334549) false = box19567_12_gram21_left := by decide +kernel

private def box19567_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram21_run0 0 0 3 4 (73909542334549) true).map Grid.toRows)
private def box19567_12_gram21_right : Option (Grid 12) := box19567_12_gram21_rightRows.map Grid.ofRows
private theorem box19567_12_gram21_right_eq : splitChild? row19567Orientation.signs box19567_12_gram21_run0 0 0 3 4 (73909542334549) true = box19567_12_gram21_right := by decide +kernel

private def box19567_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram21_left.bind (run row19567Orientation.signs 23 0x71a991a7a197978397a187618694976476a1849076a4978374a140519031a1946194914381439043543284315431))).map Grid.toRows)
private def box19567_12_gram22_run0 : Option (Grid 12) := box19567_12_gram22_run0Rows.map Grid.ofRows
private theorem box19567_12_gram22_run0_eq : (box19567_12_gram21_left.bind (run row19567Orientation.signs 23 0x71a991a7a197978397a187618694976476a1849076a4978374a140519031a1946194914381439043543284315431)) = box19567_12_gram22_run0 := by decide +kernel

private theorem box19567_12_gram22_run : box19567_12_gram21_left.bind (run row19567Orientation.signs 23 0x71a991a7a197978397a187618694976476a1849076a4978374a140519031a1946194914381439043543284315431) = box19567_12_gram22_run0 :=
  box19567_12_gram22_run0_eq

def box19567_12_gram22 : Tree 12 := .close 23 0x71a991a7a197978397a187618694976476a1849076a4978374a140519031a1946194914381439043543284315431
private theorem box19567_12_gram22_checked : box19567_12_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box19567_12_gram22_run (by decide +kernel)

private def box19567_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box19567_12_gram23_run0 : Option (Grid 12) := box19567_12_gram23_run0Rows.map Grid.ofRows
private theorem box19567_12_gram23_run0_eq : (box19567_12_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031)) = box19567_12_gram23_run0 := by decide +kernel

private theorem box19567_12_gram23_run : box19567_12_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031) = box19567_12_gram23_run0 :=
  box19567_12_gram23_run0_eq

private def box19567_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram23_run0 0 0 3 9 (185840251373117) false).map Grid.toRows)
private def box19567_12_gram23_left : Option (Grid 12) := box19567_12_gram23_leftRows.map Grid.ofRows
private theorem box19567_12_gram23_left_eq : splitChild? row19567Orientation.signs box19567_12_gram23_run0 0 0 3 9 (185840251373117) false = box19567_12_gram23_left := by decide +kernel

private def box19567_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram23_run0 0 0 3 9 (185840251373117) true).map Grid.toRows)
private def box19567_12_gram23_right : Option (Grid 12) := box19567_12_gram23_rightRows.map Grid.ofRows
private theorem box19567_12_gram23_right_eq : splitChild? row19567Orientation.signs box19567_12_gram23_run0 0 0 3 9 (185840251373117) true = box19567_12_gram23_right := by decide +kernel

private def box19567_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram23_left.bind (run row19567Orientation.signs 5 0x76a47483a89484939031))).map Grid.toRows)
private def box19567_12_gram24_run0 : Option (Grid 12) := box19567_12_gram24_run0Rows.map Grid.ofRows
private theorem box19567_12_gram24_run0_eq : (box19567_12_gram23_left.bind (run row19567Orientation.signs 5 0x76a47483a89484939031)) = box19567_12_gram24_run0 := by decide +kernel

private theorem box19567_12_gram24_run : box19567_12_gram23_left.bind (run row19567Orientation.signs 5 0x76a47483a89484939031) = box19567_12_gram24_run0 :=
  box19567_12_gram24_run0_eq

private def box19567_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram24_run0 0 0 3 4 (95538004748940) false).map Grid.toRows)
private def box19567_12_gram24_left : Option (Grid 12) := box19567_12_gram24_leftRows.map Grid.ofRows
private theorem box19567_12_gram24_left_eq : splitChild? row19567Orientation.signs box19567_12_gram24_run0 0 0 3 4 (95538004748940) false = box19567_12_gram24_left := by decide +kernel

private def box19567_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram24_run0 0 0 3 4 (95538004748940) true).map Grid.toRows)
private def box19567_12_gram24_right : Option (Grid 12) := box19567_12_gram24_rightRows.map Grid.ofRows
private theorem box19567_12_gram24_right_eq : splitChild? row19567Orientation.signs box19567_12_gram24_run0 0 0 3 4 (95538004748940) true = box19567_12_gram24_right := by decide +kernel

private def box19567_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram24_left.bind (run row19567Orientation.signs 31 0x817687a486a476a471a486947483a8738143743287a1849081a990a8a398a873726376a18731a8903240a3946394a1946194a09491438143904380434031))).map Grid.toRows)
private def box19567_12_gram25_run0 : Option (Grid 12) := box19567_12_gram25_run0Rows.map Grid.ofRows
private theorem box19567_12_gram25_run0_eq : (box19567_12_gram24_left.bind (run row19567Orientation.signs 31 0x817687a486a476a471a486947483a8738143743287a1849081a990a8a398a873726376a18731a8903240a3946394a1946194a09491438143904380434031)) = box19567_12_gram25_run0 := by decide +kernel

private theorem box19567_12_gram25_run : box19567_12_gram24_left.bind (run row19567Orientation.signs 31 0x817687a486a476a471a486947483a8738143743287a1849081a990a8a398a873726376a18731a8903240a3946394a1946194a09491438143904380434031) = box19567_12_gram25_run0 :=
  box19567_12_gram25_run0_eq

def box19567_12_gram25 : Tree 12 := .close 31 0x817687a486a476a471a486947483a8738143743287a1849081a990a8a398a873726376a18731a8903240a3946394a1946194a09491438143904380434031
private theorem box19567_12_gram25_checked : box19567_12_gram25.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box19567_12_gram25_run (by decide +kernel)

private def box19567_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram24_right.bind (run row19567Orientation.signs 9 0x90a8a8738731a890a394a094814390434031))).map Grid.toRows)
private def box19567_12_gram26_run0 : Option (Grid 12) := box19567_12_gram26_run0Rows.map Grid.ofRows
private theorem box19567_12_gram26_run0_eq : (box19567_12_gram24_right.bind (run row19567Orientation.signs 9 0x90a8a8738731a890a394a094814390434031)) = box19567_12_gram26_run0 := by decide +kernel

private theorem box19567_12_gram26_run : box19567_12_gram24_right.bind (run row19567Orientation.signs 9 0x90a8a8738731a890a394a094814390434031) = box19567_12_gram26_run0 :=
  box19567_12_gram26_run0_eq

def box19567_12_gram26 : Tree 12 := .close 9 0x90a8a8738731a890a394a094814390434031
private theorem box19567_12_gram26_checked : box19567_12_gram26.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box19567_12_gram26_run (by decide +kernel)

def box19567_12_gram24 : Tree 12 := .split 5 0x76a47483a89484939031 3 4 (95538004748940) box19567_12_gram25 box19567_12_gram26
private theorem box19567_12_gram24_checked : box19567_12_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box19567_12_gram24_run box19567_12_gram24_left_eq box19567_12_gram24_right_eq box19567_12_gram25_checked box19567_12_gram26_checked

private def box19567_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram23_right.bind (run row19567Orientation.signs 7 0x76a474a1a894a194849391439031))).map Grid.toRows)
private def box19567_12_gram27_run0 : Option (Grid 12) := box19567_12_gram27_run0Rows.map Grid.ofRows
private theorem box19567_12_gram27_run0_eq : (box19567_12_gram23_right.bind (run row19567Orientation.signs 7 0x76a474a1a894a194849391439031)) = box19567_12_gram27_run0 := by decide +kernel

private theorem box19567_12_gram27_run : box19567_12_gram23_right.bind (run row19567Orientation.signs 7 0x76a474a1a894a194849391439031) = box19567_12_gram27_run0 :=
  box19567_12_gram27_run0_eq

private def box19567_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram27_run0 0 0 3 4 (95538004748940) false).map Grid.toRows)
private def box19567_12_gram27_left : Option (Grid 12) := box19567_12_gram27_leftRows.map Grid.ofRows
private theorem box19567_12_gram27_left_eq : splitChild? row19567Orientation.signs box19567_12_gram27_run0 0 0 3 4 (95538004748940) false = box19567_12_gram27_left := by decide +kernel

private def box19567_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram27_run0 0 0 3 4 (95538004748940) true).map Grid.toRows)
private def box19567_12_gram27_right : Option (Grid 12) := box19567_12_gram27_rightRows.map Grid.ofRows
private theorem box19567_12_gram27_right_eq : splitChild? row19567Orientation.signs box19567_12_gram27_run0 0 0 3 4 (95538004748940) true = box19567_12_gram27_right := by decide +kernel

private def box19567_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram27_left.bind (run row19567Orientation.signs 16 0xa19771a49783748397a1876186949764978376a18490a1949143814390438043))).map Grid.toRows)
private def box19567_12_gram28_run0 : Option (Grid 12) := box19567_12_gram28_run0Rows.map Grid.ofRows
private theorem box19567_12_gram28_run0_eq : (box19567_12_gram27_left.bind (run row19567Orientation.signs 16 0xa19771a49783748397a1876186949764978376a18490a1949143814390438043)) = box19567_12_gram28_run0 := by decide +kernel

private theorem box19567_12_gram28_run : box19567_12_gram27_left.bind (run row19567Orientation.signs 16 0xa19771a49783748397a1876186949764978376a18490a1949143814390438043) = box19567_12_gram28_run0 :=
  box19567_12_gram28_run0_eq

def box19567_12_gram28 : Tree 12 := .close 16 0xa19771a49783748397a1876186949764978376a18490a1949143814390438043
private theorem box19567_12_gram28_checked : box19567_12_gram28.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box19567_12_gram28_run (by decide +kernel)

private def box19567_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram27_right.bind (run row19567Orientation.signs 32 0x70a990a8a097a89686a48694a0849783a873703297a170818761726184907230213090a89783a8737263814376a170818731a890849032408694a3946394a1946194a09491438143904380434031))).map Grid.toRows)
private def box19567_12_gram29_run0 : Option (Grid 12) := box19567_12_gram29_run0Rows.map Grid.ofRows
private theorem box19567_12_gram29_run0_eq : (box19567_12_gram27_right.bind (run row19567Orientation.signs 32 0x70a990a8a097a89686a48694a0849783a873703297a170818761726184907230213090a89783a8737263814376a170818731a890849032408694a3946394a1946194a09491438143904380434031)) = box19567_12_gram29_run0 := by decide +kernel

private def box19567_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram29_run0.bind (run row19567Orientation.signs 7 0x70a990a8a097a89686a48694a084))).map Grid.toRows)
private def box19567_12_gram29_run32 : Option (Grid 12) := box19567_12_gram29_run32Rows.map Grid.ofRows
private theorem box19567_12_gram29_run32_eq : (box19567_12_gram29_run0.bind (run row19567Orientation.signs 7 0x70a990a8a097a89686a48694a084)) = box19567_12_gram29_run32 := by decide +kernel

private theorem box19567_12_gram29_run : box19567_12_gram27_right.bind (run row19567Orientation.signs 39 0x70a990a8a097a89686a48694a0849783a873703297a170818761726184907230213090a89783a8737263814376a170818731a890849032408694a3946394a1946194a09491438143904380434031) = box19567_12_gram29_run32 :=
  run_from_eq row19567Orientation.signs 32 7 0x70a990a8a097a89686a48694a0849783a873703297a170818761726184907230213090a89783a8737263814376a170818731a890849032408694a3946394a1946194a09491438143904380434031 box19567_12_gram29_run0_eq (box19567_12_gram29_run32_eq)

def box19567_12_gram29 : Tree 12 := .close 39 0x70a990a8a097a89686a48694a0849783a873703297a170818761726184907230213090a89783a8737263814376a170818731a890849032408694a3946394a1946194a09491438143904380434031
private theorem box19567_12_gram29_checked : box19567_12_gram29.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box19567_12_gram29_run (by decide +kernel)

def box19567_12_gram27 : Tree 12 := .split 7 0x76a474a1a894a194849391439031 3 4 (95538004748940) box19567_12_gram28 box19567_12_gram29
private theorem box19567_12_gram27_checked : box19567_12_gram27.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box19567_12_gram27_run box19567_12_gram27_left_eq box19567_12_gram27_right_eq box19567_12_gram28_checked box19567_12_gram29_checked

def box19567_12_gram23 : Tree 12 := .split 2 0xa0414031 3 9 (185840251373117) box19567_12_gram24 box19567_12_gram27
private theorem box19567_12_gram23_checked : box19567_12_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box19567_12_gram23_run box19567_12_gram23_left_eq box19567_12_gram23_right_eq box19567_12_gram24_checked box19567_12_gram27_checked

def box19567_12_gram21 : Tree 12 := .split 1 0x8193 3 4 (73909542334549) box19567_12_gram22 box19567_12_gram23
private theorem box19567_12_gram21_checked : box19567_12_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box19567_12_gram21_run box19567_12_gram21_left_eq box19567_12_gram21_right_eq box19567_12_gram22_checked box19567_12_gram23_checked

def box19567_12_gram9 : Tree 12 := .split 0 0x0 3 9 (163089952817594) box19567_12_gram10 box19567_12_gram21
private theorem box19567_12_gram9_checked : box19567_12_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box19567_12_gram9_run box19567_12_gram9_left_eq box19567_12_gram9_right_eq box19567_12_gram10_checked box19567_12_gram21_checked

private theorem box19567_12_gram30_run : box19567_12_gram8_right.bind (run row19567Orientation.signs 0 0x0) = box19567_12_gram8_right :=
  run_from_zero row19567Orientation.signs 0 box19567_12_gram8_right

private def box19567_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram8_right 0 0 3 9 (163089952817594) false).map Grid.toRows)
private def box19567_12_gram30_left : Option (Grid 12) := box19567_12_gram30_leftRows.map Grid.ofRows
private theorem box19567_12_gram30_left_eq : splitChild? row19567Orientation.signs box19567_12_gram8_right 0 0 3 9 (163089952817594) false = box19567_12_gram30_left := by decide +kernel

private def box19567_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram8_right 0 0 3 9 (163089952817594) true).map Grid.toRows)
private def box19567_12_gram30_right : Option (Grid 12) := box19567_12_gram30_rightRows.map Grid.ofRows
private theorem box19567_12_gram30_right_eq : splitChild? row19567Orientation.signs box19567_12_gram8_right 0 0 3 9 (163089952817594) true = box19567_12_gram30_right := by decide +kernel

private def box19567_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram30_left.bind (run row19567Orientation.signs 13 0x90a2a0429031a296926492a3a2636394a0434231403143a9a394))).map Grid.toRows)
private def box19567_12_gram31_run0 : Option (Grid 12) := box19567_12_gram31_run0Rows.map Grid.ofRows
private theorem box19567_12_gram31_run0_eq : (box19567_12_gram30_left.bind (run row19567Orientation.signs 13 0x90a2a0429031a296926492a3a2636394a0434231403143a9a394)) = box19567_12_gram31_run0 := by decide +kernel

private theorem box19567_12_gram31_run : box19567_12_gram30_left.bind (run row19567Orientation.signs 13 0x90a2a0429031a296926492a3a2636394a0434231403143a9a394) = box19567_12_gram31_run0 :=
  box19567_12_gram31_run0_eq

private def box19567_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram31_run0 0 0 3 4 (147893743569557) false).map Grid.toRows)
private def box19567_12_gram31_left : Option (Grid 12) := box19567_12_gram31_leftRows.map Grid.ofRows
private theorem box19567_12_gram31_left_eq : splitChild? row19567Orientation.signs box19567_12_gram31_run0 0 0 3 4 (147893743569557) false = box19567_12_gram31_left := by decide +kernel

private def box19567_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram31_run0 0 0 3 4 (147893743569557) true).map Grid.toRows)
private def box19567_12_gram31_right : Option (Grid 12) := box19567_12_gram31_rightRows.map Grid.ofRows
private theorem box19567_12_gram31_right_eq : splitChild? row19567Orientation.signs box19567_12_gram31_run0 0 0 3 4 (147893743569557) true = box19567_12_gram31_right := by decide +kernel

private def box19567_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram31_left.bind (run row19567Orientation.signs 32 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a4619492649783814374a290626052a142a0426042873142315021849032407230213070a9a29691a4976492649783975372538143956290626052a142a042869187314231502184903240213076a491a48694a174926481432143906250626052604242315021849032407430213090a4a09460949143214390437043a04240313240))).map Grid.toRows)
private def box19567_12_gram32_run0 : Option (Grid 12) := box19567_12_gram32_run0Rows.map Grid.ofRows
private theorem box19567_12_gram32_run0_eq : (box19567_12_gram31_left.bind (run row19567Orientation.signs 32 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a4619492649783814374a290626052a142a0426042873142315021849032407230213070a9a29691a4976492649783975372538143956290626052a142a042869187314231502184903240213076a491a48694a174926481432143906250626052604242315021849032407430213090a4a09460949143214390437043a04240313240)) = box19567_12_gram32_run0 := by decide +kernel

private def box19567_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram32_run0.bind (run row19567Orientation.signs 32 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a4619492649783814374a290626052a142a0426042873142315021849032407230213070a9a29691a4976492649783975372538143956290626052a142a04286918731))).map Grid.toRows)
private def box19567_12_gram32_run32 : Option (Grid 12) := box19567_12_gram32_run32Rows.map Grid.ofRows
private theorem box19567_12_gram32_run32_eq : (box19567_12_gram32_run0.bind (run row19567Orientation.signs 32 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a4619492649783814374a290626052a142a0426042873142315021849032407230213070a9a29691a4976492649783975372538143956290626052a142a04286918731)) = box19567_12_gram32_run32 := by decide +kernel

private def box19567_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram32_run32.bind (run row19567Orientation.signs 32 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a46194))).map Grid.toRows)
private def box19567_12_gram32_run64 : Option (Grid 12) := box19567_12_gram32_run64Rows.map Grid.ofRows
private theorem box19567_12_gram32_run64_eq : (box19567_12_gram32_run32.bind (run row19567Orientation.signs 32 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a46194)) = box19567_12_gram32_run64 := by decide +kernel

private def box19567_12_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram32_run64.bind (run row19567Orientation.signs 4 0x947676a497838740))).map Grid.toRows)
private def box19567_12_gram32_run96 : Option (Grid 12) := box19567_12_gram32_run96Rows.map Grid.ofRows
private theorem box19567_12_gram32_run96_eq : (box19567_12_gram32_run64.bind (run row19567Orientation.signs 4 0x947676a497838740)) = box19567_12_gram32_run96 := by decide +kernel

private theorem box19567_12_gram32_run : box19567_12_gram31_left.bind (run row19567Orientation.signs 100 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a4619492649783814374a290626052a142a0426042873142315021849032407230213070a9a29691a4976492649783975372538143956290626052a142a042869187314231502184903240213076a491a48694a174926481432143906250626052604242315021849032407430213090a4a09460949143214390437043a04240313240) = box19567_12_gram32_run96 :=
  run_from_eq row19567Orientation.signs 32 68 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a4619492649783814374a290626052a142a0426042873142315021849032407230213070a9a29691a4976492649783975372538143956290626052a142a042869187314231502184903240213076a491a48694a174926481432143906250626052604242315021849032407430213090a4a09460949143214390437043a04240313240 box19567_12_gram32_run0_eq (run_from_eq row19567Orientation.signs 32 36 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a4619492649783814374a290626052a142a0426042873142315021849032407230213070a9a29691a4976492649783975372538143956290626052a142a04286918731 box19567_12_gram32_run32_eq (run_from_eq row19567Orientation.signs 32 4 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a46194 box19567_12_gram32_run64_eq (box19567_12_gram32_run96_eq)))

def box19567_12_gram32 : Tree 12 := .close 100 0x947676a49783874076a974a997a676a47694978374a2876172a972a6a29676a461949764926497839143814374a2869187614231432184907230213070a972a6a29676a491a4619492649783814374a290626052a142a0426042873142315021849032407230213070a9a29691a4976492649783975372538143956290626052a142a042869187314231502184903240213076a491a48694a174926481432143906250626052604242315021849032407430213090a4a09460949143214390437043a04240313240
private theorem box19567_12_gram32_checked : box19567_12_gram32.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box19567_12_gram32_run (by decide +kernel)

private def box19567_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram31_right.bind (run row19567Orientation.signs 6 0x43212130321021a4a1949143))).map Grid.toRows)
private def box19567_12_gram33_run0 : Option (Grid 12) := box19567_12_gram33_run0Rows.map Grid.ofRows
private theorem box19567_12_gram33_run0_eq : (box19567_12_gram31_right.bind (run row19567Orientation.signs 6 0x43212130321021a4a1949143)) = box19567_12_gram33_run0 := by decide +kernel

private theorem box19567_12_gram33_run : box19567_12_gram31_right.bind (run row19567Orientation.signs 6 0x43212130321021a4a1949143) = box19567_12_gram33_run0 :=
  box19567_12_gram33_run0_eq

def box19567_12_gram33 : Tree 12 := .close 6 0x43212130321021a4a1949143
private theorem box19567_12_gram33_checked : box19567_12_gram33.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box19567_12_gram33_run (by decide +kernel)

def box19567_12_gram31 : Tree 12 := .split 13 0x90a2a0429031a296926492a3a2636394a0434231403143a9a394 3 4 (147893743569557) box19567_12_gram32 box19567_12_gram33
private theorem box19567_12_gram31_checked : box19567_12_gram31.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box19567_12_gram31_run box19567_12_gram31_left_eq box19567_12_gram31_right_eq box19567_12_gram32_checked box19567_12_gram33_checked

private def box19567_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram30_right.bind (run row19567Orientation.signs 3 0x43a9a3949083))).map Grid.toRows)
private def box19567_12_gram34_run0 : Option (Grid 12) := box19567_12_gram34_run0Rows.map Grid.ofRows
private theorem box19567_12_gram34_run0_eq : (box19567_12_gram30_right.bind (run row19567Orientation.signs 3 0x43a9a3949083)) = box19567_12_gram34_run0 := by decide +kernel

private theorem box19567_12_gram34_run : box19567_12_gram30_right.bind (run row19567Orientation.signs 3 0x43a9a3949083) = box19567_12_gram34_run0 :=
  box19567_12_gram34_run0_eq

private def box19567_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram34_run0 0 0 3 4 (155683753056696) false).map Grid.toRows)
private def box19567_12_gram34_left : Option (Grid 12) := box19567_12_gram34_leftRows.map Grid.ofRows
private theorem box19567_12_gram34_left_eq : splitChild? row19567Orientation.signs box19567_12_gram34_run0 0 0 3 4 (155683753056696) false = box19567_12_gram34_left := by decide +kernel

private def box19567_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram34_run0 0 0 3 4 (155683753056696) true).map Grid.toRows)
private def box19567_12_gram34_right : Option (Grid 12) := box19567_12_gram34_rightRows.map Grid.ofRows
private theorem box19567_12_gram34_right_eq : splitChild? row19567Orientation.signs box19567_12_gram34_run0 0 0 3 4 (155683753056696) true = box19567_12_gram34_right := by decide +kernel

private def box19567_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram34_left.bind (run row19567Orientation.signs 32 0x70a9a296926497839753a0426042873140314321324072538143214395624231403143212130849032404231403143212130214390626042324042314031432121303240a89442314031432184902130a2966094926490a26032324092a4a094a264a26363424231903121303240743063949143a043704342314031))).map Grid.toRows)
private def box19567_12_gram35_run0 : Option (Grid 12) := box19567_12_gram35_run0Rows.map Grid.ofRows
private theorem box19567_12_gram35_run0_eq : (box19567_12_gram34_left.bind (run row19567Orientation.signs 32 0x70a9a296926497839753a0426042873140314321324072538143214395624231403143212130849032404231403143212130214390626042324042314031432121303240a89442314031432184902130a2966094926490a26032324092a4a094a264a26363424231903121303240743063949143a043704342314031)) = box19567_12_gram35_run0 := by decide +kernel

private def box19567_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram35_run0.bind (run row19567Orientation.signs 30 0x70a9a296926497839753a042604287314031432132407253814321439562423140314321213084903240423140314321213021439062604232404231))).map Grid.toRows)
private def box19567_12_gram35_run32 : Option (Grid 12) := box19567_12_gram35_run32Rows.map Grid.ofRows
private theorem box19567_12_gram35_run32_eq : (box19567_12_gram35_run0.bind (run row19567Orientation.signs 30 0x70a9a296926497839753a042604287314031432132407253814321439562423140314321213084903240423140314321213021439062604232404231)) = box19567_12_gram35_run32 := by decide +kernel

private theorem box19567_12_gram35_run : box19567_12_gram34_left.bind (run row19567Orientation.signs 62 0x70a9a296926497839753a0426042873140314321324072538143214395624231403143212130849032404231403143212130214390626042324042314031432121303240a89442314031432184902130a2966094926490a26032324092a4a094a264a26363424231903121303240743063949143a043704342314031) = box19567_12_gram35_run32 :=
  run_from_eq row19567Orientation.signs 32 30 0x70a9a296926497839753a0426042873140314321324072538143214395624231403143212130849032404231403143212130214390626042324042314031432121303240a89442314031432184902130a2966094926490a26032324092a4a094a264a26363424231903121303240743063949143a043704342314031 box19567_12_gram35_run0_eq (box19567_12_gram35_run32_eq)

private def box19567_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram35_run32 0 0 3 9 (185840251373117) false).map Grid.toRows)
private def box19567_12_gram35_left : Option (Grid 12) := box19567_12_gram35_leftRows.map Grid.ofRows
private theorem box19567_12_gram35_left_eq : splitChild? row19567Orientation.signs box19567_12_gram35_run32 0 0 3 9 (185840251373117) false = box19567_12_gram35_left := by decide +kernel

private def box19567_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_12_gram35_run32 0 0 3 9 (185840251373117) true).map Grid.toRows)
private def box19567_12_gram35_right : Option (Grid 12) := box19567_12_gram35_rightRows.map Grid.ofRows
private theorem box19567_12_gram35_right_eq : splitChild? row19567Orientation.signs box19567_12_gram35_run32 0 0 3 9 (185840251373117) true = box19567_12_gram35_right := by decide +kernel

private def box19567_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram35_left.bind (run row19567Orientation.signs 32 0xa398a39797a676a476949783a87374a2a3724231a89087403240213070a972a6a29676a4a3949264849374a29062a04260324231432121503240213072a972a6a29676a46394926472939783975374a29562506260424231403143215021324072302130))).map Grid.toRows)
private def box19567_12_gram36_run0 : Option (Grid 12) := box19567_12_gram36_run0Rows.map Grid.ofRows
private theorem box19567_12_gram36_run0_eq : (box19567_12_gram35_left.bind (run row19567Orientation.signs 32 0xa398a39797a676a476949783a87374a2a3724231a89087403240213070a972a6a29676a4a3949264849374a29062a04260324231432121503240213072a972a6a29676a46394926472939783975374a29562506260424231403143215021324072302130)) = box19567_12_gram36_run0 := by decide +kernel

private def box19567_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram36_run0.bind (run row19567Orientation.signs 18 0xa398a39797a676a476949783a87374a2a3724231a89087403240213070a972a6a29676a4))).map Grid.toRows)
private def box19567_12_gram36_run32 : Option (Grid 12) := box19567_12_gram36_run32Rows.map Grid.ofRows
private theorem box19567_12_gram36_run32_eq : (box19567_12_gram36_run0.bind (run row19567Orientation.signs 18 0xa398a39797a676a476949783a87374a2a3724231a89087403240213070a972a6a29676a4)) = box19567_12_gram36_run32 := by decide +kernel

private theorem box19567_12_gram36_run : box19567_12_gram35_left.bind (run row19567Orientation.signs 50 0xa398a39797a676a476949783a87374a2a3724231a89087403240213070a972a6a29676a4a3949264849374a29062a04260324231432121503240213072a972a6a29676a46394926472939783975374a29562506260424231403143215021324072302130) = box19567_12_gram36_run32 :=
  run_from_eq row19567Orientation.signs 32 18 0xa398a39797a676a476949783a87374a2a3724231a89087403240213070a972a6a29676a4a3949264849374a29062a04260324231432121503240213072a972a6a29676a46394926472939783975374a29562506260424231403143215021324072302130 box19567_12_gram36_run0_eq (box19567_12_gram36_run32_eq)

def box19567_12_gram36 : Tree 12 := .close 50 0xa398a39797a676a476949783a87374a2a3724231a89087403240213070a972a6a29676a4a3949264849374a29062a04260324231432121503240213072a972a6a29676a46394926472939783975374a29562506260424231403143215021324072302130
private theorem box19567_12_gram36_checked : box19567_12_gram36.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box19567_12_gram36_run (by decide +kernel)

private def box19567_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram35_right.bind (run row19567Orientation.signs 18 0x60939062634260426032423140314321213032a9a396a296a39463949264423121306320))).map Grid.toRows)
private def box19567_12_gram37_run0 : Option (Grid 12) := box19567_12_gram37_run0Rows.map Grid.ofRows
private theorem box19567_12_gram37_run0_eq : (box19567_12_gram35_right.bind (run row19567Orientation.signs 18 0x60939062634260426032423140314321213032a9a396a296a39463949264423121306320)) = box19567_12_gram37_run0 := by decide +kernel

private theorem box19567_12_gram37_run : box19567_12_gram35_right.bind (run row19567Orientation.signs 18 0x60939062634260426032423140314321213032a9a396a296a39463949264423121306320) = box19567_12_gram37_run0 :=
  box19567_12_gram37_run0_eq

def box19567_12_gram37 : Tree 12 := .close 18 0x60939062634260426032423140314321213032a9a396a296a39463949264423121306320
private theorem box19567_12_gram37_checked : box19567_12_gram37.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box19567_12_gram37_run (by decide +kernel)

def box19567_12_gram35 : Tree 12 := .split 62 0x70a9a296926497839753a0426042873140314321324072538143214395624231403143212130849032404231403143212130214390626042324042314031432121303240a89442314031432184902130a2966094926490a26032324092a4a094a264a26363424231903121303240743063949143a043704342314031 3 9 (185840251373117) box19567_12_gram36 box19567_12_gram37
private theorem box19567_12_gram35_checked : box19567_12_gram35.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box19567_12_gram35_run box19567_12_gram35_left_eq box19567_12_gram35_right_eq box19567_12_gram36_checked box19567_12_gram37_checked

private def box19567_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_12_gram34_right.bind (run row19567Orientation.signs 30 0x43212130321021a443a2a132423132a021303210a29621a4926443a2a342a042a13242314031a296926443a292a4a264a26363a9a3946394a0434231))).map Grid.toRows)
private def box19567_12_gram38_run0 : Option (Grid 12) := box19567_12_gram38_run0Rows.map Grid.ofRows
private theorem box19567_12_gram38_run0_eq : (box19567_12_gram34_right.bind (run row19567Orientation.signs 30 0x43212130321021a443a2a132423132a021303210a29621a4926443a2a342a042a13242314031a296926443a292a4a264a26363a9a3946394a0434231)) = box19567_12_gram38_run0 := by decide +kernel

private theorem box19567_12_gram38_run : box19567_12_gram34_right.bind (run row19567Orientation.signs 30 0x43212130321021a443a2a132423132a021303210a29621a4926443a2a342a042a13242314031a296926443a292a4a264a26363a9a3946394a0434231) = box19567_12_gram38_run0 :=
  box19567_12_gram38_run0_eq

def box19567_12_gram38 : Tree 12 := .close 30 0x43212130321021a443a2a132423132a021303210a29621a4926443a2a342a042a13242314031a296926443a292a4a264a26363a9a3946394a0434231
private theorem box19567_12_gram38_checked : box19567_12_gram38.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box19567_12_gram38_run (by decide +kernel)

def box19567_12_gram34 : Tree 12 := .split 3 0x43a9a3949083 3 4 (155683753056696) box19567_12_gram35 box19567_12_gram38
private theorem box19567_12_gram34_checked : box19567_12_gram34.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box19567_12_gram34_run box19567_12_gram34_left_eq box19567_12_gram34_right_eq box19567_12_gram35_checked box19567_12_gram38_checked

def box19567_12_gram30 : Tree 12 := .split 0 0x0 3 9 (163089952817594) box19567_12_gram31 box19567_12_gram34
private theorem box19567_12_gram30_checked : box19567_12_gram30.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box19567_12_gram30_run box19567_12_gram30_left_eq box19567_12_gram30_right_eq box19567_12_gram31_checked box19567_12_gram34_checked

def box19567_12_gram8 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 3 4 (117166467163331) box19567_12_gram9 box19567_12_gram30
private theorem box19567_12_gram8_checked : box19567_12_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_12_gram8_run box19567_12_gram8_left_eq box19567_12_gram8_right_eq box19567_12_gram9_checked box19567_12_gram30_checked

def box19567_12_gram0 : Tree 12 := .split 11 0x2130321091a4a174215387b1ba716351325121303210 3 9 (117589355706549) box19567_12_gram1 box19567_12_gram8
private theorem box19567_12_gram0_checked : box19567_12_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_12_start = true :=
  Tree.checkToFrom_split_eq box19567_12_gram0_run box19567_12_gram0_left_eq box19567_12_gram0_right_eq box19567_12_gram1_checked box19567_12_gram8_checked

def box19567_12 : CoherenceTree 12 := .box box19567_12_gram0

theorem box19567_12_checked : box19567_12.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box19567_12_gram0)
    box19567_12_start_eq box19567_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
