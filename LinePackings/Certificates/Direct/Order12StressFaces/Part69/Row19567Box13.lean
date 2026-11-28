module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box19567_13_start : Option (Grid 12) := box19567_13_startRows.map Grid.ofRows
private theorem box19567_13_start_eq : (some (angleStart row19567Pattern row19567Cuts (208590549928640, 208959985835573))) = box19567_13_start := by decide +kernel

private def box19567_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_start.bind (run row19567Orientation.signs 16 0x21532130321021532130321021532130321091a4a1742153ba71635132512130))).map Grid.toRows)
private def box19567_13_gram0_run0 : Option (Grid 12) := box19567_13_gram0_run0Rows.map Grid.ofRows
private theorem box19567_13_gram0_run0_eq : (box19567_13_start.bind (run row19567Orientation.signs 16 0x21532130321021532130321021532130321091a4a1742153ba71635132512130)) = box19567_13_gram0_run0 := by decide +kernel

private theorem box19567_13_gram0_run : box19567_13_start.bind (run row19567Orientation.signs 16 0x21532130321021532130321021532130321091a4a1742153ba71635132512130) = box19567_13_gram0_run0 :=
  box19567_13_gram0_run0_eq

private def box19567_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram0_run0 0 0 3 9 (118321138968950) false).map Grid.toRows)
private def box19567_13_gram0_left : Option (Grid 12) := box19567_13_gram0_leftRows.map Grid.ofRows
private theorem box19567_13_gram0_left_eq : splitChild? row19567Orientation.signs box19567_13_gram0_run0 0 0 3 9 (118321138968950) false = box19567_13_gram0_left := by decide +kernel

private def box19567_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram0_run0 0 0 3 9 (118321138968950) true).map Grid.toRows)
private def box19567_13_gram0_right : Option (Grid 12) := box19567_13_gram0_rightRows.map Grid.ofRows
private theorem box19567_13_gram0_right_eq : splitChild? row19567Orientation.signs box19567_13_gram0_run0 0 0 3 9 (118321138968950) true = box19567_13_gram0_right := by decide +kernel

private def box19567_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram0_left.bind (run row19567Orientation.signs 8 0x321021532130321043a9215321303210))).map Grid.toRows)
private def box19567_13_gram1_run0 : Option (Grid 12) := box19567_13_gram1_run0Rows.map Grid.ofRows
private theorem box19567_13_gram1_run0_eq : (box19567_13_gram0_left.bind (run row19567Orientation.signs 8 0x321021532130321043a9215321303210)) = box19567_13_gram1_run0 := by decide +kernel

private theorem box19567_13_gram1_run : box19567_13_gram0_left.bind (run row19567Orientation.signs 8 0x321021532130321043a9215321303210) = box19567_13_gram1_run0 :=
  box19567_13_gram1_run0_eq

private def box19567_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram1_run0 0 0 3 4 (100276107888557) false).map Grid.toRows)
private def box19567_13_gram1_left : Option (Grid 12) := box19567_13_gram1_leftRows.map Grid.ofRows
private theorem box19567_13_gram1_left_eq : splitChild? row19567Orientation.signs box19567_13_gram1_run0 0 0 3 4 (100276107888557) false = box19567_13_gram1_left := by decide +kernel

private def box19567_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram1_run0 0 0 3 4 (100276107888557) true).map Grid.toRows)
private def box19567_13_gram1_right : Option (Grid 12) := box19567_13_gram1_rightRows.map Grid.ofRows
private theorem box19567_13_gram1_right_eq : splitChild? row19567Orientation.signs box19567_13_gram1_run0 0 0 3 4 (100276107888557) true = box19567_13_gram1_right := by decide +kernel

private def box19567_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram1_left.bind (run row19567Orientation.signs 6 0x924350213210215353616394))).map Grid.toRows)
private def box19567_13_gram2_run0 : Option (Grid 12) := box19567_13_gram2_run0Rows.map Grid.ofRows
private theorem box19567_13_gram2_run0_eq : (box19567_13_gram1_left.bind (run row19567Orientation.signs 6 0x924350213210215353616394)) = box19567_13_gram2_run0 := by decide +kernel

private theorem box19567_13_gram2_run : box19567_13_gram1_left.bind (run row19567Orientation.signs 6 0x924350213210215353616394) = box19567_13_gram2_run0 :=
  box19567_13_gram2_run0_eq

private def box19567_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram2_run0 0 0 3 9 (73001715535639) false).map Grid.toRows)
private def box19567_13_gram2_left : Option (Grid 12) := box19567_13_gram2_leftRows.map Grid.ofRows
private theorem box19567_13_gram2_left_eq : splitChild? row19567Orientation.signs box19567_13_gram2_run0 0 0 3 9 (73001715535639) false = box19567_13_gram2_left := by decide +kernel

private def box19567_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram2_run0 0 0 3 9 (73001715535639) true).map Grid.toRows)
private def box19567_13_gram2_right : Option (Grid 12) := box19567_13_gram2_rightRows.map Grid.ofRows
private theorem box19567_13_gram2_right_eq : splitChild? row19567Orientation.signs box19567_13_gram2_run0 0 0 3 9 (73001715535639) true = box19567_13_gram2_right := by decide +kernel

private def box19567_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531))).map Grid.toRows)
private def box19567_13_gram3_run0 : Option (Grid 12) := box19567_13_gram3_run0Rows.map Grid.ofRows
private theorem box19567_13_gram3_run0_eq : (box19567_13_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531)) = box19567_13_gram3_run0 := by decide +kernel

private theorem box19567_13_gram3_run : box19567_13_gram2_left.bind (run row19567Orientation.signs 6 0x659395639562953265329531) = box19567_13_gram3_run0 :=
  box19567_13_gram3_run0_eq

def box19567_13_gram3 : Tree 12 := .close 6 0x659395639562953265329531
private theorem box19567_13_gram3_checked : box19567_13_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram3_run (by decide +kernel)

private def box19567_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram2_right.bind (run row19567Orientation.signs 6 0x549695626532924332102153))).map Grid.toRows)
private def box19567_13_gram4_run0 : Option (Grid 12) := box19567_13_gram4_run0Rows.map Grid.ofRows
private theorem box19567_13_gram4_run0_eq : (box19567_13_gram2_right.bind (run row19567Orientation.signs 6 0x549695626532924332102153)) = box19567_13_gram4_run0 := by decide +kernel

private theorem box19567_13_gram4_run : box19567_13_gram2_right.bind (run row19567Orientation.signs 6 0x549695626532924332102153) = box19567_13_gram4_run0 :=
  box19567_13_gram4_run0_eq

private def box19567_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram4_run0 0 0 3 4 (65979935015312) false).map Grid.toRows)
private def box19567_13_gram4_left : Option (Grid 12) := box19567_13_gram4_leftRows.map Grid.ofRows
private theorem box19567_13_gram4_left_eq : splitChild? row19567Orientation.signs box19567_13_gram4_run0 0 0 3 4 (65979935015312) false = box19567_13_gram4_left := by decide +kernel

private def box19567_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram4_run0 0 0 3 4 (65979935015312) true).map Grid.toRows)
private def box19567_13_gram4_right : Option (Grid 12) := box19567_13_gram4_rightRows.map Grid.ofRows
private theorem box19567_13_gram4_right_eq : splitChild? row19567Orientation.signs box19567_13_gram4_run0 0 0 3 4 (65979935015312) true = box19567_13_gram4_right := by decide +kernel

private def box19567_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram4_left.bind (run row19567Orientation.signs 8 0x51646153536253613240639440515431))).map Grid.toRows)
private def box19567_13_gram5_run0 : Option (Grid 12) := box19567_13_gram5_run0Rows.map Grid.ofRows
private theorem box19567_13_gram5_run0_eq : (box19567_13_gram4_left.bind (run row19567Orientation.signs 8 0x51646153536253613240639440515431)) = box19567_13_gram5_run0 := by decide +kernel

private theorem box19567_13_gram5_run : box19567_13_gram4_left.bind (run row19567Orientation.signs 8 0x51646153536253613240639440515431) = box19567_13_gram5_run0 :=
  box19567_13_gram5_run0_eq

def box19567_13_gram5 : Tree 12 := .close 8 0x51646153536253613240639440515431
private theorem box19567_13_gram5_checked : box19567_13_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram5_run (by decide +kernel)

private def box19567_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram4_right.bind (run row19567Orientation.signs 5 0x65315362324063944031))).map Grid.toRows)
private def box19567_13_gram6_run0 : Option (Grid 12) := box19567_13_gram6_run0Rows.map Grid.ofRows
private theorem box19567_13_gram6_run0_eq : (box19567_13_gram4_right.bind (run row19567Orientation.signs 5 0x65315362324063944031)) = box19567_13_gram6_run0 := by decide +kernel

private theorem box19567_13_gram6_run : box19567_13_gram4_right.bind (run row19567Orientation.signs 5 0x65315362324063944031) = box19567_13_gram6_run0 :=
  box19567_13_gram6_run0_eq

def box19567_13_gram6 : Tree 12 := .close 5 0x65315362324063944031
private theorem box19567_13_gram6_checked : box19567_13_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram6_run (by decide +kernel)

def box19567_13_gram4 : Tree 12 := .split 6 0x549695626532924332102153 3 4 (65979935015312) box19567_13_gram5 box19567_13_gram6
private theorem box19567_13_gram4_checked : box19567_13_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box19567_13_gram4_run box19567_13_gram4_left_eq box19567_13_gram4_right_eq box19567_13_gram5_checked box19567_13_gram6_checked

def box19567_13_gram2 : Tree 12 := .split 6 0x924350213210215353616394 3 9 (73001715535639) box19567_13_gram3 box19567_13_gram4
private theorem box19567_13_gram2_checked : box19567_13_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box19567_13_gram2_run box19567_13_gram2_left_eq box19567_13_gram2_right_eq box19567_13_gram3_checked box19567_13_gram4_checked

private def box19567_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram1_right.bind (run row19567Orientation.signs 11 0x312032a9a29692a3a2632153536163a9a39463949341))).map Grid.toRows)
private def box19567_13_gram7_run0 : Option (Grid 12) := box19567_13_gram7_run0Rows.map Grid.ofRows
private theorem box19567_13_gram7_run0_eq : (box19567_13_gram1_right.bind (run row19567Orientation.signs 11 0x312032a9a29692a3a2632153536163a9a39463949341)) = box19567_13_gram7_run0 := by decide +kernel

private theorem box19567_13_gram7_run : box19567_13_gram1_right.bind (run row19567Orientation.signs 11 0x312032a9a29692a3a2632153536163a9a39463949341) = box19567_13_gram7_run0 :=
  box19567_13_gram7_run0_eq

def box19567_13_gram7 : Tree 12 := .close 11 0x312032a9a29692a3a2632153536163a9a39463949341
private theorem box19567_13_gram7_checked : box19567_13_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram7_run (by decide +kernel)

def box19567_13_gram1 : Tree 12 := .split 8 0x321021532130321043a9215321303210 3 4 (100276107888557) box19567_13_gram2 box19567_13_gram7
private theorem box19567_13_gram1_checked : box19567_13_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_13_gram1_run box19567_13_gram1_left_eq box19567_13_gram1_right_eq box19567_13_gram2_checked box19567_13_gram7_checked

private def box19567_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram0_right.bind (run row19567Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19567_13_gram8_run0 : Option (Grid 12) := box19567_13_gram8_run0Rows.map Grid.ofRows
private theorem box19567_13_gram8_run0_eq : (box19567_13_gram0_right.bind (run row19567Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box19567_13_gram8_run0 := by decide +kernel

private theorem box19567_13_gram8_run : box19567_13_gram0_right.bind (run row19567Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box19567_13_gram8_run0 :=
  box19567_13_gram8_run0_eq

private def box19567_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram8_run0 0 0 3 4 (117210918677219) false).map Grid.toRows)
private def box19567_13_gram8_left : Option (Grid 12) := box19567_13_gram8_leftRows.map Grid.ofRows
private theorem box19567_13_gram8_left_eq : splitChild? row19567Orientation.signs box19567_13_gram8_run0 0 0 3 4 (117210918677219) false = box19567_13_gram8_left := by decide +kernel

private def box19567_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram8_run0 0 0 3 4 (117210918677219) true).map Grid.toRows)
private def box19567_13_gram8_right : Option (Grid 12) := box19567_13_gram8_rightRows.map Grid.ofRows
private theorem box19567_13_gram8_right_eq : splitChild? row19567Orientation.signs box19567_13_gram8_run0 0 0 3 4 (117210918677219) true = box19567_13_gram8_right := by decide +kernel

private theorem box19567_13_gram9_run : box19567_13_gram8_left.bind (run row19567Orientation.signs 0 0x0) = box19567_13_gram8_left :=
  run_from_zero row19567Orientation.signs 0 box19567_13_gram8_left

private def box19567_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram8_left 0 0 3 9 (163640562402261) false).map Grid.toRows)
private def box19567_13_gram9_left : Option (Grid 12) := box19567_13_gram9_leftRows.map Grid.ofRows
private theorem box19567_13_gram9_left_eq : splitChild? row19567Orientation.signs box19567_13_gram8_left 0 0 3 9 (163640562402261) false = box19567_13_gram9_left := by decide +kernel

private def box19567_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram8_left 0 0 3 9 (163640562402261) true).map Grid.toRows)
private def box19567_13_gram9_right : Option (Grid 12) := box19567_13_gram9_rightRows.map Grid.ofRows
private theorem box19567_13_gram9_right_eq : splitChild? row19567Orientation.signs box19567_13_gram8_left 0 0 3 9 (163640562402261) true = box19567_13_gram9_right := by decide +kernel

private def box19567_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram9_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_13_gram10_run0 : Option (Grid 12) := box19567_13_gram10_run0Rows.map Grid.ofRows
private theorem box19567_13_gram10_run0_eq : (box19567_13_gram9_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_13_gram10_run0 := by decide +kernel

private theorem box19567_13_gram10_run : box19567_13_gram9_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_13_gram10_run0 :=
  box19567_13_gram10_run0_eq

private def box19567_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram10_run0 0 0 3 4 (74447340409643) false).map Grid.toRows)
private def box19567_13_gram10_left : Option (Grid 12) := box19567_13_gram10_leftRows.map Grid.ofRows
private theorem box19567_13_gram10_left_eq : splitChild? row19567Orientation.signs box19567_13_gram10_run0 0 0 3 4 (74447340409643) false = box19567_13_gram10_left := by decide +kernel

private def box19567_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram10_run0 0 0 3 4 (74447340409643) true).map Grid.toRows)
private def box19567_13_gram10_right : Option (Grid 12) := box19567_13_gram10_rightRows.map Grid.ofRows
private theorem box19567_13_gram10_right_eq : splitChild? row19567Orientation.signs box19567_13_gram10_run0 0 0 3 4 (74447340409643) true = box19567_13_gram10_right := by decide +kernel

private def box19567_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram10_left.bind (run row19567Orientation.signs 10 0xa0514051a541a294a194a5649243914354325431))).map Grid.toRows)
private def box19567_13_gram11_run0 : Option (Grid 12) := box19567_13_gram11_run0Rows.map Grid.ofRows
private theorem box19567_13_gram11_run0_eq : (box19567_13_gram10_left.bind (run row19567Orientation.signs 10 0xa0514051a541a294a194a5649243914354325431)) = box19567_13_gram11_run0 := by decide +kernel

private theorem box19567_13_gram11_run : box19567_13_gram10_left.bind (run row19567Orientation.signs 10 0xa0514051a541a294a194a5649243914354325431) = box19567_13_gram11_run0 :=
  box19567_13_gram11_run0_eq

private def box19567_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram11_run0 0 0 3 9 (140980850685605) false).map Grid.toRows)
private def box19567_13_gram11_left : Option (Grid 12) := box19567_13_gram11_leftRows.map Grid.ofRows
private theorem box19567_13_gram11_left_eq : splitChild? row19567Orientation.signs box19567_13_gram11_run0 0 0 3 9 (140980850685605) false = box19567_13_gram11_left := by decide +kernel

private def box19567_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram11_run0 0 0 3 9 (140980850685605) true).map Grid.toRows)
private def box19567_13_gram11_right : Option (Grid 12) := box19567_13_gram11_rightRows.map Grid.ofRows
private theorem box19567_13_gram11_right_eq : splitChild? row19567Orientation.signs box19567_13_gram11_run0 0 0 3 9 (140980850685605) true = box19567_13_gram11_right := by decide +kernel

private def box19567_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram11_left.bind (run row19567Orientation.signs 32 0x90a7a09797a490a4a094a084976470a397837483a8739043804374a1405184a9a398a197976487b3a8739732a398b3a75496a8737263653276a1a39876a497837483a873a89087b380439562a04274a1b3a7a296a894a3946394a194a0948493924391439043))).map Grid.toRows)
private def box19567_13_gram12_run0 : Option (Grid 12) := box19567_13_gram12_run0Rows.map Grid.ofRows
private theorem box19567_13_gram12_run0_eq : (box19567_13_gram11_left.bind (run row19567Orientation.signs 32 0x90a7a09797a490a4a094a084976470a397837483a8739043804374a1405184a9a398a197976487b3a8739732a398b3a75496a8737263653276a1a39876a497837483a873a89087b380439562a04274a1b3a7a296a894a3946394a194a0948493924391439043)) = box19567_13_gram12_run0 := by decide +kernel

private def box19567_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram12_run0.bind (run row19567Orientation.signs 19 0x90a7a09797a490a4a094a084976470a397837483a8739043804374a1405184a9a398a1979764))).map Grid.toRows)
private def box19567_13_gram12_run32 : Option (Grid 12) := box19567_13_gram12_run32Rows.map Grid.ofRows
private theorem box19567_13_gram12_run32_eq : (box19567_13_gram12_run0.bind (run row19567Orientation.signs 19 0x90a7a09797a490a4a094a084976470a397837483a8739043804374a1405184a9a398a1979764)) = box19567_13_gram12_run32 := by decide +kernel

private theorem box19567_13_gram12_run : box19567_13_gram11_left.bind (run row19567Orientation.signs 51 0x90a7a09797a490a4a094a084976470a397837483a8739043804374a1405184a9a398a197976487b3a8739732a398b3a75496a8737263653276a1a39876a497837483a873a89087b380439562a04274a1b3a7a296a894a3946394a194a0948493924391439043) = box19567_13_gram12_run32 :=
  run_from_eq row19567Orientation.signs 32 19 0x90a7a09797a490a4a094a084976470a397837483a8739043804374a1405184a9a398a197976487b3a8739732a398b3a75496a8737263653276a1a39876a497837483a873a89087b380439562a04274a1b3a7a296a894a3946394a194a0948493924391439043 box19567_13_gram12_run0_eq (box19567_13_gram12_run32_eq)

def box19567_13_gram12 : Tree 12 := .close 51 0x90a7a09797a490a4a094a084976470a397837483a8739043804374a1405184a9a398a197976487b3a8739732a398b3a75496a8737263653276a1a39876a497837483a873a89087b380439562a04274a1b3a7a296a894a3946394a194a0948493924391439043
private theorem box19567_13_gram12_checked : box19567_13_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram12_run (by decide +kernel)

private def box19567_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram11_right.bind (run row19567Orientation.signs 20 0xa19791a4978397a18761a19797649783748376a176a487b374a1b3a78694a394a194849381939143))).map Grid.toRows)
private def box19567_13_gram13_run0 : Option (Grid 12) := box19567_13_gram13_run0Rows.map Grid.ofRows
private theorem box19567_13_gram13_run0_eq : (box19567_13_gram11_right.bind (run row19567Orientation.signs 20 0xa19791a4978397a18761a19797649783748376a176a487b374a1b3a78694a394a194849381939143)) = box19567_13_gram13_run0 := by decide +kernel

private theorem box19567_13_gram13_run : box19567_13_gram11_right.bind (run row19567Orientation.signs 20 0xa19791a4978397a18761a19797649783748376a176a487b374a1b3a78694a394a194849381939143) = box19567_13_gram13_run0 :=
  box19567_13_gram13_run0_eq

def box19567_13_gram13 : Tree 12 := .close 20 0xa19791a4978397a18761a19797649783748376a176a487b374a1b3a78694a394a194849381939143
private theorem box19567_13_gram13_checked : box19567_13_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram13_run (by decide +kernel)

def box19567_13_gram11 : Tree 12 := .split 10 0xa0514051a541a294a194a5649243914354325431 3 9 (140980850685605) box19567_13_gram12 box19567_13_gram13
private theorem box19567_13_gram11_checked : box19567_13_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box19567_13_gram11_run box19567_13_gram11_left_eq box19567_13_gram11_right_eq box19567_13_gram12_checked box19567_13_gram13_checked

private def box19567_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram10_right.bind (run row19567Orientation.signs 3 0xa2949243a041))).map Grid.toRows)
private def box19567_13_gram14_run0 : Option (Grid 12) := box19567_13_gram14_run0Rows.map Grid.ofRows
private theorem box19567_13_gram14_run0_eq : (box19567_13_gram10_right.bind (run row19567Orientation.signs 3 0xa2949243a041)) = box19567_13_gram14_run0 := by decide +kernel

private theorem box19567_13_gram14_run : box19567_13_gram10_right.bind (run row19567Orientation.signs 3 0xa2949243a041) = box19567_13_gram14_run0 :=
  box19567_13_gram14_run0_eq

private def box19567_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram14_run0 0 0 3 9 (140980850685605) false).map Grid.toRows)
private def box19567_13_gram14_left : Option (Grid 12) := box19567_13_gram14_leftRows.map Grid.ofRows
private theorem box19567_13_gram14_left_eq : splitChild? row19567Orientation.signs box19567_13_gram14_run0 0 0 3 9 (140980850685605) false = box19567_13_gram14_left := by decide +kernel

private def box19567_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram14_run0 0 0 3 9 (140980850685605) true).map Grid.toRows)
private def box19567_13_gram14_right : Option (Grid 12) := box19567_13_gram14_rightRows.map Grid.ofRows
private theorem box19567_13_gram14_right_eq : splitChild? row19567Orientation.signs box19567_13_gram14_run0 0 0 3 9 (140980850685605) true = box19567_13_gram14_right := by decide +kernel

private def box19567_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram14_left.bind (run row19567Orientation.signs 5 0x60525361a89463948493))).map Grid.toRows)
private def box19567_13_gram15_run0 : Option (Grid 12) := box19567_13_gram15_run0Rows.map Grid.ofRows
private theorem box19567_13_gram15_run0_eq : (box19567_13_gram14_left.bind (run row19567Orientation.signs 5 0x60525361a89463948493)) = box19567_13_gram15_run0 := by decide +kernel

private theorem box19567_13_gram15_run : box19567_13_gram14_left.bind (run row19567Orientation.signs 5 0x60525361a89463948493) = box19567_13_gram15_run0 :=
  box19567_13_gram15_run0_eq

private def box19567_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram15_run0 0 0 3 4 (95829129543431) false).map Grid.toRows)
private def box19567_13_gram15_left : Option (Grid 12) := box19567_13_gram15_leftRows.map Grid.ofRows
private theorem box19567_13_gram15_left_eq : splitChild? row19567Orientation.signs box19567_13_gram15_run0 0 0 3 4 (95829129543431) false = box19567_13_gram15_left := by decide +kernel

private def box19567_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram15_run0 0 0 3 4 (95829129543431) true).map Grid.toRows)
private def box19567_13_gram15_right : Option (Grid 12) := box19567_13_gram15_rightRows.map Grid.ofRows
private theorem box19567_13_gram15_right_eq : splitChild? row19567Orientation.signs box19567_13_gram15_run0 0 0 3 4 (95829129543431) true = box19567_13_gram15_right := by decide +kernel

private def box19567_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram15_left.bind (run row19567Orientation.signs 9 0x615353626532536132406394619491434031))).map Grid.toRows)
private def box19567_13_gram16_run0 : Option (Grid 12) := box19567_13_gram16_run0Rows.map Grid.ofRows
private theorem box19567_13_gram16_run0_eq : (box19567_13_gram15_left.bind (run row19567Orientation.signs 9 0x615353626532536132406394619491434031)) = box19567_13_gram16_run0 := by decide +kernel

private theorem box19567_13_gram16_run : box19567_13_gram15_left.bind (run row19567Orientation.signs 9 0x615353626532536132406394619491434031) = box19567_13_gram16_run0 :=
  box19567_13_gram16_run0_eq

def box19567_13_gram16 : Tree 12 := .close 9 0x615353626532536132406394619491434031
private theorem box19567_13_gram16_checked : box19567_13_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram16_run (by decide +kernel)

private def box19567_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram15_right.bind (run row19567Orientation.signs 26 0xa098a87387538543804353629062a04265325361543192a0a89084903240a296a39463946194a094609484939243914390434031))).map Grid.toRows)
private def box19567_13_gram17_run0 : Option (Grid 12) := box19567_13_gram17_run0Rows.map Grid.ofRows
private theorem box19567_13_gram17_run0_eq : (box19567_13_gram15_right.bind (run row19567Orientation.signs 26 0xa098a87387538543804353629062a04265325361543192a0a89084903240a296a39463946194a094609484939243914390434031)) = box19567_13_gram17_run0 := by decide +kernel

private theorem box19567_13_gram17_run : box19567_13_gram15_right.bind (run row19567Orientation.signs 26 0xa098a87387538543804353629062a04265325361543192a0a89084903240a296a39463946194a094609484939243914390434031) = box19567_13_gram17_run0 :=
  box19567_13_gram17_run0_eq

def box19567_13_gram17 : Tree 12 := .close 26 0xa098a87387538543804353629062a04265325361543192a0a89084903240a296a39463946194a094609484939243914390434031
private theorem box19567_13_gram17_checked : box19567_13_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram17_run (by decide +kernel)

def box19567_13_gram15 : Tree 12 := .split 5 0x60525361a89463948493 3 4 (95829129543431) box19567_13_gram16 box19567_13_gram17
private theorem box19567_13_gram15_checked : box19567_13_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box19567_13_gram15_run box19567_13_gram15_left_eq box19567_13_gram15_right_eq box19567_13_gram16_checked box19567_13_gram17_checked

private def box19567_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_13_gram18_run0 : Option (Grid 12) := box19567_13_gram18_run0Rows.map Grid.ofRows
private theorem box19567_13_gram18_run0_eq : (box19567_13_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_13_gram18_run0 := by decide +kernel

private theorem box19567_13_gram18_run : box19567_13_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_13_gram18_run0 :=
  box19567_13_gram18_run0_eq

private def box19567_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram18_run0 0 0 3 4 (95829129543431) false).map Grid.toRows)
private def box19567_13_gram18_left : Option (Grid 12) := box19567_13_gram18_leftRows.map Grid.ofRows
private theorem box19567_13_gram18_left_eq : splitChild? row19567Orientation.signs box19567_13_gram18_run0 0 0 3 4 (95829129543431) false = box19567_13_gram18_left := by decide +kernel

private def box19567_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram18_run0 0 0 3 4 (95829129543431) true).map Grid.toRows)
private def box19567_13_gram18_right : Option (Grid 12) := box19567_13_gram18_rightRows.map Grid.ofRows
private theorem box19567_13_gram18_right_eq : splitChild? row19567Orientation.signs box19567_13_gram18_run0 0 0 3 4 (95829129543431) true = box19567_13_gram18_right := by decide +kernel

private def box19567_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram18_left.bind (run row19567Orientation.signs 18 0xa098a87387538543536254325361a89084903240a39463946194a0949143904380434031))).map Grid.toRows)
private def box19567_13_gram19_run0 : Option (Grid 12) := box19567_13_gram19_run0Rows.map Grid.ofRows
private theorem box19567_13_gram19_run0_eq : (box19567_13_gram18_left.bind (run row19567Orientation.signs 18 0xa098a87387538543536254325361a89084903240a39463946194a0949143904380434031)) = box19567_13_gram19_run0 := by decide +kernel

private theorem box19567_13_gram19_run : box19567_13_gram18_left.bind (run row19567Orientation.signs 18 0xa098a87387538543536254325361a89084903240a39463946194a0949143904380434031) = box19567_13_gram19_run0 :=
  box19567_13_gram19_run0_eq

def box19567_13_gram19 : Tree 12 := .close 18 0xa098a87387538543536254325361a89084903240a39463946194a0949143904380434031
private theorem box19567_13_gram19_checked : box19567_13_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram19_run (by decide +kernel)

private def box19567_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram18_right.bind (run row19567Orientation.signs 10 0xa098a8738731a890a394a0948143904380434031))).map Grid.toRows)
private def box19567_13_gram20_run0 : Option (Grid 12) := box19567_13_gram20_run0Rows.map Grid.ofRows
private theorem box19567_13_gram20_run0_eq : (box19567_13_gram18_right.bind (run row19567Orientation.signs 10 0xa098a8738731a890a394a0948143904380434031)) = box19567_13_gram20_run0 := by decide +kernel

private theorem box19567_13_gram20_run : box19567_13_gram18_right.bind (run row19567Orientation.signs 10 0xa098a8738731a890a394a0948143904380434031) = box19567_13_gram20_run0 :=
  box19567_13_gram20_run0_eq

def box19567_13_gram20 : Tree 12 := .close 10 0xa098a8738731a890a394a0948143904380434031
private theorem box19567_13_gram20_checked : box19567_13_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram20_run (by decide +kernel)

def box19567_13_gram18 : Tree 12 := .split 2 0xa8948493 3 4 (95829129543431) box19567_13_gram19 box19567_13_gram20
private theorem box19567_13_gram18_checked : box19567_13_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box19567_13_gram18_run box19567_13_gram18_left_eq box19567_13_gram18_right_eq box19567_13_gram19_checked box19567_13_gram20_checked

def box19567_13_gram14 : Tree 12 := .split 3 0xa2949243a041 3 9 (140980850685605) box19567_13_gram15 box19567_13_gram18
private theorem box19567_13_gram14_checked : box19567_13_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box19567_13_gram14_run box19567_13_gram14_left_eq box19567_13_gram14_right_eq box19567_13_gram15_checked box19567_13_gram18_checked

def box19567_13_gram10 : Tree 12 := .split 1 0x9031 3 4 (74447340409643) box19567_13_gram11 box19567_13_gram14
private theorem box19567_13_gram10_checked : box19567_13_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box19567_13_gram10_run box19567_13_gram10_left_eq box19567_13_gram10_right_eq box19567_13_gram11_checked box19567_13_gram14_checked

private def box19567_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram9_right.bind (run row19567Orientation.signs 2 0x81939143))).map Grid.toRows)
private def box19567_13_gram21_run0 : Option (Grid 12) := box19567_13_gram21_run0Rows.map Grid.ofRows
private theorem box19567_13_gram21_run0_eq : (box19567_13_gram9_right.bind (run row19567Orientation.signs 2 0x81939143)) = box19567_13_gram21_run0 := by decide +kernel

private theorem box19567_13_gram21_run : box19567_13_gram9_right.bind (run row19567Orientation.signs 2 0x81939143) = box19567_13_gram21_run0 :=
  box19567_13_gram21_run0_eq

private def box19567_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram21_run0 0 0 3 4 (74447340409643) false).map Grid.toRows)
private def box19567_13_gram21_left : Option (Grid 12) := box19567_13_gram21_leftRows.map Grid.ofRows
private theorem box19567_13_gram21_left_eq : splitChild? row19567Orientation.signs box19567_13_gram21_run0 0 0 3 4 (74447340409643) false = box19567_13_gram21_left := by decide +kernel

private def box19567_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram21_run0 0 0 3 4 (74447340409643) true).map Grid.toRows)
private def box19567_13_gram21_right : Option (Grid 12) := box19567_13_gram21_rightRows.map Grid.ofRows
private theorem box19567_13_gram21_right_eq : splitChild? row19567Orientation.signs box19567_13_gram21_run0 0 0 3 4 (74447340409643) true = box19567_13_gram21_right := by decide +kernel

private def box19567_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram21_left.bind (run row19567Orientation.signs 25 0x9063637176a971a9978397a187618694976476a1849076a4978374a140519031a19461949143814390435432634184315431))).map Grid.toRows)
private def box19567_13_gram22_run0 : Option (Grid 12) := box19567_13_gram22_run0Rows.map Grid.ofRows
private theorem box19567_13_gram22_run0_eq : (box19567_13_gram21_left.bind (run row19567Orientation.signs 25 0x9063637176a971a9978397a187618694976476a1849076a4978374a140519031a19461949143814390435432634184315431)) = box19567_13_gram22_run0 := by decide +kernel

private theorem box19567_13_gram22_run : box19567_13_gram21_left.bind (run row19567Orientation.signs 25 0x9063637176a971a9978397a187618694976476a1849076a4978374a140519031a19461949143814390435432634184315431) = box19567_13_gram22_run0 :=
  box19567_13_gram22_run0_eq

def box19567_13_gram22 : Tree 12 := .close 25 0x9063637176a971a9978397a187618694976476a1849076a4978374a140519031a19461949143814390435432634184315431
private theorem box19567_13_gram22_checked : box19567_13_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram22_run (by decide +kernel)

private def box19567_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box19567_13_gram23_run0 : Option (Grid 12) := box19567_13_gram23_run0Rows.map Grid.ofRows
private theorem box19567_13_gram23_run0_eq : (box19567_13_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031)) = box19567_13_gram23_run0 := by decide +kernel

private theorem box19567_13_gram23_run : box19567_13_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031) = box19567_13_gram23_run0 :=
  box19567_13_gram23_run0_eq

private def box19567_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram23_run0 0 0 3 9 (186300274118917) false).map Grid.toRows)
private def box19567_13_gram23_left : Option (Grid 12) := box19567_13_gram23_leftRows.map Grid.ofRows
private theorem box19567_13_gram23_left_eq : splitChild? row19567Orientation.signs box19567_13_gram23_run0 0 0 3 9 (186300274118917) false = box19567_13_gram23_left := by decide +kernel

private def box19567_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram23_run0 0 0 3 9 (186300274118917) true).map Grid.toRows)
private def box19567_13_gram23_right : Option (Grid 12) := box19567_13_gram23_rightRows.map Grid.ofRows
private theorem box19567_13_gram23_right_eq : splitChild? row19567Orientation.signs box19567_13_gram23_run0 0 0 3 9 (186300274118917) true = box19567_13_gram23_right := by decide +kernel

private def box19567_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram23_left.bind (run row19567Orientation.signs 3 0xa89484939031))).map Grid.toRows)
private def box19567_13_gram24_run0 : Option (Grid 12) := box19567_13_gram24_run0Rows.map Grid.ofRows
private theorem box19567_13_gram24_run0_eq : (box19567_13_gram23_left.bind (run row19567Orientation.signs 3 0xa89484939031)) = box19567_13_gram24_run0 := by decide +kernel

private theorem box19567_13_gram24_run : box19567_13_gram23_left.bind (run row19567Orientation.signs 3 0xa89484939031) = box19567_13_gram24_run0 :=
  box19567_13_gram24_run0_eq

private def box19567_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram24_run0 0 0 3 4 (95829129543431) false).map Grid.toRows)
private def box19567_13_gram24_left : Option (Grid 12) := box19567_13_gram24_leftRows.map Grid.ofRows
private theorem box19567_13_gram24_left_eq : splitChild? row19567Orientation.signs box19567_13_gram24_run0 0 0 3 4 (95829129543431) false = box19567_13_gram24_left := by decide +kernel

private def box19567_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram24_run0 0 0 3 4 (95829129543431) true).map Grid.toRows)
private def box19567_13_gram24_right : Option (Grid 12) := box19567_13_gram24_rightRows.map Grid.ofRows
private theorem box19567_13_gram24_right_eq : splitChild? row19567Orientation.signs box19567_13_gram24_run0 0 0 3 4 (95829129543431) true = box19567_13_gram24_right := by decide +kernel

private def box19567_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram24_left.bind (run row19567Orientation.signs 24 0xa09790a4a0849783a87397a1708197a087a070a39783a87381438731a8908490a394a194a09491438143904380434031))).map Grid.toRows)
private def box19567_13_gram25_run0 : Option (Grid 12) := box19567_13_gram25_run0Rows.map Grid.ofRows
private theorem box19567_13_gram25_run0_eq : (box19567_13_gram24_left.bind (run row19567Orientation.signs 24 0xa09790a4a0849783a87397a1708197a087a070a39783a87381438731a8908490a394a194a09491438143904380434031)) = box19567_13_gram25_run0 := by decide +kernel

private theorem box19567_13_gram25_run : box19567_13_gram24_left.bind (run row19567Orientation.signs 24 0xa09790a4a0849783a87397a1708197a087a070a39783a87381438731a8908490a394a194a09491438143904380434031) = box19567_13_gram25_run0 :=
  box19567_13_gram25_run0_eq

def box19567_13_gram25 : Tree 12 := .close 24 0xa09790a4a0849783a87397a1708197a087a070a39783a87381438731a8908490a394a194a09491438143904380434031
private theorem box19567_13_gram25_checked : box19567_13_gram25.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram25_run (by decide +kernel)

private def box19567_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram24_right.bind (run row19567Orientation.signs 15 0x70a990a8a09870a39783a87370818731a890a394a0948143904380434031))).map Grid.toRows)
private def box19567_13_gram26_run0 : Option (Grid 12) := box19567_13_gram26_run0Rows.map Grid.ofRows
private theorem box19567_13_gram26_run0_eq : (box19567_13_gram24_right.bind (run row19567Orientation.signs 15 0x70a990a8a09870a39783a87370818731a890a394a0948143904380434031)) = box19567_13_gram26_run0 := by decide +kernel

private theorem box19567_13_gram26_run : box19567_13_gram24_right.bind (run row19567Orientation.signs 15 0x70a990a8a09870a39783a87370818731a890a394a0948143904380434031) = box19567_13_gram26_run0 :=
  box19567_13_gram26_run0_eq

def box19567_13_gram26 : Tree 12 := .close 15 0x70a990a8a09870a39783a87370818731a890a394a0948143904380434031
private theorem box19567_13_gram26_checked : box19567_13_gram26.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram26_run (by decide +kernel)

def box19567_13_gram24 : Tree 12 := .split 3 0xa89484939031 3 4 (95829129543431) box19567_13_gram25 box19567_13_gram26
private theorem box19567_13_gram24_checked : box19567_13_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box19567_13_gram24_run box19567_13_gram24_left_eq box19567_13_gram24_right_eq box19567_13_gram25_checked box19567_13_gram26_checked

private def box19567_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram23_right.bind (run row19567Orientation.signs 6 0x76a474a1a194849391439031))).map Grid.toRows)
private def box19567_13_gram27_run0 : Option (Grid 12) := box19567_13_gram27_run0Rows.map Grid.ofRows
private theorem box19567_13_gram27_run0_eq : (box19567_13_gram23_right.bind (run row19567Orientation.signs 6 0x76a474a1a194849391439031)) = box19567_13_gram27_run0 := by decide +kernel

private theorem box19567_13_gram27_run : box19567_13_gram23_right.bind (run row19567Orientation.signs 6 0x76a474a1a194849391439031) = box19567_13_gram27_run0 :=
  box19567_13_gram27_run0_eq

private def box19567_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram27_run0 0 0 3 4 (95829129543431) false).map Grid.toRows)
private def box19567_13_gram27_left : Option (Grid 12) := box19567_13_gram27_leftRows.map Grid.ofRows
private theorem box19567_13_gram27_left_eq : splitChild? row19567Orientation.signs box19567_13_gram27_run0 0 0 3 4 (95829129543431) false = box19567_13_gram27_left := by decide +kernel

private def box19567_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram27_run0 0 0 3 4 (95829129543431) true).map Grid.toRows)
private def box19567_13_gram27_right : Option (Grid 12) := box19567_13_gram27_rightRows.map Grid.ofRows
private theorem box19567_13_gram27_right_eq : splitChild? row19567Orientation.signs box19567_13_gram27_run0 0 0 3 4 (95829129543431) true = box19567_13_gram27_right := by decide +kernel

private def box19567_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram27_left.bind (run row19567Orientation.signs 17 0xa19771a497837483876397a1876186949764978376a184906394a194914390438043))).map Grid.toRows)
private def box19567_13_gram28_run0 : Option (Grid 12) := box19567_13_gram28_run0Rows.map Grid.ofRows
private theorem box19567_13_gram28_run0_eq : (box19567_13_gram27_left.bind (run row19567Orientation.signs 17 0xa19771a497837483876397a1876186949764978376a184906394a194914390438043)) = box19567_13_gram28_run0 := by decide +kernel

private theorem box19567_13_gram28_run : box19567_13_gram27_left.bind (run row19567Orientation.signs 17 0xa19771a497837483876397a1876186949764978376a184906394a194914390438043) = box19567_13_gram28_run0 :=
  box19567_13_gram28_run0_eq

def box19567_13_gram28 : Tree 12 := .close 17 0xa19771a497837483876397a1876186949764978376a184906394a194914390438043
private theorem box19567_13_gram28_checked : box19567_13_gram28.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram28_run (by decide +kernel)

private def box19567_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram27_right.bind (run row19567Orientation.signs 31 0x76217230213076a970a990a8a098a8649783a87397a17081876186949764978374837263814376a184903240a3946394a1946194a0949143904380434031))).map Grid.toRows)
private def box19567_13_gram29_run0 : Option (Grid 12) := box19567_13_gram29_run0Rows.map Grid.ofRows
private theorem box19567_13_gram29_run0_eq : (box19567_13_gram27_right.bind (run row19567Orientation.signs 31 0x76217230213076a970a990a8a098a8649783a87397a17081876186949764978374837263814376a184903240a3946394a1946194a0949143904380434031)) = box19567_13_gram29_run0 := by decide +kernel

private theorem box19567_13_gram29_run : box19567_13_gram27_right.bind (run row19567Orientation.signs 31 0x76217230213076a970a990a8a098a8649783a87397a17081876186949764978374837263814376a184903240a3946394a1946194a0949143904380434031) = box19567_13_gram29_run0 :=
  box19567_13_gram29_run0_eq

def box19567_13_gram29 : Tree 12 := .close 31 0x76217230213076a970a990a8a098a8649783a87397a17081876186949764978374837263814376a184903240a3946394a1946194a0949143904380434031
private theorem box19567_13_gram29_checked : box19567_13_gram29.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram29_run (by decide +kernel)

def box19567_13_gram27 : Tree 12 := .split 6 0x76a474a1a194849391439031 3 4 (95829129543431) box19567_13_gram28 box19567_13_gram29
private theorem box19567_13_gram27_checked : box19567_13_gram27.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box19567_13_gram27_run box19567_13_gram27_left_eq box19567_13_gram27_right_eq box19567_13_gram28_checked box19567_13_gram29_checked

def box19567_13_gram23 : Tree 12 := .split 2 0xa0414031 3 9 (186300274118917) box19567_13_gram24 box19567_13_gram27
private theorem box19567_13_gram23_checked : box19567_13_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box19567_13_gram23_run box19567_13_gram23_left_eq box19567_13_gram23_right_eq box19567_13_gram24_checked box19567_13_gram27_checked

def box19567_13_gram21 : Tree 12 := .split 2 0x81939143 3 4 (74447340409643) box19567_13_gram22 box19567_13_gram23
private theorem box19567_13_gram21_checked : box19567_13_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box19567_13_gram21_run box19567_13_gram21_left_eq box19567_13_gram21_right_eq box19567_13_gram22_checked box19567_13_gram23_checked

def box19567_13_gram9 : Tree 12 := .split 0 0x0 3 9 (163640562402261) box19567_13_gram10 box19567_13_gram21
private theorem box19567_13_gram9_checked : box19567_13_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box19567_13_gram9_run box19567_13_gram9_left_eq box19567_13_gram9_right_eq box19567_13_gram10_checked box19567_13_gram21_checked

private theorem box19567_13_gram30_run : box19567_13_gram8_right.bind (run row19567Orientation.signs 0 0x0) = box19567_13_gram8_right :=
  run_from_zero row19567Orientation.signs 0 box19567_13_gram8_right

private def box19567_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram8_right 0 0 3 9 (163640562402261) false).map Grid.toRows)
private def box19567_13_gram30_left : Option (Grid 12) := box19567_13_gram30_leftRows.map Grid.ofRows
private theorem box19567_13_gram30_left_eq : splitChild? row19567Orientation.signs box19567_13_gram8_right 0 0 3 9 (163640562402261) false = box19567_13_gram30_left := by decide +kernel

private def box19567_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram8_right 0 0 3 9 (163640562402261) true).map Grid.toRows)
private def box19567_13_gram30_right : Option (Grid 12) := box19567_13_gram30_rightRows.map Grid.ofRows
private theorem box19567_13_gram30_right_eq : splitChild? row19567Orientation.signs box19567_13_gram8_right 0 0 3 9 (163640562402261) true = box19567_13_gram30_right := by decide +kernel

private def box19567_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram30_left.bind (run row19567Orientation.signs 14 0x90a2a042a296926492a3a263903163a96394a0434231403143a9a394))).map Grid.toRows)
private def box19567_13_gram31_run0 : Option (Grid 12) := box19567_13_gram31_run0Rows.map Grid.ofRows
private theorem box19567_13_gram31_run0_eq : (box19567_13_gram30_left.bind (run row19567Orientation.signs 14 0x90a2a042a296926492a3a263903163a96394a0434231403143a9a394)) = box19567_13_gram31_run0 := by decide +kernel

private theorem box19567_13_gram31_run : box19567_13_gram30_left.bind (run row19567Orientation.signs 14 0x90a2a042a296926492a3a263903163a96394a0434231403143a9a394) = box19567_13_gram31_run0 :=
  box19567_13_gram31_run0_eq

private def box19567_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram31_run0 0 0 3 4 (147494677121162) false).map Grid.toRows)
private def box19567_13_gram31_left : Option (Grid 12) := box19567_13_gram31_leftRows.map Grid.ofRows
private theorem box19567_13_gram31_left_eq : splitChild? row19567Orientation.signs box19567_13_gram31_run0 0 0 3 4 (147494677121162) false = box19567_13_gram31_left := by decide +kernel

private def box19567_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram31_run0 0 0 3 4 (147494677121162) true).map Grid.toRows)
private def box19567_13_gram31_right : Option (Grid 12) := box19567_13_gram31_rightRows.map Grid.ofRows
private theorem box19567_13_gram31_right_eq : splitChild? row19567Orientation.signs box19567_13_gram31_run0 0 0 3 4 (147494677121162) true = box19567_13_gram31_right := by decide +kernel

private def box19567_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram31_left.bind (run row19567Orientation.signs 32 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052a04260428691976187314231502132402130a29676a491a46194a174926472538143214374a24231849032407230213070a99764a2649783748397537253956290626052a042604287314231502132402130a29676a491a48694a1749264814321434231849032407430213090a4a0946094914390437043a042653240313240))).map Grid.toRows)
private def box19567_13_gram32_run0 : Option (Grid 12) := box19567_13_gram32_run0Rows.map Grid.ofRows
private theorem box19567_13_gram32_run0_eq : (box19567_13_gram31_left.bind (run row19567Orientation.signs 32 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052a04260428691976187314231502132402130a29676a491a46194a174926472538143214374a24231849032407230213070a99764a2649783748397537253956290626052a042604287314231502132402130a29676a491a48694a1749264814321434231849032407430213090a4a0946094914390437043a042653240313240)) = box19567_13_gram32_run0 := by decide +kernel

private def box19567_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram32_run0.bind (run row19567Orientation.signs 32 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052a04260428691976187314231502132402130a29676a491a46194a174926472538143214374a24231849032407230213070a99764a26497837483975372539562))).map Grid.toRows)
private def box19567_13_gram32_run32 : Option (Grid 12) := box19567_13_gram32_run32Rows.map Grid.ofRows
private theorem box19567_13_gram32_run32_eq : (box19567_13_gram32_run0.bind (run row19567Orientation.signs 32 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052a04260428691976187314231502132402130a29676a491a46194a174926472538143214374a24231849032407230213070a99764a26497837483975372539562)) = box19567_13_gram32_run32 := by decide +kernel

private def box19567_13_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram32_run32.bind (run row19567Orientation.signs 32 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052))).map Grid.toRows)
private def box19567_13_gram32_run64 : Option (Grid 12) := box19567_13_gram32_run64Rows.map Grid.ofRows
private theorem box19567_13_gram32_run64_eq : (box19567_13_gram32_run32.bind (run row19567Orientation.signs 32 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052)) = box19567_13_gram32_run64 := by decide +kernel

private def box19567_13_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram32_run64.bind (run row19567Orientation.signs 26 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a6))).map Grid.toRows)
private def box19567_13_gram32_run96 : Option (Grid 12) := box19567_13_gram32_run96Rows.map Grid.ofRows
private theorem box19567_13_gram32_run96_eq : (box19567_13_gram32_run64.bind (run row19567Orientation.signs 26 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a6)) = box19567_13_gram32_run96 := by decide +kernel

private theorem box19567_13_gram32_run : box19567_13_gram31_left.bind (run row19567Orientation.signs 122 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052a04260428691976187314231502132402130a29676a491a46194a174926472538143214374a24231849032407230213070a99764a2649783748397537253956290626052a042604287314231502132402130a29676a491a48694a1749264814321434231849032407430213090a4a0946094914390437043a042653240313240) = box19567_13_gram32_run96 :=
  run_from_eq row19567Orientation.signs 32 90 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052a04260428691976187314231502132402130a29676a491a46194a174926472538143214374a24231849032407230213070a99764a2649783748397537253956290626052a042604287314231502132402130a29676a491a48694a1749264814321434231849032407430213090a4a0946094914390437043a042653240313240 box19567_13_gram32_run0_eq (run_from_eq row19567Orientation.signs 32 58 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052a04260428691976187314231502132402130a29676a491a46194a174926472538143214374a24231849032407230213070a99764a26497837483975372539562 box19567_13_gram32_run32_eq (run_from_eq row19567Orientation.signs 32 26 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052 box19567_13_gram32_run64_eq (box19567_13_gram32_run96_eq)))

def box19567_13_gram32 : Tree 12 := .close 122 0xa97676a49783874076a974a997a676a476949764978374a2876172a972a6a29676a461949264978374a2869187614231213072a676a491a46194a174814374a272a972a6a29676a491a4a17497649264978374a287614231849032407230213070a9a29676a4619492649783725374a290626052a04260428691976187314231502132402130a29676a491a46194a174926472538143214374a24231849032407230213070a99764a2649783748397537253956290626052a042604287314231502132402130a29676a491a48694a1749264814321434231849032407430213090a4a0946094914390437043a042653240313240
private theorem box19567_13_gram32_checked : box19567_13_gram32.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram32_run (by decide +kernel)

private def box19567_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram31_right.bind (run row19567Orientation.signs 8 0x43212130321021a4a194a26491434231))).map Grid.toRows)
private def box19567_13_gram33_run0 : Option (Grid 12) := box19567_13_gram33_run0Rows.map Grid.ofRows
private theorem box19567_13_gram33_run0_eq : (box19567_13_gram31_right.bind (run row19567Orientation.signs 8 0x43212130321021a4a194a26491434231)) = box19567_13_gram33_run0 := by decide +kernel

private theorem box19567_13_gram33_run : box19567_13_gram31_right.bind (run row19567Orientation.signs 8 0x43212130321021a4a194a26491434231) = box19567_13_gram33_run0 :=
  box19567_13_gram33_run0_eq

def box19567_13_gram33 : Tree 12 := .close 8 0x43212130321021a4a194a26491434231
private theorem box19567_13_gram33_checked : box19567_13_gram33.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram33_run (by decide +kernel)

def box19567_13_gram31 : Tree 12 := .split 14 0x90a2a042a296926492a3a263903163a96394a0434231403143a9a394 3 4 (147494677121162) box19567_13_gram32 box19567_13_gram33
private theorem box19567_13_gram31_checked : box19567_13_gram31.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box19567_13_gram31_run box19567_13_gram31_left_eq box19567_13_gram31_right_eq box19567_13_gram32_checked box19567_13_gram33_checked

private def box19567_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram30_right.bind (run row19567Orientation.signs 2 0x43a9a394))).map Grid.toRows)
private def box19567_13_gram34_run0 : Option (Grid 12) := box19567_13_gram34_run0Rows.map Grid.ofRows
private theorem box19567_13_gram34_run0_eq : (box19567_13_gram30_right.bind (run row19567Orientation.signs 2 0x43a9a394)) = box19567_13_gram34_run0 := by decide +kernel

private theorem box19567_13_gram34_run : box19567_13_gram30_right.bind (run row19567Orientation.signs 2 0x43a9a394) = box19567_13_gram34_run0 :=
  box19567_13_gram34_run0_eq

private def box19567_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram34_run0 0 0 3 4 (155181474133022) false).map Grid.toRows)
private def box19567_13_gram34_left : Option (Grid 12) := box19567_13_gram34_leftRows.map Grid.ofRows
private theorem box19567_13_gram34_left_eq : splitChild? row19567Orientation.signs box19567_13_gram34_run0 0 0 3 4 (155181474133022) false = box19567_13_gram34_left := by decide +kernel

private def box19567_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram34_run0 0 0 3 4 (155181474133022) true).map Grid.toRows)
private def box19567_13_gram34_right : Option (Grid 12) := box19567_13_gram34_rightRows.map Grid.ofRows
private theorem box19567_13_gram34_right_eq : splitChild? row19567Orientation.signs box19567_13_gram34_run0 0 0 3 4 (155181474133022) true = box19567_13_gram34_right := by decide +kernel

private def box19567_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram34_left.bind (run row19567Orientation.signs 26 0x814390a2a042a296926492a4a26442312130a2969243423132402130423132402130a263423160313240a89463948493a0414031))).map Grid.toRows)
private def box19567_13_gram35_run0 : Option (Grid 12) := box19567_13_gram35_run0Rows.map Grid.ofRows
private theorem box19567_13_gram35_run0_eq : (box19567_13_gram34_left.bind (run row19567Orientation.signs 26 0x814390a2a042a296926492a4a26442312130a2969243423132402130423132402130a263423160313240a89463948493a0414031)) = box19567_13_gram35_run0 := by decide +kernel

private theorem box19567_13_gram35_run : box19567_13_gram34_left.bind (run row19567Orientation.signs 26 0x814390a2a042a296926492a4a26442312130a2969243423132402130423132402130a263423160313240a89463948493a0414031) = box19567_13_gram35_run0 :=
  box19567_13_gram35_run0_eq

private def box19567_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram35_run0 0 0 3 9 (186300274118917) false).map Grid.toRows)
private def box19567_13_gram35_left : Option (Grid 12) := box19567_13_gram35_leftRows.map Grid.ofRows
private theorem box19567_13_gram35_left_eq : splitChild? row19567Orientation.signs box19567_13_gram35_run0 0 0 3 9 (186300274118917) false = box19567_13_gram35_left := by decide +kernel

private def box19567_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram35_run0 0 0 3 9 (186300274118917) true).map Grid.toRows)
private def box19567_13_gram35_right : Option (Grid 12) := box19567_13_gram35_rightRows.map Grid.ofRows
private theorem box19567_13_gram35_right_eq : splitChild? row19567Orientation.signs box19567_13_gram35_run0 0 0 3 9 (186300274118917) true = box19567_13_gram35_right := by decide +kernel

private def box19567_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram35_left.bind (run row19567Orientation.signs 3 0x213084933240))).map Grid.toRows)
private def box19567_13_gram36_run0 : Option (Grid 12) := box19567_13_gram36_run0Rows.map Grid.ofRows
private theorem box19567_13_gram36_run0_eq : (box19567_13_gram35_left.bind (run row19567Orientation.signs 3 0x213084933240)) = box19567_13_gram36_run0 := by decide +kernel

private theorem box19567_13_gram36_run : box19567_13_gram35_left.bind (run row19567Orientation.signs 3 0x213084933240) = box19567_13_gram36_run0 :=
  box19567_13_gram36_run0_eq

private def box19567_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram36_run0 0 0 3 4 (136196196405120) false).map Grid.toRows)
private def box19567_13_gram36_left : Option (Grid 12) := box19567_13_gram36_leftRows.map Grid.ofRows
private theorem box19567_13_gram36_left_eq : splitChild? row19567Orientation.signs box19567_13_gram36_run0 0 0 3 4 (136196196405120) false = box19567_13_gram36_left := by decide +kernel

private def box19567_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram36_run0 0 0 3 4 (136196196405120) true).map Grid.toRows)
private def box19567_13_gram36_right : Option (Grid 12) := box19567_13_gram36_rightRows.map Grid.ofRows
private theorem box19567_13_gram36_right_eq : splitChild? row19567Orientation.signs box19567_13_gram36_run0 0 0 3 4 (136196196405120) true = box19567_13_gram36_right := by decide +kernel

private def box19567_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram36_left.bind (run row19567Orientation.signs 7 0xa398a8738731a890a39481439043))).map Grid.toRows)
private def box19567_13_gram37_run0 : Option (Grid 12) := box19567_13_gram37_run0Rows.map Grid.ofRows
private theorem box19567_13_gram37_run0_eq : (box19567_13_gram36_left.bind (run row19567Orientation.signs 7 0xa398a8738731a890a39481439043)) = box19567_13_gram37_run0 := by decide +kernel

private theorem box19567_13_gram37_run : box19567_13_gram36_left.bind (run row19567Orientation.signs 7 0xa398a8738731a890a39481439043) = box19567_13_gram37_run0 :=
  box19567_13_gram37_run0_eq

def box19567_13_gram37 : Tree 12 := .close 7 0xa398a8738731a890a39481439043
private theorem box19567_13_gram37_checked : box19567_13_gram37.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram37_run (by decide +kernel)

private def box19567_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram36_right.bind (run row19567Orientation.signs 11 0x40626042603242314031432121303210639421433241))).map Grid.toRows)
private def box19567_13_gram38_run0 : Option (Grid 12) := box19567_13_gram38_run0Rows.map Grid.ofRows
private theorem box19567_13_gram38_run0_eq : (box19567_13_gram36_right.bind (run row19567Orientation.signs 11 0x40626042603242314031432121303210639421433241)) = box19567_13_gram38_run0 := by decide +kernel

private theorem box19567_13_gram38_run : box19567_13_gram36_right.bind (run row19567Orientation.signs 11 0x40626042603242314031432121303210639421433241) = box19567_13_gram38_run0 :=
  box19567_13_gram38_run0_eq

def box19567_13_gram38 : Tree 12 := .close 11 0x40626042603242314031432121303210639421433241
private theorem box19567_13_gram38_checked : box19567_13_gram38.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram38_run (by decide +kernel)

def box19567_13_gram36 : Tree 12 := .split 3 0x213084933240 3 4 (136196196405120) box19567_13_gram37 box19567_13_gram38
private theorem box19567_13_gram36_checked : box19567_13_gram36.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box19567_13_gram36_run box19567_13_gram36_left_eq box19567_13_gram36_right_eq box19567_13_gram37_checked box19567_13_gram38_checked

private def box19567_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram35_right.bind (run row19567Orientation.signs 13 0xa0428731a2969264975381439562423121306394849370813240))).map Grid.toRows)
private def box19567_13_gram39_run0 : Option (Grid 12) := box19567_13_gram39_run0Rows.map Grid.ofRows
private theorem box19567_13_gram39_run0_eq : (box19567_13_gram35_right.bind (run row19567Orientation.signs 13 0xa0428731a2969264975381439562423121306394849370813240)) = box19567_13_gram39_run0 := by decide +kernel

private theorem box19567_13_gram39_run : box19567_13_gram35_right.bind (run row19567Orientation.signs 13 0xa0428731a2969264975381439562423121306394849370813240) = box19567_13_gram39_run0 :=
  box19567_13_gram39_run0_eq

private def box19567_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram39_run0 0 0 3 4 (136196196405120) false).map Grid.toRows)
private def box19567_13_gram39_left : Option (Grid 12) := box19567_13_gram39_leftRows.map Grid.ofRows
private theorem box19567_13_gram39_left_eq : splitChild? row19567Orientation.signs box19567_13_gram39_run0 0 0 3 4 (136196196405120) false = box19567_13_gram39_left := by decide +kernel

private def box19567_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_13_gram39_run0 0 0 3 4 (136196196405120) true).map Grid.toRows)
private def box19567_13_gram39_right : Option (Grid 12) := box19567_13_gram39_rightRows.map Grid.ofRows
private theorem box19567_13_gram39_right_eq : splitChild? row19567Orientation.signs box19567_13_gram39_run0 0 0 3 4 (136196196405120) true = box19567_13_gram39_right := by decide +kernel

private def box19567_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram39_left.bind (run row19567Orientation.signs 18 0xa37272a172a0324072302130a32070a9a194a09490649783914321439043603240313240))).map Grid.toRows)
private def box19567_13_gram40_run0 : Option (Grid 12) := box19567_13_gram40_run0Rows.map Grid.ofRows
private theorem box19567_13_gram40_run0_eq : (box19567_13_gram39_left.bind (run row19567Orientation.signs 18 0xa37272a172a0324072302130a32070a9a194a09490649783914321439043603240313240)) = box19567_13_gram40_run0 := by decide +kernel

private theorem box19567_13_gram40_run : box19567_13_gram39_left.bind (run row19567Orientation.signs 18 0xa37272a172a0324072302130a32070a9a194a09490649783914321439043603240313240) = box19567_13_gram40_run0 :=
  box19567_13_gram40_run0_eq

def box19567_13_gram40 : Tree 12 := .close 18 0xa37272a172a0324072302130a32070a9a194a09490649783914321439043603240313240
private theorem box19567_13_gram40_checked : box19567_13_gram40.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box19567_13_gram40_run (by decide +kernel)

private def box19567_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram39_right.bind (run row19567Orientation.signs 5 0x20646042603242314031))).map Grid.toRows)
private def box19567_13_gram41_run0 : Option (Grid 12) := box19567_13_gram41_run0Rows.map Grid.ofRows
private theorem box19567_13_gram41_run0_eq : (box19567_13_gram39_right.bind (run row19567Orientation.signs 5 0x20646042603242314031)) = box19567_13_gram41_run0 := by decide +kernel

private theorem box19567_13_gram41_run : box19567_13_gram39_right.bind (run row19567Orientation.signs 5 0x20646042603242314031) = box19567_13_gram41_run0 :=
  box19567_13_gram41_run0_eq

def box19567_13_gram41 : Tree 12 := .close 5 0x20646042603242314031
private theorem box19567_13_gram41_checked : box19567_13_gram41.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram41_run (by decide +kernel)

def box19567_13_gram39 : Tree 12 := .split 13 0xa0428731a2969264975381439562423121306394849370813240 3 4 (136196196405120) box19567_13_gram40 box19567_13_gram41
private theorem box19567_13_gram39_checked : box19567_13_gram39.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box19567_13_gram39_run box19567_13_gram39_left_eq box19567_13_gram39_right_eq box19567_13_gram40_checked box19567_13_gram41_checked

def box19567_13_gram35 : Tree 12 := .split 26 0x814390a2a042a296926492a4a26442312130a2969243423132402130423132402130a263423160313240a89463948493a0414031 3 9 (186300274118917) box19567_13_gram36 box19567_13_gram39
private theorem box19567_13_gram35_checked : box19567_13_gram35.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box19567_13_gram35_run box19567_13_gram35_left_eq box19567_13_gram35_right_eq box19567_13_gram36_checked box19567_13_gram39_checked

private def box19567_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram34_right.bind (run row19567Orientation.signs 32 0xa398a873a3423241423132a0a89021303210a29621a4a894a2649264a04343a29062a342a0426042a1324231403132a084902130a29692642153a04343a29062a342a042603242316031403132a063a9a29663949264a04343a2a342a04242314031a2969264849343a292a4a264a26363a9a39463944231))).map Grid.toRows)
private def box19567_13_gram42_run0 : Option (Grid 12) := box19567_13_gram42_run0Rows.map Grid.ofRows
private theorem box19567_13_gram42_run0_eq : (box19567_13_gram34_right.bind (run row19567Orientation.signs 32 0xa398a873a3423241423132a0a89021303210a29621a4a894a2649264a04343a29062a342a0426042a1324231403132a084902130a29692642153a04343a29062a342a042603242316031403132a063a9a29663949264a04343a2a342a04242314031a2969264849343a292a4a264a26363a9a39463944231)) = box19567_13_gram42_run0 := by decide +kernel

private def box19567_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_13_gram42_run0.bind (run row19567Orientation.signs 28 0xa398a873a3423241423132a0a89021303210a29621a4a894a2649264a04343a29062a342a0426042a1324231403132a084902130a2969264))).map Grid.toRows)
private def box19567_13_gram42_run32 : Option (Grid 12) := box19567_13_gram42_run32Rows.map Grid.ofRows
private theorem box19567_13_gram42_run32_eq : (box19567_13_gram42_run0.bind (run row19567Orientation.signs 28 0xa398a873a3423241423132a0a89021303210a29621a4a894a2649264a04343a29062a342a0426042a1324231403132a084902130a2969264)) = box19567_13_gram42_run32 := by decide +kernel

private theorem box19567_13_gram42_run : box19567_13_gram34_right.bind (run row19567Orientation.signs 60 0xa398a873a3423241423132a0a89021303210a29621a4a894a2649264a04343a29062a342a0426042a1324231403132a084902130a29692642153a04343a29062a342a042603242316031403132a063a9a29663949264a04343a2a342a04242314031a2969264849343a292a4a264a26363a9a39463944231) = box19567_13_gram42_run32 :=
  run_from_eq row19567Orientation.signs 32 28 0xa398a873a3423241423132a0a89021303210a29621a4a894a2649264a04343a29062a342a0426042a1324231403132a084902130a29692642153a04343a29062a342a042603242316031403132a063a9a29663949264a04343a2a342a04242314031a2969264849343a292a4a264a26363a9a39463944231 box19567_13_gram42_run0_eq (box19567_13_gram42_run32_eq)

def box19567_13_gram42 : Tree 12 := .close 60 0xa398a873a3423241423132a0a89021303210a29621a4a894a2649264a04343a29062a342a0426042a1324231403132a084902130a29692642153a04343a29062a342a042603242316031403132a063a9a29663949264a04343a2a342a04242314031a2969264849343a292a4a264a26363a9a39463944231
private theorem box19567_13_gram42_checked : box19567_13_gram42.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box19567_13_gram42_run (by decide +kernel)

def box19567_13_gram34 : Tree 12 := .split 2 0x43a9a394 3 4 (155181474133022) box19567_13_gram35 box19567_13_gram42
private theorem box19567_13_gram34_checked : box19567_13_gram34.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box19567_13_gram34_run box19567_13_gram34_left_eq box19567_13_gram34_right_eq box19567_13_gram35_checked box19567_13_gram42_checked

def box19567_13_gram30 : Tree 12 := .split 0 0x0 3 9 (163640562402261) box19567_13_gram31 box19567_13_gram34
private theorem box19567_13_gram30_checked : box19567_13_gram30.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box19567_13_gram30_run box19567_13_gram30_left_eq box19567_13_gram30_right_eq box19567_13_gram31_checked box19567_13_gram34_checked

def box19567_13_gram8 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 3 4 (117210918677219) box19567_13_gram9 box19567_13_gram30
private theorem box19567_13_gram8_checked : box19567_13_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_13_gram8_run box19567_13_gram8_left_eq box19567_13_gram8_right_eq box19567_13_gram9_checked box19567_13_gram30_checked

def box19567_13_gram0 : Tree 12 := .split 16 0x21532130321021532130321021532130321091a4a1742153ba71635132512130 3 9 (118321138968950) box19567_13_gram1 box19567_13_gram8
private theorem box19567_13_gram0_checked : box19567_13_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_13_start = true :=
  Tree.checkToFrom_split_eq box19567_13_gram0_run box19567_13_gram0_left_eq box19567_13_gram0_right_eq box19567_13_gram1_checked box19567_13_gram8_checked

def box19567_13 : CoherenceTree 12 := .box box19567_13_gram0

theorem box19567_13_checked : box19567_13.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box19567_13_gram0)
    box19567_13_start_eq box19567_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
