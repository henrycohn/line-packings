module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box19567_0_start : Option (Grid 12) := box19567_0_startRows.map Grid.ofRows
private theorem box19567_0_start_eq : (some (angleStart row19567Pattern row19567Cuts (203787883138514, 204157319045446))) = box19567_0_start := by decide +kernel

private def box19567_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_start.bind (run row19567Orientation.signs 7 0x2130321021533210a17421536351))).map Grid.toRows)
private def box19567_0_gram0_run0 : Option (Grid 12) := box19567_0_gram0_run0Rows.map Grid.ofRows
private theorem box19567_0_gram0_run0_eq : (box19567_0_start.bind (run row19567Orientation.signs 7 0x2130321021533210a17421536351)) = box19567_0_gram0_run0 := by decide +kernel

private theorem box19567_0_gram0_run : box19567_0_start.bind (run row19567Orientation.signs 7 0x2130321021533210a17421536351) = box19567_0_gram0_run0 :=
  box19567_0_gram0_run0_eq

private def box19567_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram0_run0 0 0 3 9 (108883598559678) false).map Grid.toRows)
private def box19567_0_gram0_left : Option (Grid 12) := box19567_0_gram0_leftRows.map Grid.ofRows
private theorem box19567_0_gram0_left_eq : splitChild? row19567Orientation.signs box19567_0_gram0_run0 0 0 3 9 (108883598559678) false = box19567_0_gram0_left := by decide +kernel

private def box19567_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram0_run0 0 0 3 9 (108883598559678) true).map Grid.toRows)
private def box19567_0_gram0_right : Option (Grid 12) := box19567_0_gram0_rightRows.map Grid.ofRows
private theorem box19567_0_gram0_right_eq : splitChild? row19567Orientation.signs box19567_0_gram0_run0 0 0 3 9 (108883598559678) true = box19567_0_gram0_right := by decide +kernel

private def box19567_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram0_left.bind (run row19567Orientation.signs 9 0x6394a294924343212130321043a921533210))).map Grid.toRows)
private def box19567_0_gram1_run0 : Option (Grid 12) := box19567_0_gram1_run0Rows.map Grid.ofRows
private theorem box19567_0_gram1_run0_eq : (box19567_0_gram0_left.bind (run row19567Orientation.signs 9 0x6394a294924343212130321043a921533210)) = box19567_0_gram1_run0 := by decide +kernel

private theorem box19567_0_gram1_run : box19567_0_gram0_left.bind (run row19567Orientation.signs 9 0x6394a294924343212130321043a921533210) = box19567_0_gram1_run0 :=
  box19567_0_gram1_run0_eq

private def box19567_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram1_run0 0 0 3 4 (69808550783892) false).map Grid.toRows)
private def box19567_0_gram1_left : Option (Grid 12) := box19567_0_gram1_leftRows.map Grid.ofRows
private theorem box19567_0_gram1_left_eq : splitChild? row19567Orientation.signs box19567_0_gram1_run0 0 0 3 4 (69808550783892) false = box19567_0_gram1_left := by decide +kernel

private def box19567_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram1_run0 0 0 3 4 (69808550783892) true).map Grid.toRows)
private def box19567_0_gram1_right : Option (Grid 12) := box19567_0_gram1_rightRows.map Grid.ofRows
private theorem box19567_0_gram1_right_eq : splitChild? row19567Orientation.signs box19567_0_gram1_run0 0 0 3 4 (69808550783892) true = box19567_0_gram1_right := by decide +kernel

private def box19567_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram1_left.bind (run row19567Orientation.signs 16 0xa932a26192613251a32121303210a16491646153215353625361639465323240))).map Grid.toRows)
private def box19567_0_gram2_run0 : Option (Grid 12) := box19567_0_gram2_run0Rows.map Grid.ofRows
private theorem box19567_0_gram2_run0_eq : (box19567_0_gram1_left.bind (run row19567Orientation.signs 16 0xa932a26192613251a32121303210a16491646153215353625361639465323240)) = box19567_0_gram2_run0 := by decide +kernel

private theorem box19567_0_gram2_run : box19567_0_gram1_left.bind (run row19567Orientation.signs 16 0xa932a26192613251a32121303210a16491646153215353625361639465323240) = box19567_0_gram2_run0 :=
  box19567_0_gram2_run0_eq

def box19567_0_gram2 : Tree 12 := .close 16 0xa932a26192613251a32121303210a16491646153215353625361639465323240
private theorem box19567_0_gram2_checked : box19567_0_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box19567_0_gram2_run (by decide +kernel)

private def box19567_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram1_right.bind (run row19567Orientation.signs 4 0x312032a9a296a394))).map Grid.toRows)
private def box19567_0_gram3_run0 : Option (Grid 12) := box19567_0_gram3_run0Rows.map Grid.ofRows
private theorem box19567_0_gram3_run0_eq : (box19567_0_gram1_right.bind (run row19567Orientation.signs 4 0x312032a9a296a394)) = box19567_0_gram3_run0 := by decide +kernel

private theorem box19567_0_gram3_run : box19567_0_gram1_right.bind (run row19567Orientation.signs 4 0x312032a9a296a394) = box19567_0_gram3_run0 :=
  box19567_0_gram3_run0_eq

def box19567_0_gram3 : Tree 12 := .close 4 0x312032a9a296a394
private theorem box19567_0_gram3_checked : box19567_0_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_0_gram3_run (by decide +kernel)

def box19567_0_gram1 : Tree 12 := .split 9 0x6394a294924343212130321043a921533210 3 4 (69808550783892) box19567_0_gram2 box19567_0_gram3
private theorem box19567_0_gram1_checked : box19567_0_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_0_gram1_run box19567_0_gram1_left_eq box19567_0_gram1_right_eq box19567_0_gram2_checked box19567_0_gram3_checked

private def box19567_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram0_right.bind (run row19567Orientation.signs 14 0x32106052502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19567_0_gram4_run0 : Option (Grid 12) := box19567_0_gram4_run0Rows.map Grid.ofRows
private theorem box19567_0_gram4_run0_eq : (box19567_0_gram0_right.bind (run row19567Orientation.signs 14 0x32106052502121303210215321303210215321303210215321303210)) = box19567_0_gram4_run0 := by decide +kernel

private theorem box19567_0_gram4_run : box19567_0_gram0_right.bind (run row19567Orientation.signs 14 0x32106052502121303210215321303210215321303210215321303210) = box19567_0_gram4_run0 :=
  box19567_0_gram4_run0_eq

private def box19567_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram4_run0 0 0 3 4 (111320701832466) false).map Grid.toRows)
private def box19567_0_gram4_left : Option (Grid 12) := box19567_0_gram4_leftRows.map Grid.ofRows
private theorem box19567_0_gram4_left_eq : splitChild? row19567Orientation.signs box19567_0_gram4_run0 0 0 3 4 (111320701832466) false = box19567_0_gram4_left := by decide +kernel

private def box19567_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram4_run0 0 0 3 4 (111320701832466) true).map Grid.toRows)
private def box19567_0_gram4_right : Option (Grid 12) := box19567_0_gram4_rightRows.map Grid.ofRows
private theorem box19567_0_gram4_right_eq : splitChild? row19567Orientation.signs box19567_0_gram4_run0 0 0 3 4 (111320701832466) true = box19567_0_gram4_right := by decide +kernel

private theorem box19567_0_gram5_run : box19567_0_gram4_left.bind (run row19567Orientation.signs 0 0x0) = box19567_0_gram4_left :=
  run_from_zero row19567Orientation.signs 0 box19567_0_gram4_left

private def box19567_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram4_left 0 0 3 9 (156520458802562) false).map Grid.toRows)
private def box19567_0_gram5_left : Option (Grid 12) := box19567_0_gram5_leftRows.map Grid.ofRows
private theorem box19567_0_gram5_left_eq : splitChild? row19567Orientation.signs box19567_0_gram4_left 0 0 3 9 (156520458802562) false = box19567_0_gram5_left := by decide +kernel

private def box19567_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram4_left 0 0 3 9 (156520458802562) true).map Grid.toRows)
private def box19567_0_gram5_right : Option (Grid 12) := box19567_0_gram5_rightRows.map Grid.ofRows
private theorem box19567_0_gram5_right_eq : splitChild? row19567Orientation.signs box19567_0_gram4_left 0 0 3 9 (156520458802562) true = box19567_0_gram5_right := by decide +kernel

private def box19567_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram5_left.bind (run row19567Orientation.signs 9 0xa0629062605165326394a294819392439031))).map Grid.toRows)
private def box19567_0_gram6_run0 : Option (Grid 12) := box19567_0_gram6_run0Rows.map Grid.ofRows
private theorem box19567_0_gram6_run0_eq : (box19567_0_gram5_left.bind (run row19567Orientation.signs 9 0xa0629062605165326394a294819392439031)) = box19567_0_gram6_run0 := by decide +kernel

private theorem box19567_0_gram6_run : box19567_0_gram5_left.bind (run row19567Orientation.signs 9 0xa0629062605165326394a294819392439031) = box19567_0_gram6_run0 :=
  box19567_0_gram6_run0_eq

private def box19567_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram6_run0 0 0 3 4 (64902393225976) false).map Grid.toRows)
private def box19567_0_gram6_left : Option (Grid 12) := box19567_0_gram6_leftRows.map Grid.ofRows
private theorem box19567_0_gram6_left_eq : splitChild? row19567Orientation.signs box19567_0_gram6_run0 0 0 3 4 (64902393225976) false = box19567_0_gram6_left := by decide +kernel

private def box19567_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram6_run0 0 0 3 4 (64902393225976) true).map Grid.toRows)
private def box19567_0_gram6_right : Option (Grid 12) := box19567_0_gram6_rightRows.map Grid.ofRows
private theorem box19567_0_gram6_right_eq : splitChild? row19567Orientation.signs box19567_0_gram6_run0 0 0 3 4 (64902393225976) true = box19567_0_gram6_right := by decide +kernel

private def box19567_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram6_left.bind (run row19567Orientation.signs 15 0xa197917697a4976497837483876197a674a676a18694a194849391438143))).map Grid.toRows)
private def box19567_0_gram7_run0 : Option (Grid 12) := box19567_0_gram7_run0Rows.map Grid.ofRows
private theorem box19567_0_gram7_run0_eq : (box19567_0_gram6_left.bind (run row19567Orientation.signs 15 0xa197917697a4976497837483876197a674a676a18694a194849391438143)) = box19567_0_gram7_run0 := by decide +kernel

private theorem box19567_0_gram7_run : box19567_0_gram6_left.bind (run row19567Orientation.signs 15 0xa197917697a4976497837483876197a674a676a18694a194849391438143) = box19567_0_gram7_run0 :=
  box19567_0_gram7_run0_eq

def box19567_0_gram7 : Tree 12 := .close 15 0xa197917697a4976497837483876197a674a676a18694a194849391438143
private theorem box19567_0_gram7_checked : box19567_0_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box19567_0_gram7_run (by decide +kernel)

private def box19567_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram6_right.bind (run row19567Orientation.signs 32 0x72a172a07230a13070a990a8a398a0989783a8739062a34270818731a8903240a296a894a094609492438143904390626052423140314321502184902130609421539243536290626052502132402130a3946394609421539243904340313240))).map Grid.toRows)
private def box19567_0_gram8_run0 : Option (Grid 12) := box19567_0_gram8_run0Rows.map Grid.ofRows
private theorem box19567_0_gram8_run0_eq : (box19567_0_gram6_right.bind (run row19567Orientation.signs 32 0x72a172a07230a13070a990a8a398a0989783a8739062a34270818731a8903240a296a894a094609492438143904390626052423140314321502184902130609421539243536290626052502132402130a3946394609421539243904340313240)) = box19567_0_gram8_run0 := by decide +kernel

private def box19567_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram8_run0.bind (run row19567Orientation.signs 16 0x72a172a07230a13070a990a8a398a0989783a8739062a34270818731a8903240))).map Grid.toRows)
private def box19567_0_gram8_run32 : Option (Grid 12) := box19567_0_gram8_run32Rows.map Grid.ofRows
private theorem box19567_0_gram8_run32_eq : (box19567_0_gram8_run0.bind (run row19567Orientation.signs 16 0x72a172a07230a13070a990a8a398a0989783a8739062a34270818731a8903240)) = box19567_0_gram8_run32 := by decide +kernel

private theorem box19567_0_gram8_run : box19567_0_gram6_right.bind (run row19567Orientation.signs 48 0x72a172a07230a13070a990a8a398a0989783a8739062a34270818731a8903240a296a894a094609492438143904390626052423140314321502184902130609421539243536290626052502132402130a3946394609421539243904340313240) = box19567_0_gram8_run32 :=
  run_from_eq row19567Orientation.signs 32 16 0x72a172a07230a13070a990a8a398a0989783a8739062a34270818731a8903240a296a894a094609492438143904390626052423140314321502184902130609421539243536290626052502132402130a3946394609421539243904340313240 box19567_0_gram8_run0_eq (box19567_0_gram8_run32_eq)

def box19567_0_gram8 : Tree 12 := .close 48 0x72a172a07230a13070a990a8a398a0989783a8739062a34270818731a8903240a296a894a094609492438143904390626052423140314321502184902130609421539243536290626052502132402130a3946394609421539243904340313240
private theorem box19567_0_gram8_checked : box19567_0_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box19567_0_gram8_run (by decide +kernel)

def box19567_0_gram6 : Tree 12 := .split 9 0xa0629062605165326394a294819392439031 3 4 (64902393225976) box19567_0_gram7 box19567_0_gram8
private theorem box19567_0_gram6_checked : box19567_0_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box19567_0_gram6_run box19567_0_gram6_left_eq box19567_0_gram6_right_eq box19567_0_gram7_checked box19567_0_gram8_checked

private def box19567_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram5_right.bind (run row19567Orientation.signs 2 0x81939143))).map Grid.toRows)
private def box19567_0_gram9_run0 : Option (Grid 12) := box19567_0_gram9_run0Rows.map Grid.ofRows
private theorem box19567_0_gram9_run0_eq : (box19567_0_gram5_right.bind (run row19567Orientation.signs 2 0x81939143)) = box19567_0_gram9_run0 := by decide +kernel

private theorem box19567_0_gram9_run : box19567_0_gram5_right.bind (run row19567Orientation.signs 2 0x81939143) = box19567_0_gram9_run0 :=
  box19567_0_gram9_run0_eq

private def box19567_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram9_run0 0 0 3 4 (64902393225976) false).map Grid.toRows)
private def box19567_0_gram9_left : Option (Grid 12) := box19567_0_gram9_leftRows.map Grid.ofRows
private theorem box19567_0_gram9_left_eq : splitChild? row19567Orientation.signs box19567_0_gram9_run0 0 0 3 4 (64902393225976) false = box19567_0_gram9_left := by decide +kernel

private def box19567_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_0_gram9_run0 0 0 3 4 (64902393225976) true).map Grid.toRows)
private def box19567_0_gram9_right : Option (Grid 12) := box19567_0_gram9_rightRows.map Grid.ofRows
private theorem box19567_0_gram9_right_eq : splitChild? row19567Orientation.signs box19567_0_gram9_run0 0 0 3 4 (64902393225976) true = box19567_0_gram9_right := by decide +kernel

private def box19567_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram9_left.bind (run row19567Orientation.signs 24 0x74a6749676a476949783748397a18761849074a686949764976376a174a190316394a194619491438143904363418431))).map Grid.toRows)
private def box19567_0_gram10_run0 : Option (Grid 12) := box19567_0_gram10_run0Rows.map Grid.ofRows
private theorem box19567_0_gram10_run0_eq : (box19567_0_gram9_left.bind (run row19567Orientation.signs 24 0x74a6749676a476949783748397a18761849074a686949764976376a174a190316394a194619491438143904363418431)) = box19567_0_gram10_run0 := by decide +kernel

private theorem box19567_0_gram10_run : box19567_0_gram9_left.bind (run row19567Orientation.signs 24 0x74a6749676a476949783748397a18761849074a686949764976376a174a190316394a194619491438143904363418431) = box19567_0_gram10_run0 :=
  box19567_0_gram10_run0_eq

def box19567_0_gram10 : Tree 12 := .close 24 0x74a6749676a476949783748397a18761849074a686949764976376a174a190316394a194619491438143904363418431
private theorem box19567_0_gram10_checked : box19567_0_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box19567_0_gram10_run (by decide +kernel)

private def box19567_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram9_right.bind (run row19567Orientation.signs 19 0xa1979176978387619764976376a174a18694a1648493615265326321213032406394a1944031))).map Grid.toRows)
private def box19567_0_gram11_run0 : Option (Grid 12) := box19567_0_gram11_run0Rows.map Grid.ofRows
private theorem box19567_0_gram11_run0_eq : (box19567_0_gram9_right.bind (run row19567Orientation.signs 19 0xa1979176978387619764976376a174a18694a1648493615265326321213032406394a1944031)) = box19567_0_gram11_run0 := by decide +kernel

private theorem box19567_0_gram11_run : box19567_0_gram9_right.bind (run row19567Orientation.signs 19 0xa1979176978387619764976376a174a18694a1648493615265326321213032406394a1944031) = box19567_0_gram11_run0 :=
  box19567_0_gram11_run0_eq

def box19567_0_gram11 : Tree 12 := .close 19 0xa1979176978387619764976376a174a18694a1648493615265326321213032406394a1944031
private theorem box19567_0_gram11_checked : box19567_0_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box19567_0_gram11_run (by decide +kernel)

def box19567_0_gram9 : Tree 12 := .split 2 0x81939143 3 4 (64902393225976) box19567_0_gram10 box19567_0_gram11
private theorem box19567_0_gram9_checked : box19567_0_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box19567_0_gram9_run box19567_0_gram9_left_eq box19567_0_gram9_right_eq box19567_0_gram10_checked box19567_0_gram11_checked

def box19567_0_gram5 : Tree 12 := .split 0 0x0 3 9 (156520458802562) box19567_0_gram6 box19567_0_gram9
private theorem box19567_0_gram5_checked : box19567_0_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box19567_0_gram5_run box19567_0_gram5_left_eq box19567_0_gram5_right_eq box19567_0_gram6_checked box19567_0_gram9_checked

private def box19567_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_0_gram4_right.bind (run row19567Orientation.signs 3 0x432121303241))).map Grid.toRows)
private def box19567_0_gram12_run0 : Option (Grid 12) := box19567_0_gram12_run0Rows.map Grid.ofRows
private theorem box19567_0_gram12_run0_eq : (box19567_0_gram4_right.bind (run row19567Orientation.signs 3 0x432121303241)) = box19567_0_gram12_run0 := by decide +kernel

private theorem box19567_0_gram12_run : box19567_0_gram4_right.bind (run row19567Orientation.signs 3 0x432121303241) = box19567_0_gram12_run0 :=
  box19567_0_gram12_run0_eq

def box19567_0_gram12 : Tree 12 := .close 3 0x432121303241
private theorem box19567_0_gram12_checked : box19567_0_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box19567_0_gram12_run (by decide +kernel)

def box19567_0_gram4 : Tree 12 := .split 14 0x32106052502121303210215321303210215321303210215321303210 3 4 (111320701832466) box19567_0_gram5 box19567_0_gram12
private theorem box19567_0_gram4_checked : box19567_0_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_0_gram4_run box19567_0_gram4_left_eq box19567_0_gram4_right_eq box19567_0_gram5_checked box19567_0_gram12_checked

def box19567_0_gram0 : Tree 12 := .split 7 0x2130321021533210a17421536351 3 9 (108883598559678) box19567_0_gram1 box19567_0_gram4
private theorem box19567_0_gram0_checked : box19567_0_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_0_start = true :=
  Tree.checkToFrom_split_eq box19567_0_gram0_run box19567_0_gram0_left_eq box19567_0_gram0_right_eq box19567_0_gram1_checked box19567_0_gram4_checked

def box19567_0 : CoherenceTree 12 := .box box19567_0_gram0

theorem box19567_0_checked : box19567_0.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box19567_0_gram0)
    box19567_0_start_eq box19567_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
