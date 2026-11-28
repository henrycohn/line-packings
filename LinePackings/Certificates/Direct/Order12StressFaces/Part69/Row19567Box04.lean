module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box19567_4_start : Option (Grid 12) := box19567_4_startRows.map Grid.ofRows
private theorem box19567_4_start_eq : (some (angleStart row19567Pattern row19567Cuts (205265626766245, 205635062673177))) = box19567_4_start := by decide +kernel

private def box19567_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_start.bind (run row19567Orientation.signs 6 0x2153321021303210a1742153))).map Grid.toRows)
private def box19567_4_gram0_run0 : Option (Grid 12) := box19567_4_gram0_run0Rows.map Grid.ofRows
private theorem box19567_4_gram0_run0_eq : (box19567_4_start.bind (run row19567Orientation.signs 6 0x2153321021303210a1742153)) = box19567_4_gram0_run0 := by decide +kernel

private theorem box19567_4_gram0_run : box19567_4_start.bind (run row19567Orientation.signs 6 0x2153321021303210a1742153) = box19567_4_gram0_run0 :=
  box19567_4_gram0_run0_eq

private def box19567_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram0_run0 0 0 3 9 (111770001300543) false).map Grid.toRows)
private def box19567_4_gram0_left : Option (Grid 12) := box19567_4_gram0_leftRows.map Grid.ofRows
private theorem box19567_4_gram0_left_eq : splitChild? row19567Orientation.signs box19567_4_gram0_run0 0 0 3 9 (111770001300543) false = box19567_4_gram0_left := by decide +kernel

private def box19567_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram0_run0 0 0 3 9 (111770001300543) true).map Grid.toRows)
private def box19567_4_gram0_right : Option (Grid 12) := box19567_4_gram0_rightRows.map Grid.ofRows
private theorem box19567_4_gram0_right_eq : splitChild? row19567Orientation.signs box19567_4_gram0_run0 0 0 3 9 (111770001300543) true = box19567_4_gram0_right := by decide +kernel

private def box19567_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram0_left.bind (run row19567Orientation.signs 13 0x653132106394a2942153924343212130321043a9215321303210))).map Grid.toRows)
private def box19567_4_gram1_run0 : Option (Grid 12) := box19567_4_gram1_run0Rows.map Grid.ofRows
private theorem box19567_4_gram1_run0_eq : (box19567_4_gram0_left.bind (run row19567Orientation.signs 13 0x653132106394a2942153924343212130321043a9215321303210)) = box19567_4_gram1_run0 := by decide +kernel

private theorem box19567_4_gram1_run : box19567_4_gram0_left.bind (run row19567Orientation.signs 13 0x653132106394a2942153924343212130321043a9215321303210) = box19567_4_gram1_run0 :=
  box19567_4_gram1_run0_eq

private def box19567_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram1_run0 0 0 3 4 (78079677780682) false).map Grid.toRows)
private def box19567_4_gram1_left : Option (Grid 12) := box19567_4_gram1_leftRows.map Grid.ofRows
private theorem box19567_4_gram1_left_eq : splitChild? row19567Orientation.signs box19567_4_gram1_run0 0 0 3 4 (78079677780682) false = box19567_4_gram1_left := by decide +kernel

private def box19567_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram1_run0 0 0 3 4 (78079677780682) true).map Grid.toRows)
private def box19567_4_gram1_right : Option (Grid 12) := box19567_4_gram1_rightRows.map Grid.ofRows
private theorem box19567_4_gram1_right_eq : splitChild? row19567Orientation.signs box19567_4_gram1_run0 0 0 3 4 (78079677780682) true = box19567_4_gram1_right := by decide +kernel

private def box19567_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram1_left.bind (run row19567Orientation.signs 8 0x53626532536163513210215353626394))).map Grid.toRows)
private def box19567_4_gram2_run0 : Option (Grid 12) := box19567_4_gram2_run0Rows.map Grid.ofRows
private theorem box19567_4_gram2_run0_eq : (box19567_4_gram1_left.bind (run row19567Orientation.signs 8 0x53626532536163513210215353626394)) = box19567_4_gram2_run0 := by decide +kernel

private theorem box19567_4_gram2_run : box19567_4_gram1_left.bind (run row19567Orientation.signs 8 0x53626532536163513210215353626394) = box19567_4_gram2_run0 :=
  box19567_4_gram2_run0_eq

def box19567_4_gram2 : Tree 12 := .close 8 0x53626532536163513210215353626394
private theorem box19567_4_gram2_checked : box19567_4_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box19567_4_gram2_run (by decide +kernel)

private def box19567_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243))).map Grid.toRows)
private def box19567_4_gram3_run0 : Option (Grid 12) := box19567_4_gram3_run0Rows.map Grid.ofRows
private theorem box19567_4_gram3_run0_eq : (box19567_4_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243)) = box19567_4_gram3_run0 := by decide +kernel

private theorem box19567_4_gram3_run : box19567_4_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243) = box19567_4_gram3_run0 :=
  box19567_4_gram3_run0_eq

def box19567_4_gram3 : Tree 12 := .close 5 0x312032a9a296a3949243
private theorem box19567_4_gram3_checked : box19567_4_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_4_gram3_run (by decide +kernel)

def box19567_4_gram1 : Tree 12 := .split 13 0x653132106394a2942153924343212130321043a9215321303210 3 4 (78079677780682) box19567_4_gram2 box19567_4_gram3
private theorem box19567_4_gram1_checked : box19567_4_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_4_gram1_run box19567_4_gram1_left_eq box19567_4_gram1_right_eq box19567_4_gram2_checked box19567_4_gram3_checked

private def box19567_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram0_right.bind (run row19567Orientation.signs 14 0x50212130321021532130321021532130321021532130321021303210))).map Grid.toRows)
private def box19567_4_gram4_run0 : Option (Grid 12) := box19567_4_gram4_run0Rows.map Grid.ofRows
private theorem box19567_4_gram4_run0_eq : (box19567_4_gram0_right.bind (run row19567Orientation.signs 14 0x50212130321021532130321021532130321021532130321021303210)) = box19567_4_gram4_run0 := by decide +kernel

private theorem box19567_4_gram4_run : box19567_4_gram0_right.bind (run row19567Orientation.signs 14 0x50212130321021532130321021532130321021532130321021303210) = box19567_4_gram4_run0 :=
  box19567_4_gram4_run0_eq

private def box19567_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram4_run0 0 0 3 4 (114066519206825) false).map Grid.toRows)
private def box19567_4_gram4_left : Option (Grid 12) := box19567_4_gram4_leftRows.map Grid.ofRows
private theorem box19567_4_gram4_left_eq : splitChild? row19567Orientation.signs box19567_4_gram4_run0 0 0 3 4 (114066519206825) false = box19567_4_gram4_left := by decide +kernel

private def box19567_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram4_run0 0 0 3 4 (114066519206825) true).map Grid.toRows)
private def box19567_4_gram4_right : Option (Grid 12) := box19567_4_gram4_rightRows.map Grid.ofRows
private theorem box19567_4_gram4_right_eq : splitChild? row19567Orientation.signs box19567_4_gram4_run0 0 0 3 4 (114066519206825) true = box19567_4_gram4_right := by decide +kernel

private theorem box19567_4_gram5_run : box19567_4_gram4_left.bind (run row19567Orientation.signs 0 0x0) = box19567_4_gram4_left :=
  run_from_zero row19567Orientation.signs 0 box19567_4_gram4_left

private def box19567_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram4_left 0 0 3 9 (158702531986860) false).map Grid.toRows)
private def box19567_4_gram5_left : Option (Grid 12) := box19567_4_gram5_leftRows.map Grid.ofRows
private theorem box19567_4_gram5_left_eq : splitChild? row19567Orientation.signs box19567_4_gram4_left 0 0 3 9 (158702531986860) false = box19567_4_gram5_left := by decide +kernel

private def box19567_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram4_left 0 0 3 9 (158702531986860) true).map Grid.toRows)
private def box19567_4_gram5_right : Option (Grid 12) := box19567_4_gram5_rightRows.map Grid.ofRows
private theorem box19567_4_gram5_right_eq : splitChild? row19567Orientation.signs box19567_4_gram4_left 0 0 3 9 (158702531986860) true = box19567_4_gram5_right := by decide +kernel

private def box19567_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram5_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_4_gram6_run0 : Option (Grid 12) := box19567_4_gram6_run0Rows.map Grid.ofRows
private theorem box19567_4_gram6_run0_eq : (box19567_4_gram5_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_4_gram6_run0 := by decide +kernel

private theorem box19567_4_gram6_run : box19567_4_gram5_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_4_gram6_run0 :=
  box19567_4_gram6_run0_eq

private def box19567_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram6_run0 0 0 3 4 (68282247473649) false).map Grid.toRows)
private def box19567_4_gram6_left : Option (Grid 12) := box19567_4_gram6_leftRows.map Grid.ofRows
private theorem box19567_4_gram6_left_eq : splitChild? row19567Orientation.signs box19567_4_gram6_run0 0 0 3 4 (68282247473649) false = box19567_4_gram6_left := by decide +kernel

private def box19567_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram6_run0 0 0 3 4 (68282247473649) true).map Grid.toRows)
private def box19567_4_gram6_right : Option (Grid 12) := box19567_4_gram6_rightRows.map Grid.ofRows
private theorem box19567_4_gram6_right_eq : splitChild? row19567Orientation.signs box19567_4_gram6_run0 0 0 3 4 (68282247473649) true = box19567_4_gram6_right := by decide +kernel

private def box19567_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram6_left.bind (run row19567Orientation.signs 4 0x76a474a1a1949143))).map Grid.toRows)
private def box19567_4_gram7_run0 : Option (Grid 12) := box19567_4_gram7_run0Rows.map Grid.ofRows
private theorem box19567_4_gram7_run0_eq : (box19567_4_gram6_left.bind (run row19567Orientation.signs 4 0x76a474a1a1949143)) = box19567_4_gram7_run0 := by decide +kernel

private theorem box19567_4_gram7_run : box19567_4_gram6_left.bind (run row19567Orientation.signs 4 0x76a474a1a1949143) = box19567_4_gram7_run0 :=
  box19567_4_gram7_run0_eq

private def box19567_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram7_run0 0 0 3 9 (135236266643701) false).map Grid.toRows)
private def box19567_4_gram7_left : Option (Grid 12) := box19567_4_gram7_leftRows.map Grid.ofRows
private theorem box19567_4_gram7_left_eq : splitChild? row19567Orientation.signs box19567_4_gram7_run0 0 0 3 9 (135236266643701) false = box19567_4_gram7_left := by decide +kernel

private def box19567_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram7_run0 0 0 3 9 (135236266643701) true).map Grid.toRows)
private def box19567_4_gram7_right : Option (Grid 12) := box19567_4_gram7_rightRows.map Grid.ofRows
private theorem box19567_4_gram7_right_eq : splitChild? row19567Orientation.signs box19567_4_gram7_run0 0 0 3 9 (135236266643701) true = box19567_4_gram7_right := by decide +kernel

private def box19567_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram7_left.bind (run row19567Orientation.signs 13 0xa197917697a4976497837483876176a18694a194849381939143))).map Grid.toRows)
private def box19567_4_gram8_run0 : Option (Grid 12) := box19567_4_gram8_run0Rows.map Grid.ofRows
private theorem box19567_4_gram8_run0_eq : (box19567_4_gram7_left.bind (run row19567Orientation.signs 13 0xa197917697a4976497837483876176a18694a194849381939143)) = box19567_4_gram8_run0 := by decide +kernel

private theorem box19567_4_gram8_run : box19567_4_gram7_left.bind (run row19567Orientation.signs 13 0xa197917697a4976497837483876176a18694a194849381939143) = box19567_4_gram8_run0 :=
  box19567_4_gram8_run0_eq

def box19567_4_gram8 : Tree 12 := .close 13 0xa197917697a4976497837483876176a18694a194849381939143
private theorem box19567_4_gram8_checked : box19567_4_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box19567_4_gram8_run (by decide +kernel)

private def box19567_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram7_right.bind (run row19567Orientation.signs 13 0x978397a187619764976376a174a186946394a194849381939143))).map Grid.toRows)
private def box19567_4_gram9_run0 : Option (Grid 12) := box19567_4_gram9_run0Rows.map Grid.ofRows
private theorem box19567_4_gram9_run0_eq : (box19567_4_gram7_right.bind (run row19567Orientation.signs 13 0x978397a187619764976376a174a186946394a194849381939143)) = box19567_4_gram9_run0 := by decide +kernel

private theorem box19567_4_gram9_run : box19567_4_gram7_right.bind (run row19567Orientation.signs 13 0x978397a187619764976376a174a186946394a194849381939143) = box19567_4_gram9_run0 :=
  box19567_4_gram9_run0_eq

def box19567_4_gram9 : Tree 12 := .close 13 0x978397a187619764976376a174a186946394a194849381939143
private theorem box19567_4_gram9_checked : box19567_4_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box19567_4_gram9_run (by decide +kernel)

def box19567_4_gram7 : Tree 12 := .split 4 0x76a474a1a1949143 3 9 (135236266643701) box19567_4_gram8 box19567_4_gram9
private theorem box19567_4_gram7_checked : box19567_4_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box19567_4_gram7_run box19567_4_gram7_left_eq box19567_4_gram7_right_eq box19567_4_gram8_checked box19567_4_gram9_checked

private def box19567_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram6_right.bind (run row19567Orientation.signs 30 0x708187318143a89084909062a8946094906284906094956290626052a04250212130a296a0946094215392436532a03232406394a294924390434031))).map Grid.toRows)
private def box19567_4_gram10_run0 : Option (Grid 12) := box19567_4_gram10_run0Rows.map Grid.ofRows
private theorem box19567_4_gram10_run0_eq : (box19567_4_gram6_right.bind (run row19567Orientation.signs 30 0x708187318143a89084909062a8946094906284906094956290626052a04250212130a296a0946094215392436532a03232406394a294924390434031)) = box19567_4_gram10_run0 := by decide +kernel

private theorem box19567_4_gram10_run : box19567_4_gram6_right.bind (run row19567Orientation.signs 30 0x708187318143a89084909062a8946094906284906094956290626052a04250212130a296a0946094215392436532a03232406394a294924390434031) = box19567_4_gram10_run0 :=
  box19567_4_gram10_run0_eq

private def box19567_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram10_run0 0 0 3 9 (135236266643701) false).map Grid.toRows)
private def box19567_4_gram10_left : Option (Grid 12) := box19567_4_gram10_leftRows.map Grid.ofRows
private theorem box19567_4_gram10_left_eq : splitChild? row19567Orientation.signs box19567_4_gram10_run0 0 0 3 9 (135236266643701) false = box19567_4_gram10_left := by decide +kernel

private def box19567_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram10_run0 0 0 3 9 (135236266643701) true).map Grid.toRows)
private def box19567_4_gram10_right : Option (Grid 12) := box19567_4_gram10_rightRows.map Grid.ofRows
private theorem box19567_4_gram10_right_eq : splitChild? row19567Orientation.signs box19567_4_gram10_run0 0 0 3 9 (135236266643701) true = box19567_4_gram10_right := by decide +kernel

private def box19567_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram10_left.bind (run row19567Orientation.signs 12 0x90a790a670a3a0739753536270a9a3946394a09497839043))).map Grid.toRows)
private def box19567_4_gram11_run0 : Option (Grid 12) := box19567_4_gram11_run0Rows.map Grid.ofRows
private theorem box19567_4_gram11_run0_eq : (box19567_4_gram10_left.bind (run row19567Orientation.signs 12 0x90a790a670a3a0739753536270a9a3946394a09497839043)) = box19567_4_gram11_run0 := by decide +kernel

private theorem box19567_4_gram11_run : box19567_4_gram10_left.bind (run row19567Orientation.signs 12 0x90a790a670a3a0739753536270a9a3946394a09497839043) = box19567_4_gram11_run0 :=
  box19567_4_gram11_run0_eq

def box19567_4_gram11 : Tree 12 := .close 12 0x90a790a670a3a0739753536270a9a3946394a09497839043
private theorem box19567_4_gram11_checked : box19567_4_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box19567_4_gram11_run (by decide +kernel)

private def box19567_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram10_right.bind (run row19567Orientation.signs 22 0x763276a172a1a27172a07230a13063a970a9a39890a676a4a873a0738731743070a9a3948193978397539143))).map Grid.toRows)
private def box19567_4_gram12_run0 : Option (Grid 12) := box19567_4_gram12_run0Rows.map Grid.ofRows
private theorem box19567_4_gram12_run0_eq : (box19567_4_gram10_right.bind (run row19567Orientation.signs 22 0x763276a172a1a27172a07230a13063a970a9a39890a676a4a873a0738731743070a9a3948193978397539143)) = box19567_4_gram12_run0 := by decide +kernel

private theorem box19567_4_gram12_run : box19567_4_gram10_right.bind (run row19567Orientation.signs 22 0x763276a172a1a27172a07230a13063a970a9a39890a676a4a873a0738731743070a9a3948193978397539143) = box19567_4_gram12_run0 :=
  box19567_4_gram12_run0_eq

def box19567_4_gram12 : Tree 12 := .close 22 0x763276a172a1a27172a07230a13063a970a9a39890a676a4a873a0738731743070a9a3948193978397539143
private theorem box19567_4_gram12_checked : box19567_4_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box19567_4_gram12_run (by decide +kernel)

def box19567_4_gram10 : Tree 12 := .split 30 0x708187318143a89084909062a8946094906284906094956290626052a04250212130a296a0946094215392436532a03232406394a294924390434031 3 9 (135236266643701) box19567_4_gram11 box19567_4_gram12
private theorem box19567_4_gram10_checked : box19567_4_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box19567_4_gram10_run box19567_4_gram10_left_eq box19567_4_gram10_right_eq box19567_4_gram11_checked box19567_4_gram12_checked

def box19567_4_gram6 : Tree 12 := .split 1 0x9031 3 4 (68282247473649) box19567_4_gram7 box19567_4_gram10
private theorem box19567_4_gram6_checked : box19567_4_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box19567_4_gram6_run box19567_4_gram6_left_eq box19567_4_gram6_right_eq box19567_4_gram7_checked box19567_4_gram10_checked

private def box19567_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram5_right.bind (run row19567Orientation.signs 2 0x81939143))).map Grid.toRows)
private def box19567_4_gram13_run0 : Option (Grid 12) := box19567_4_gram13_run0Rows.map Grid.ofRows
private theorem box19567_4_gram13_run0_eq : (box19567_4_gram5_right.bind (run row19567Orientation.signs 2 0x81939143)) = box19567_4_gram13_run0 := by decide +kernel

private theorem box19567_4_gram13_run : box19567_4_gram5_right.bind (run row19567Orientation.signs 2 0x81939143) = box19567_4_gram13_run0 :=
  box19567_4_gram13_run0_eq

private def box19567_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram13_run0 0 0 3 4 (68282247473649) false).map Grid.toRows)
private def box19567_4_gram13_left : Option (Grid 12) := box19567_4_gram13_leftRows.map Grid.ofRows
private theorem box19567_4_gram13_left_eq : splitChild? row19567Orientation.signs box19567_4_gram13_run0 0 0 3 4 (68282247473649) false = box19567_4_gram13_left := by decide +kernel

private def box19567_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram13_run0 0 0 3 4 (68282247473649) true).map Grid.toRows)
private def box19567_4_gram13_right : Option (Grid 12) := box19567_4_gram13_rightRows.map Grid.ofRows
private theorem box19567_4_gram13_right_eq : splitChild? row19567Orientation.signs box19567_4_gram13_run0 0 0 3 4 (68282247473649) true = box19567_4_gram13_right := by decide +kernel

private def box19567_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram13_left.bind (run row19567Orientation.signs 14 0xa197978397a1876186949764978387b176a174a1a194914381438431))).map Grid.toRows)
private def box19567_4_gram14_run0 : Option (Grid 12) := box19567_4_gram14_run0Rows.map Grid.ofRows
private theorem box19567_4_gram14_run0_eq : (box19567_4_gram13_left.bind (run row19567Orientation.signs 14 0xa197978397a1876186949764978387b176a174a1a194914381438431)) = box19567_4_gram14_run0 := by decide +kernel

private theorem box19567_4_gram14_run : box19567_4_gram13_left.bind (run row19567Orientation.signs 14 0xa197978397a1876186949764978387b176a174a1a194914381438431) = box19567_4_gram14_run0 :=
  box19567_4_gram14_run0_eq

def box19567_4_gram14 : Tree 12 := .close 14 0xa197978397a1876186949764978387b176a174a1a194914381438431
private theorem box19567_4_gram14_checked : box19567_4_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box19567_4_gram14_run (by decide +kernel)

private def box19567_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram13_right.bind (run row19567Orientation.signs 4 0x21303240a0414031))).map Grid.toRows)
private def box19567_4_gram15_run0 : Option (Grid 12) := box19567_4_gram15_run0Rows.map Grid.ofRows
private theorem box19567_4_gram15_run0_eq : (box19567_4_gram13_right.bind (run row19567Orientation.signs 4 0x21303240a0414031)) = box19567_4_gram15_run0 := by decide +kernel

private theorem box19567_4_gram15_run : box19567_4_gram13_right.bind (run row19567Orientation.signs 4 0x21303240a0414031) = box19567_4_gram15_run0 :=
  box19567_4_gram15_run0_eq

private def box19567_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram15_run0 0 0 3 9 (182168797330018) false).map Grid.toRows)
private def box19567_4_gram15_left : Option (Grid 12) := box19567_4_gram15_leftRows.map Grid.ofRows
private theorem box19567_4_gram15_left_eq : splitChild? row19567Orientation.signs box19567_4_gram15_run0 0 0 3 9 (182168797330018) false = box19567_4_gram15_left := by decide +kernel

private def box19567_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram15_run0 0 0 3 9 (182168797330018) true).map Grid.toRows)
private def box19567_4_gram15_right : Option (Grid 12) := box19567_4_gram15_rightRows.map Grid.ofRows
private theorem box19567_4_gram15_right_eq : splitChild? row19567Orientation.signs box19567_4_gram15_run0 0 0 3 9 (182168797330018) true = box19567_4_gram15_right := by decide +kernel

private def box19567_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram15_left.bind (run row19567Orientation.signs 14 0xa8909783708187318143a296a894a394a294a0948493924390439031))).map Grid.toRows)
private def box19567_4_gram16_run0 : Option (Grid 12) := box19567_4_gram16_run0Rows.map Grid.ofRows
private theorem box19567_4_gram16_run0_eq : (box19567_4_gram15_left.bind (run row19567Orientation.signs 14 0xa8909783708187318143a296a894a394a294a0948493924390439031)) = box19567_4_gram16_run0 := by decide +kernel

private theorem box19567_4_gram16_run : box19567_4_gram15_left.bind (run row19567Orientation.signs 14 0xa8909783708187318143a296a894a394a294a0948493924390439031) = box19567_4_gram16_run0 :=
  box19567_4_gram16_run0_eq

private def box19567_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram16_run0 0 0 3 4 (91174383340237) false).map Grid.toRows)
private def box19567_4_gram16_left : Option (Grid 12) := box19567_4_gram16_leftRows.map Grid.ofRows
private theorem box19567_4_gram16_left_eq : splitChild? row19567Orientation.signs box19567_4_gram16_run0 0 0 3 4 (91174383340237) false = box19567_4_gram16_left := by decide +kernel

private def box19567_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram16_run0 0 0 3 4 (91174383340237) true).map Grid.toRows)
private def box19567_4_gram16_right : Option (Grid 12) := box19567_4_gram16_rightRows.map Grid.ofRows
private theorem box19567_4_gram16_right_eq : splitChild? row19567Orientation.signs box19567_4_gram16_run0 0 0 3 4 (91174383340237) true = box19567_4_gram16_right := by decide +kernel

private def box19567_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram16_left.bind (run row19567Orientation.signs 14 0xa87387a18731a890a394a194a094a8739143814390438043a3424031))).map Grid.toRows)
private def box19567_4_gram17_run0 : Option (Grid 12) := box19567_4_gram17_run0Rows.map Grid.ofRows
private theorem box19567_4_gram17_run0_eq : (box19567_4_gram16_left.bind (run row19567Orientation.signs 14 0xa87387a18731a890a394a194a094a8739143814390438043a3424031)) = box19567_4_gram17_run0 := by decide +kernel

private theorem box19567_4_gram17_run : box19567_4_gram16_left.bind (run row19567Orientation.signs 14 0xa87387a18731a890a394a194a094a8739143814390438043a3424031) = box19567_4_gram17_run0 :=
  box19567_4_gram17_run0_eq

def box19567_4_gram17 : Tree 12 := .close 14 0xa87387a18731a890a394a194a094a8739143814390438043a3424031
private theorem box19567_4_gram17_checked : box19567_4_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box19567_4_gram17_run (by decide +kernel)

private def box19567_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram16_right.bind (run row19567Orientation.signs 20 0xa73272a172a032407230a32070a9a098a394a194a094a264a873914390438043a342423140313240))).map Grid.toRows)
private def box19567_4_gram18_run0 : Option (Grid 12) := box19567_4_gram18_run0Rows.map Grid.ofRows
private theorem box19567_4_gram18_run0_eq : (box19567_4_gram16_right.bind (run row19567Orientation.signs 20 0xa73272a172a032407230a32070a9a098a394a194a094a264a873914390438043a342423140313240)) = box19567_4_gram18_run0 := by decide +kernel

private theorem box19567_4_gram18_run : box19567_4_gram16_right.bind (run row19567Orientation.signs 20 0xa73272a172a032407230a32070a9a098a394a194a094a264a873914390438043a342423140313240) = box19567_4_gram18_run0 :=
  box19567_4_gram18_run0_eq

def box19567_4_gram18 : Tree 12 := .close 20 0xa73272a172a032407230a32070a9a098a394a194a094a264a873914390438043a342423140313240
private theorem box19567_4_gram18_checked : box19567_4_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box19567_4_gram18_run (by decide +kernel)

def box19567_4_gram16 : Tree 12 := .split 14 0xa8909783708187318143a296a894a394a294a0948493924390439031 3 4 (91174383340237) box19567_4_gram17 box19567_4_gram18
private theorem box19567_4_gram16_checked : box19567_4_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box19567_4_gram16_run box19567_4_gram16_left_eq box19567_4_gram16_right_eq box19567_4_gram17_checked box19567_4_gram18_checked

private def box19567_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram15_right.bind (run row19567Orientation.signs 21 0xa64161a991a7a197a1949783876191a7976476a1a19491a776a4978374a187318694a194849381939143))).map Grid.toRows)
private def box19567_4_gram19_run0 : Option (Grid 12) := box19567_4_gram19_run0Rows.map Grid.ofRows
private theorem box19567_4_gram19_run0_eq : (box19567_4_gram15_right.bind (run row19567Orientation.signs 21 0xa64161a991a7a197a1949783876191a7976476a1a19491a776a4978374a187318694a194849381939143)) = box19567_4_gram19_run0 := by decide +kernel

private theorem box19567_4_gram19_run : box19567_4_gram15_right.bind (run row19567Orientation.signs 21 0xa64161a991a7a197a1949783876191a7976476a1a19491a776a4978374a187318694a194849381939143) = box19567_4_gram19_run0 :=
  box19567_4_gram19_run0_eq

def box19567_4_gram19 : Tree 12 := .close 21 0xa64161a991a7a197a1949783876191a7976476a1a19491a776a4978374a187318694a194849381939143
private theorem box19567_4_gram19_checked : box19567_4_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box19567_4_gram19_run (by decide +kernel)

def box19567_4_gram15 : Tree 12 := .split 4 0x21303240a0414031 3 9 (182168797330018) box19567_4_gram16 box19567_4_gram19
private theorem box19567_4_gram15_checked : box19567_4_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box19567_4_gram15_run box19567_4_gram15_left_eq box19567_4_gram15_right_eq box19567_4_gram16_checked box19567_4_gram19_checked

def box19567_4_gram13 : Tree 12 := .split 2 0x81939143 3 4 (68282247473649) box19567_4_gram14 box19567_4_gram15
private theorem box19567_4_gram13_checked : box19567_4_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box19567_4_gram13_run box19567_4_gram13_left_eq box19567_4_gram13_right_eq box19567_4_gram14_checked box19567_4_gram15_checked

def box19567_4_gram5 : Tree 12 := .split 0 0x0 3 9 (158702531986860) box19567_4_gram6 box19567_4_gram13
private theorem box19567_4_gram5_checked : box19567_4_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box19567_4_gram5_run box19567_4_gram5_left_eq box19567_4_gram5_right_eq box19567_4_gram6_checked box19567_4_gram13_checked

private theorem box19567_4_gram20_run : box19567_4_gram4_right.bind (run row19567Orientation.signs 0 0x0) = box19567_4_gram4_right :=
  run_from_zero row19567Orientation.signs 0 box19567_4_gram4_right

private def box19567_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram4_right 0 0 3 9 (158702531986860) false).map Grid.toRows)
private def box19567_4_gram20_left : Option (Grid 12) := box19567_4_gram20_leftRows.map Grid.ofRows
private theorem box19567_4_gram20_left_eq : splitChild? row19567Orientation.signs box19567_4_gram4_right 0 0 3 9 (158702531986860) false = box19567_4_gram20_left := by decide +kernel

private def box19567_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram4_right 0 0 3 9 (158702531986860) true).map Grid.toRows)
private def box19567_4_gram20_right : Option (Grid 12) := box19567_4_gram20_rightRows.map Grid.ofRows
private theorem box19567_4_gram20_right_eq : splitChild? row19567Orientation.signs box19567_4_gram4_right 0 0 3 9 (158702531986860) true = box19567_4_gram20_right := by decide +kernel

private def box19567_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram20_left.bind (run row19567Orientation.signs 5 0x432121302153324143a9))).map Grid.toRows)
private def box19567_4_gram21_run0 : Option (Grid 12) := box19567_4_gram21_run0Rows.map Grid.ofRows
private theorem box19567_4_gram21_run0_eq : (box19567_4_gram20_left.bind (run row19567Orientation.signs 5 0x432121302153324143a9)) = box19567_4_gram21_run0 := by decide +kernel

private theorem box19567_4_gram21_run : box19567_4_gram20_left.bind (run row19567Orientation.signs 5 0x432121302153324143a9) = box19567_4_gram21_run0 :=
  box19567_4_gram21_run0_eq

def box19567_4_gram21 : Tree 12 := .close 5 0x432121302153324143a9
private theorem box19567_4_gram21_checked : box19567_4_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box19567_4_gram21_run (by decide +kernel)

private def box19567_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram20_right.bind (run row19567Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box19567_4_gram22_run0 : Option (Grid 12) := box19567_4_gram22_run0Rows.map Grid.ofRows
private theorem box19567_4_gram22_run0_eq : (box19567_4_gram20_right.bind (run row19567Orientation.signs 1 0x43a9)) = box19567_4_gram22_run0 := by decide +kernel

private theorem box19567_4_gram22_run : box19567_4_gram20_right.bind (run row19567Orientation.signs 1 0x43a9) = box19567_4_gram22_run0 :=
  box19567_4_gram22_run0_eq

private def box19567_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram22_run0 0 0 3 4 (158166150894528) false).map Grid.toRows)
private def box19567_4_gram22_left : Option (Grid 12) := box19567_4_gram22_leftRows.map Grid.ofRows
private theorem box19567_4_gram22_left_eq : splitChild? row19567Orientation.signs box19567_4_gram22_run0 0 0 3 4 (158166150894528) false = box19567_4_gram22_left := by decide +kernel

private def box19567_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_4_gram22_run0 0 0 3 4 (158166150894528) true).map Grid.toRows)
private def box19567_4_gram22_right : Option (Grid 12) := box19567_4_gram22_rightRows.map Grid.ofRows
private theorem box19567_4_gram22_right_eq : splitChild? row19567Orientation.signs box19567_4_gram22_run0 0 0 3 4 (158166150894528) true = box19567_4_gram22_right := by decide +kernel

private def box19567_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram22_left.bind (run row19567Orientation.signs 4 0x4321213021433241))).map Grid.toRows)
private def box19567_4_gram23_run0 : Option (Grid 12) := box19567_4_gram23_run0Rows.map Grid.ofRows
private theorem box19567_4_gram23_run0_eq : (box19567_4_gram22_left.bind (run row19567Orientation.signs 4 0x4321213021433241)) = box19567_4_gram23_run0 := by decide +kernel

private theorem box19567_4_gram23_run : box19567_4_gram22_left.bind (run row19567Orientation.signs 4 0x4321213021433241) = box19567_4_gram23_run0 :=
  box19567_4_gram23_run0_eq

def box19567_4_gram23 : Tree 12 := .close 4 0x4321213021433241
private theorem box19567_4_gram23_checked : box19567_4_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box19567_4_gram23_run (by decide +kernel)

private def box19567_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_4_gram22_right.bind (run row19567Orientation.signs 7 0x5042543250323241423140314321))).map Grid.toRows)
private def box19567_4_gram24_run0 : Option (Grid 12) := box19567_4_gram24_run0Rows.map Grid.ofRows
private theorem box19567_4_gram24_run0_eq : (box19567_4_gram22_right.bind (run row19567Orientation.signs 7 0x5042543250323241423140314321)) = box19567_4_gram24_run0 := by decide +kernel

private theorem box19567_4_gram24_run : box19567_4_gram22_right.bind (run row19567Orientation.signs 7 0x5042543250323241423140314321) = box19567_4_gram24_run0 :=
  box19567_4_gram24_run0_eq

def box19567_4_gram24 : Tree 12 := .close 7 0x5042543250323241423140314321
private theorem box19567_4_gram24_checked : box19567_4_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box19567_4_gram24_run (by decide +kernel)

def box19567_4_gram22 : Tree 12 := .split 1 0x43a9 3 4 (158166150894528) box19567_4_gram23 box19567_4_gram24
private theorem box19567_4_gram22_checked : box19567_4_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box19567_4_gram22_run box19567_4_gram22_left_eq box19567_4_gram22_right_eq box19567_4_gram23_checked box19567_4_gram24_checked

def box19567_4_gram20 : Tree 12 := .split 0 0x0 3 9 (158702531986860) box19567_4_gram21 box19567_4_gram22
private theorem box19567_4_gram20_checked : box19567_4_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box19567_4_gram20_run box19567_4_gram20_left_eq box19567_4_gram20_right_eq box19567_4_gram21_checked box19567_4_gram22_checked

def box19567_4_gram4 : Tree 12 := .split 14 0x50212130321021532130321021532130321021532130321021303210 3 4 (114066519206825) box19567_4_gram5 box19567_4_gram20
private theorem box19567_4_gram4_checked : box19567_4_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_4_gram4_run box19567_4_gram4_left_eq box19567_4_gram4_right_eq box19567_4_gram5_checked box19567_4_gram20_checked

def box19567_4_gram0 : Tree 12 := .split 6 0x2153321021303210a1742153 3 9 (111770001300543) box19567_4_gram1 box19567_4_gram4
private theorem box19567_4_gram0_checked : box19567_4_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_4_start = true :=
  Tree.checkToFrom_split_eq box19567_4_gram0_run box19567_4_gram0_left_eq box19567_4_gram0_right_eq box19567_4_gram1_checked box19567_4_gram4_checked

def box19567_4 : CoherenceTree 12 := .box box19567_4_gram0

theorem box19567_4_checked : box19567_4.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box19567_4_gram0)
    box19567_4_start_eq box19567_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
