module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21924 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21924_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21924Pattern row21924Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21924_3_start : Option (Grid 12) := box21924_3_startRows.map Grid.ofRows
private theorem box21924_3_start_eq : (some (angleStart row21924Pattern row21924Cuts (206743370393976, 207112806300908))) = box21924_3_start := by decide +kernel

private def box21924_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_3_start.bind (run row21924Orientation.signs 32 0x2153213032102153213032102153503121303210215353717351502121303210b48771a4a1842153b8714351213032105487a187b17571842153438185312130))).map Grid.toRows)
private def box21924_3_gram0_run0 : Option (Grid 12) := box21924_3_gram0_run0Rows.map Grid.ofRows
private theorem box21924_3_gram0_run0_eq : (box21924_3_start.bind (run row21924Orientation.signs 32 0x2153213032102153213032102153503121303210215353717351502121303210b48771a4a1842153b8714351213032105487a187b17571842153438185312130)) = box21924_3_gram0_run0 := by decide +kernel

private theorem box21924_3_gram0_run : box21924_3_start.bind (run row21924Orientation.signs 32 0x2153213032102153213032102153503121303210215353717351502121303210b48771a4a1842153b8714351213032105487a187b17571842153438185312130) = box21924_3_gram0_run0 :=
  box21924_3_gram0_run0_eq

private def box21924_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_3_gram0_run0 0 0 3 4 (115960420188418) false).map Grid.toRows)
private def box21924_3_gram0_left : Option (Grid 12) := box21924_3_gram0_leftRows.map Grid.ofRows
private theorem box21924_3_gram0_left_eq : splitChild? row21924Orientation.signs box21924_3_gram0_run0 0 0 3 4 (115960420188418) false = box21924_3_gram0_left := by decide +kernel

private def box21924_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_3_gram0_run0 0 0 3 4 (115960420188418) true).map Grid.toRows)
private def box21924_3_gram0_right : Option (Grid 12) := box21924_3_gram0_rightRows.map Grid.ofRows
private theorem box21924_3_gram0_right_eq : splitChild? row21924Orientation.signs box21924_3_gram0_run0 0 0 3 4 (115960420188418) true = box21924_3_gram0_right := by decide +kernel

private def box21924_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_3_gram0_left.bind (run row21924Orientation.signs 19 0x43b994b5b475b375758453848574958354839543854343519460548753848574854154314031))).map Grid.toRows)
private def box21924_3_gram1_run0 : Option (Grid 12) := box21924_3_gram1_run0Rows.map Grid.ofRows
private theorem box21924_3_gram1_run0_eq : (box21924_3_gram0_left.bind (run row21924Orientation.signs 19 0x43b994b5b475b375758453848574958354839543854343519460548753848574854154314031)) = box21924_3_gram1_run0 := by decide +kernel

private theorem box21924_3_gram1_run : box21924_3_gram0_left.bind (run row21924Orientation.signs 19 0x43b994b5b475b375758453848574958354839543854343519460548753848574854154314031) = box21924_3_gram1_run0 :=
  box21924_3_gram1_run0_eq

def box21924_3_gram1 : Tree 12 := .close 19 0x43b994b5b475b375758453848574958354839543854343519460548753848574854154314031
private theorem box21924_3_gram1_checked : box21924_3_gram1.checkToFrom row21924Orientation.signs (fun _ => false) box21924_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box21924_3_gram1_run (by decide +kernel)

private def box21924_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_3_gram0_right.bind (run row21924Orientation.signs 24 0x60a294603210a084a2732153a051213032102153a53221303210a273215321303210738421538043a341403121303210))).map Grid.toRows)
private def box21924_3_gram2_run0 : Option (Grid 12) := box21924_3_gram2_run0Rows.map Grid.ofRows
private theorem box21924_3_gram2_run0_eq : (box21924_3_gram0_right.bind (run row21924Orientation.signs 24 0x60a294603210a084a2732153a051213032102153a53221303210a273215321303210738421538043a341403121303210)) = box21924_3_gram2_run0 := by decide +kernel

private theorem box21924_3_gram2_run : box21924_3_gram0_right.bind (run row21924Orientation.signs 24 0x60a294603210a084a2732153a051213032102153a53221303210a273215321303210738421538043a341403121303210) = box21924_3_gram2_run0 :=
  box21924_3_gram2_run0_eq

private def box21924_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_3_gram2_run0 0 0 3 4 (144611768457824) false).map Grid.toRows)
private def box21924_3_gram2_left : Option (Grid 12) := box21924_3_gram2_leftRows.map Grid.ofRows
private theorem box21924_3_gram2_left_eq : splitChild? row21924Orientation.signs box21924_3_gram2_run0 0 0 3 4 (144611768457824) false = box21924_3_gram2_left := by decide +kernel

private def box21924_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_3_gram2_run0 0 0 3 4 (144611768457824) true).map Grid.toRows)
private def box21924_3_gram2_right : Option (Grid 12) := box21924_3_gram2_rightRows.map Grid.ofRows
private theorem box21924_3_gram2_right_eq : splitChild? row21924Orientation.signs box21924_3_gram2_run0 0 0 3 4 (144611768457824) true = box21924_3_gram2_right := by decide +kernel

private def box21924_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_3_gram2_left.bind (run row21924Orientation.signs 32 0x30a990a6a396a096a9b5a684a67486a390a38693a983a083a97398739573a04360a2753297b173a1a531a0319840a5b9a3b963b973a895b791b7b197a9b597847684b674a27395439143a043a53297b176919460a9409840864063406140a3b9b4a895b7b19797b597846184b89386939543914360a2978163a0a960946098406340614097a8b375b175a273914360a275329460a94098407384a084a273a0438043a34154314031))).map Grid.toRows)
private def box21924_3_gram3_run0 : Option (Grid 12) := box21924_3_gram3_run0Rows.map Grid.ofRows
private theorem box21924_3_gram3_run0_eq : (box21924_3_gram2_left.bind (run row21924Orientation.signs 32 0x30a990a6a396a096a9b5a684a67486a390a38693a983a083a97398739573a04360a2753297b173a1a531a0319840a5b9a3b963b973a895b791b7b197a9b597847684b674a27395439143a043a53297b176919460a9409840864063406140a3b9b4a895b7b19797b597846184b89386939543914360a2978163a0a960946098406340614097a8b375b175a273914360a275329460a94098407384a084a273a0438043a34154314031)) = box21924_3_gram3_run0 := by decide +kernel

private def box21924_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_3_gram3_run0.bind (run row21924Orientation.signs 32 0x30a990a6a396a096a9b5a684a67486a390a38693a983a083a97398739573a04360a2753297b173a1a531a0319840a5b9a3b963b973a895b791b7b197a9b597847684b674a27395439143a043a53297b176919460a9409840864063406140a3b9b4a895b7b19797b5))).map Grid.toRows)
private def box21924_3_gram3_run32 : Option (Grid 12) := box21924_3_gram3_run32Rows.map Grid.ofRows
private theorem box21924_3_gram3_run32_eq : (box21924_3_gram3_run0.bind (run row21924Orientation.signs 32 0x30a990a6a396a096a9b5a684a67486a390a38693a983a083a97398739573a04360a2753297b173a1a531a0319840a5b9a3b963b973a895b791b7b197a9b597847684b674a27395439143a043a53297b176919460a9409840864063406140a3b9b4a895b7b19797b5)) = box21924_3_gram3_run32 := by decide +kernel

private def box21924_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_3_gram3_run32.bind (run row21924Orientation.signs 20 0x30a990a6a396a096a9b5a684a67486a390a38693a983a083a97398739573a04360a2753297b173a1))).map Grid.toRows)
private def box21924_3_gram3_run64 : Option (Grid 12) := box21924_3_gram3_run64Rows.map Grid.ofRows
private theorem box21924_3_gram3_run64_eq : (box21924_3_gram3_run32.bind (run row21924Orientation.signs 20 0x30a990a6a396a096a9b5a684a67486a390a38693a983a083a97398739573a04360a2753297b173a1)) = box21924_3_gram3_run64 := by decide +kernel

private theorem box21924_3_gram3_run : box21924_3_gram2_left.bind (run row21924Orientation.signs 84 0x30a990a6a396a096a9b5a684a67486a390a38693a983a083a97398739573a04360a2753297b173a1a531a0319840a5b9a3b963b973a895b791b7b197a9b597847684b674a27395439143a043a53297b176919460a9409840864063406140a3b9b4a895b7b19797b597846184b89386939543914360a2978163a0a960946098406340614097a8b375b175a273914360a275329460a94098407384a084a273a0438043a34154314031) = box21924_3_gram3_run64 :=
  run_from_eq row21924Orientation.signs 32 52 0x30a990a6a396a096a9b5a684a67486a390a38693a983a083a97398739573a04360a2753297b173a1a531a0319840a5b9a3b963b973a895b791b7b197a9b597847684b674a27395439143a043a53297b176919460a9409840864063406140a3b9b4a895b7b19797b597846184b89386939543914360a2978163a0a960946098406340614097a8b375b175a273914360a275329460a94098407384a084a273a0438043a34154314031 box21924_3_gram3_run0_eq (run_from_eq row21924Orientation.signs 32 20 0x30a990a6a396a096a9b5a684a67486a390a38693a983a083a97398739573a04360a2753297b173a1a531a0319840a5b9a3b963b973a895b791b7b197a9b597847684b674a27395439143a043a53297b176919460a9409840864063406140a3b9b4a895b7b19797b5 box21924_3_gram3_run32_eq (box21924_3_gram3_run64_eq))

def box21924_3_gram3 : Tree 12 := .close 84 0x30a990a6a396a096a9b5a684a67486a390a38693a983a083a97398739573a04360a2753297b173a1a531a0319840a5b9a3b963b973a895b791b7b197a9b597847684b674a27395439143a043a53297b176919460a9409840864063406140a3b9b4a895b7b19797b597846184b89386939543914360a2978163a0a960946098406340614097a8b375b175a273914360a275329460a94098407384a084a273a0438043a34154314031
private theorem box21924_3_gram3_checked : box21924_3_gram3.checkToFrom row21924Orientation.signs (fun _ => false) box21924_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box21924_3_gram3_run (by decide +kernel)

private def box21924_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_3_gram2_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_3_gram4_run0 : Option (Grid 12) := box21924_3_gram4_run0Rows.map Grid.ofRows
private theorem box21924_3_gram4_run0_eq : (box21924_3_gram2_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_3_gram4_run0 := by decide +kernel

private theorem box21924_3_gram4_run : box21924_3_gram2_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_3_gram4_run0 :=
  box21924_3_gram4_run0_eq

def box21924_3_gram4 : Tree 12 := .close 1 0x8043
private theorem box21924_3_gram4_checked : box21924_3_gram4.checkToFrom row21924Orientation.signs (fun _ => false) box21924_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box21924_3_gram4_run (by decide +kernel)

def box21924_3_gram2 : Tree 12 := .split 24 0x60a294603210a084a2732153a051213032102153a53221303210a273215321303210738421538043a341403121303210 3 4 (144611768457824) box21924_3_gram3 box21924_3_gram4
private theorem box21924_3_gram2_checked : box21924_3_gram2.checkToFrom row21924Orientation.signs (fun _ => false) box21924_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21924_3_gram2_run box21924_3_gram2_left_eq box21924_3_gram2_right_eq box21924_3_gram3_checked box21924_3_gram4_checked

def box21924_3_gram0 : Tree 12 := .split 32 0x2153213032102153213032102153503121303210215353717351502121303210b48771a4a1842153b8714351213032105487a187b17571842153438185312130 3 4 (115960420188418) box21924_3_gram1 box21924_3_gram2
private theorem box21924_3_gram0_checked : box21924_3_gram0.checkToFrom row21924Orientation.signs (fun _ => false) box21924_3_start = true :=
  Tree.checkToFrom_split_eq box21924_3_gram0_run box21924_3_gram0_left_eq box21924_3_gram0_right_eq box21924_3_gram1_checked box21924_3_gram2_checked

def box21924_3 : CoherenceTree 12 := .box box21924_3_gram0

theorem box21924_3_checked : box21924_3.withAngles row21924Pattern row21924Orientation.signs row21924Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21924Pattern) (s := row21924Orientation.signs) (cuts := row21924Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21924_3_gram0)
    box21924_3_start_eq box21924_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
