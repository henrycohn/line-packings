module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22008_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box22008_1_start : Option (Grid 12) := box22008_1_startRows.map Grid.ofRows
private theorem box22008_1_start_eq : (some (angleStart row22008Pattern row22008Cuts (204526754952379, 205265626766245))) = box22008_1_start := by decide +kernel

private def box22008_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_1_start.bind (run row22008Orientation.signs 32 0xb175b097a587a7b5b083b153715321538051502121303210a3b8b397a587a7b5739571859875b3757183a573957321532130321073a995b773852153946021303210))).map Grid.toRows)
private def box22008_1_gram0_run0 : Option (Grid 12) := box22008_1_gram0_run0Rows.map Grid.ofRows
private theorem box22008_1_gram0_run0_eq : (box22008_1_start.bind (run row22008Orientation.signs 32 0xb175b097a587a7b5b083b153715321538051502121303210a3b8b397a587a7b5739571859875b3757183a573957321532130321073a995b773852153946021303210)) = box22008_1_gram0_run0 := by decide +kernel

private def box22008_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_1_gram0_run0.bind (run row22008Orientation.signs 1 0xb175))).map Grid.toRows)
private def box22008_1_gram0_run32 : Option (Grid 12) := box22008_1_gram0_run32Rows.map Grid.ofRows
private theorem box22008_1_gram0_run32_eq : (box22008_1_gram0_run0.bind (run row22008Orientation.signs 1 0xb175)) = box22008_1_gram0_run32 := by decide +kernel

private theorem box22008_1_gram0_run : box22008_1_start.bind (run row22008Orientation.signs 33 0xb175b097a587a7b5b083b153715321538051502121303210a3b8b397a587a7b5739571859875b3757183a573957321532130321073a995b773852153946021303210) = box22008_1_gram0_run32 :=
  run_from_eq row22008Orientation.signs 32 1 0xb175b097a587a7b5b083b153715321538051502121303210a3b8b397a587a7b5739571859875b3757183a573957321532130321073a995b773852153946021303210 box22008_1_gram0_run0_eq (box22008_1_gram0_run32_eq)

private def box22008_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_1_gram0_run32 0 0 1 11 (80316993013727) false).map Grid.toRows)
private def box22008_1_gram0_left : Option (Grid 12) := box22008_1_gram0_leftRows.map Grid.ofRows
private theorem box22008_1_gram0_left_eq : splitChild? row22008Orientation.signs box22008_1_gram0_run32 0 0 1 11 (80316993013727) false = box22008_1_gram0_left := by decide +kernel

private def box22008_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_1_gram0_run32 0 0 1 11 (80316993013727) true).map Grid.toRows)
private def box22008_1_gram0_right : Option (Grid 12) := box22008_1_gram0_rightRows.map Grid.ofRows
private theorem box22008_1_gram0_right_eq : splitChild? row22008Orientation.signs box22008_1_gram0_run32 0 0 1 11 (80316993013727) true = box22008_1_gram0_right := by decide +kernel

private def box22008_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_1_gram0_left.bind (run row22008Orientation.signs 6 0x3210a1b8a273215321303210))).map Grid.toRows)
private def box22008_1_gram1_run0 : Option (Grid 12) := box22008_1_gram1_run0Rows.map Grid.ofRows
private theorem box22008_1_gram1_run0_eq : (box22008_1_gram0_left.bind (run row22008Orientation.signs 6 0x3210a1b8a273215321303210)) = box22008_1_gram1_run0 := by decide +kernel

private theorem box22008_1_gram1_run : box22008_1_gram0_left.bind (run row22008Orientation.signs 6 0x3210a1b8a273215321303210) = box22008_1_gram1_run0 :=
  box22008_1_gram1_run0_eq

private def box22008_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_1_gram1_run0 0 0 3 11 (-123004680977283) false).map Grid.toRows)
private def box22008_1_gram1_left : Option (Grid 12) := box22008_1_gram1_leftRows.map Grid.ofRows
private theorem box22008_1_gram1_left_eq : splitChild? row22008Orientation.signs box22008_1_gram1_run0 0 0 3 11 (-123004680977283) false = box22008_1_gram1_left := by decide +kernel

private def box22008_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_1_gram1_run0 0 0 3 11 (-123004680977283) true).map Grid.toRows)
private def box22008_1_gram1_right : Option (Grid 12) := box22008_1_gram1_rightRows.map Grid.ofRows
private theorem box22008_1_gram1_right_eq : splitChild? row22008Orientation.signs box22008_1_gram1_run0 0 0 3 11 (-123004680977283) true = box22008_1_gram1_right := by decide +kernel

private def box22008_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_1_gram1_left.bind (run row22008Orientation.signs 32 0x906494a390838042943140314321213032104396639521a4a253658294602130321021a48273a25340312130321043966395867543a265826372946021303210867521a48273a25340312130321043b8b4a821a48493a273a253825343a26582842121303210867521a4a2738273a253825365922130321091b7869721a495a392a390839873a273a253715373b9a3b898b3))).map Grid.toRows)
private def box22008_1_gram2_run0 : Option (Grid 12) := box22008_1_gram2_run0Rows.map Grid.ofRows
private theorem box22008_1_gram2_run0_eq : (box22008_1_gram1_left.bind (run row22008Orientation.signs 32 0x906494a390838042943140314321213032104396639521a4a253658294602130321021a48273a25340312130321043966395867543a265826372946021303210867521a48273a25340312130321043b8b4a821a48493a273a253825343a26582842121303210867521a4a2738273a253825365922130321091b7869721a495a392a390839873a273a253715373b9a3b898b3)) = box22008_1_gram2_run0 := by decide +kernel

private def box22008_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_1_gram2_run0.bind (run row22008Orientation.signs 32 0x906494a390838042943140314321213032104396639521a4a253658294602130321021a48273a25340312130321043966395867543a265826372946021303210867521a48273a25340312130321043b8b4a8))).map Grid.toRows)
private def box22008_1_gram2_run32 : Option (Grid 12) := box22008_1_gram2_run32Rows.map Grid.ofRows
private theorem box22008_1_gram2_run32_eq : (box22008_1_gram2_run0.bind (run row22008Orientation.signs 32 0x906494a390838042943140314321213032104396639521a4a253658294602130321021a48273a25340312130321043966395867543a265826372946021303210867521a48273a25340312130321043b8b4a8)) = box22008_1_gram2_run32 := by decide +kernel

private def box22008_1_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_1_gram2_run32.bind (run row22008Orientation.signs 9 0x906494a39083804294314031432121303210))).map Grid.toRows)
private def box22008_1_gram2_run64 : Option (Grid 12) := box22008_1_gram2_run64Rows.map Grid.ofRows
private theorem box22008_1_gram2_run64_eq : (box22008_1_gram2_run32.bind (run row22008Orientation.signs 9 0x906494a39083804294314031432121303210)) = box22008_1_gram2_run64 := by decide +kernel

private theorem box22008_1_gram2_run : box22008_1_gram1_left.bind (run row22008Orientation.signs 73 0x906494a390838042943140314321213032104396639521a4a253658294602130321021a48273a25340312130321043966395867543a265826372946021303210867521a48273a25340312130321043b8b4a821a48493a273a253825343a26582842121303210867521a4a2738273a253825365922130321091b7869721a495a392a390839873a273a253715373b9a3b898b3) = box22008_1_gram2_run64 :=
  run_from_eq row22008Orientation.signs 32 41 0x906494a390838042943140314321213032104396639521a4a253658294602130321021a48273a25340312130321043966395867543a265826372946021303210867521a48273a25340312130321043b8b4a821a48493a273a253825343a26582842121303210867521a4a2738273a253825365922130321091b7869721a495a392a390839873a273a253715373b9a3b898b3 box22008_1_gram2_run0_eq (run_from_eq row22008Orientation.signs 32 9 0x906494a390838042943140314321213032104396639521a4a253658294602130321021a48273a25340312130321043966395867543a265826372946021303210867521a48273a25340312130321043b8b4a8 box22008_1_gram2_run32_eq (box22008_1_gram2_run64_eq))

def box22008_1_gram2 : Tree 12 := .close 73 0x906494a390838042943140314321213032104396639521a4a253658294602130321021a48273a25340312130321043966395867543a265826372946021303210867521a48273a25340312130321043b8b4a821a48493a273a253825343a26582842121303210867521a4a2738273a253825365922130321091b7869721a495a392a390839873a273a253715373b9a3b898b3
private theorem box22008_1_gram2_checked : box22008_1_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box22008_1_gram2_run (by decide +kernel)

private def box22008_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_1_gram1_right.bind (run row22008Orientation.signs 6 0xb753753273b8b39773b575b3))).map Grid.toRows)
private def box22008_1_gram3_run0 : Option (Grid 12) := box22008_1_gram3_run0Rows.map Grid.ofRows
private theorem box22008_1_gram3_run0_eq : (box22008_1_gram1_right.bind (run row22008Orientation.signs 6 0xb753753273b8b39773b575b3)) = box22008_1_gram3_run0 := by decide +kernel

private theorem box22008_1_gram3_run : box22008_1_gram1_right.bind (run row22008Orientation.signs 6 0xb753753273b8b39773b575b3) = box22008_1_gram3_run0 :=
  box22008_1_gram3_run0_eq

def box22008_1_gram3 : Tree 12 := .close 6 0xb753753273b8b39773b575b3
private theorem box22008_1_gram3_checked : box22008_1_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box22008_1_gram3_run (by decide +kernel)

def box22008_1_gram1 : Tree 12 := .split 6 0x3210a1b8a273215321303210 3 11 (-123004680977283) box22008_1_gram2 box22008_1_gram3
private theorem box22008_1_gram1_checked : box22008_1_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_1_gram1_run box22008_1_gram1_left_eq box22008_1_gram1_right_eq box22008_1_gram2_checked box22008_1_gram3_checked

private def box22008_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_1_gram0_right.bind (run row22008Orientation.signs 32 0x824182402130321084bab4a821a4a25382718421b4902130321084baa1b781b7a7b5b17521a4a273a253b78153718271b051b4902130321071b8b187a1b571b5a27382532153b05121303210))).map Grid.toRows)
private def box22008_1_gram4_run0 : Option (Grid 12) := box22008_1_gram4_run0Rows.map Grid.ofRows
private theorem box22008_1_gram4_run0_eq : (box22008_1_gram0_right.bind (run row22008Orientation.signs 32 0x824182402130321084bab4a821a4a25382718421b4902130321084baa1b781b7a7b5b17521a4a273a253b78153718271b051b4902130321071b8b187a1b571b5a27382532153b05121303210)) = box22008_1_gram4_run0 := by decide +kernel

private def box22008_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_1_gram4_run0.bind (run row22008Orientation.signs 6 0x824182402130321084bab4a8))).map Grid.toRows)
private def box22008_1_gram4_run32 : Option (Grid 12) := box22008_1_gram4_run32Rows.map Grid.ofRows
private theorem box22008_1_gram4_run32_eq : (box22008_1_gram4_run0.bind (run row22008Orientation.signs 6 0x824182402130321084bab4a8)) = box22008_1_gram4_run32 := by decide +kernel

private theorem box22008_1_gram4_run : box22008_1_gram0_right.bind (run row22008Orientation.signs 38 0x824182402130321084bab4a821a4a25382718421b4902130321084baa1b781b7a7b5b17521a4a273a253b78153718271b051b4902130321071b8b187a1b571b5a27382532153b05121303210) = box22008_1_gram4_run32 :=
  run_from_eq row22008Orientation.signs 32 6 0x824182402130321084bab4a821a4a25382718421b4902130321084baa1b781b7a7b5b17521a4a273a253b78153718271b051b4902130321071b8b187a1b571b5a27382532153b05121303210 box22008_1_gram4_run0_eq (box22008_1_gram4_run32_eq)

def box22008_1_gram4 : Tree 12 := .close 38 0x824182402130321084bab4a821a4a25382718421b4902130321084baa1b781b7a7b5b17521a4a273a253b78153718271b051b4902130321071b8b187a1b571b5a27382532153b05121303210
private theorem box22008_1_gram4_checked : box22008_1_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box22008_1_gram4_run (by decide +kernel)

def box22008_1_gram0 : Tree 12 := .split 33 0xb175b097a587a7b5b083b153715321538051502121303210a3b8b397a587a7b5739571859875b3757183a573957321532130321073a995b773852153946021303210 1 11 (80316993013727) box22008_1_gram1 box22008_1_gram4
private theorem box22008_1_gram0_checked : box22008_1_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_1_start = true :=
  Tree.checkToFrom_split_eq box22008_1_gram0_run box22008_1_gram0_left_eq box22008_1_gram0_right_eq box22008_1_gram1_checked box22008_1_gram4_checked

def box22008_1 : CoherenceTree 12 := .box box22008_1_gram0

theorem box22008_1_checked : box22008_1.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box22008_1_gram0)
    box22008_1_start_eq box22008_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
