module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21892 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21892_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21892Pattern row21892Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box21892_2_start : Option (Grid 12) := box21892_2_startRows.map Grid.ofRows
private theorem box21892_2_start_eq : (some (angleStart row21892Pattern row21892Cuts (205265626766245, 205635062673177))) = box21892_2_start := by decide +kernel

private def box21892_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_2_start.bind (run row21892Orientation.signs 32 0x73b8b273b75321537532213032102130321073b8b753215375322130321073b8b75321532130321073b8b75321532130321073b8b75321532130321073b8a1869175b093b183b5739573b753215395725371735121303210))).map Grid.toRows)
private def box21892_2_gram0_run0 : Option (Grid 12) := box21892_2_gram0_run0Rows.map Grid.ofRows
private theorem box21892_2_gram0_run0_eq : (box21892_2_start.bind (run row21892Orientation.signs 32 0x73b8b273b75321537532213032102130321073b8b753215375322130321073b8b75321532130321073b8b75321532130321073b8b75321532130321073b8a1869175b093b183b5739573b753215395725371735121303210)) = box21892_2_gram0_run0 := by decide +kernel

private def box21892_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_2_gram0_run0.bind (run row21892Orientation.signs 12 0x73b8b273b75321537532213032102130321073b8b7532153))).map Grid.toRows)
private def box21892_2_gram0_run32 : Option (Grid 12) := box21892_2_gram0_run32Rows.map Grid.ofRows
private theorem box21892_2_gram0_run32_eq : (box21892_2_gram0_run0.bind (run row21892Orientation.signs 12 0x73b8b273b75321537532213032102130321073b8b7532153)) = box21892_2_gram0_run32 := by decide +kernel

private theorem box21892_2_gram0_run : box21892_2_start.bind (run row21892Orientation.signs 44 0x73b8b273b75321537532213032102130321073b8b753215375322130321073b8b75321532130321073b8b75321532130321073b8b75321532130321073b8a1869175b093b183b5739573b753215395725371735121303210) = box21892_2_gram0_run32 :=
  run_from_eq row21892Orientation.signs 32 12 0x73b8b273b75321537532213032102130321073b8b753215375322130321073b8b75321532130321073b8b75321532130321073b8b75321532130321073b8a1869175b093b183b5739573b753215395725371735121303210 box21892_2_gram0_run0_eq (box21892_2_gram0_run32_eq)

private def box21892_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_2_gram0_run32 0 0 2 11 (-103720117340713) false).map Grid.toRows)
private def box21892_2_gram0_left : Option (Grid 12) := box21892_2_gram0_leftRows.map Grid.ofRows
private theorem box21892_2_gram0_left_eq : splitChild? row21892Orientation.signs box21892_2_gram0_run32 0 0 2 11 (-103720117340713) false = box21892_2_gram0_left := by decide +kernel

private def box21892_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_2_gram0_run32 0 0 2 11 (-103720117340713) true).map Grid.toRows)
private def box21892_2_gram0_right : Option (Grid 12) := box21892_2_gram0_rightRows.map Grid.ofRows
private theorem box21892_2_gram0_right_eq : splitChild? row21892Orientation.signs box21892_2_gram0_run32 0 0 2 11 (-103720117340713) true = box21892_2_gram0_right := by decide +kernel

private def box21892_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_2_gram0_left.bind (run row21892Orientation.signs 2 0xb352b532))).map Grid.toRows)
private def box21892_2_gram1_run0 : Option (Grid 12) := box21892_2_gram1_run0Rows.map Grid.ofRows
private theorem box21892_2_gram1_run0_eq : (box21892_2_gram0_left.bind (run row21892Orientation.signs 2 0xb352b532)) = box21892_2_gram1_run0 := by decide +kernel

private theorem box21892_2_gram1_run : box21892_2_gram0_left.bind (run row21892Orientation.signs 2 0xb352b532) = box21892_2_gram1_run0 :=
  box21892_2_gram1_run0_eq

def box21892_2_gram1 : Tree 12 := .close 2 0xb352b532
private theorem box21892_2_gram1_checked : box21892_2_gram1.checkToFrom row21892Orientation.signs (fun _ => false) box21892_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box21892_2_gram1_run (by decide +kernel)

private def box21892_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_2_gram0_right.bind (run row21892Orientation.signs 32 0xb032b051b231b031b198b1a581b39173b53273b8b198a186b2a5b1a581b39173b25361b2b732b5325021321073b8b198a186b1a5b273917361b2b732b532b1322130321073b8a186b2a5b1a5b253215361b2b732b5322130321073b8b198b1a5b573b2739173b753b2532153753221303210))).map Grid.toRows)
private def box21892_2_gram2_run0 : Option (Grid 12) := box21892_2_gram2_run0Rows.map Grid.ofRows
private theorem box21892_2_gram2_run0_eq : (box21892_2_gram0_right.bind (run row21892Orientation.signs 32 0xb032b051b231b031b198b1a581b39173b53273b8b198a186b2a5b1a581b39173b25361b2b732b5325021321073b8b198a186b1a5b273917361b2b732b532b1322130321073b8a186b2a5b1a5b253215361b2b732b5322130321073b8b198b1a5b573b2739173b753b2532153753221303210)) = box21892_2_gram2_run0 := by decide +kernel

private def box21892_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_2_gram2_run0.bind (run row21892Orientation.signs 25 0xb032b051b231b031b198b1a581b39173b53273b8b198a186b2a5b1a581b39173b25361b2b732b5325021321073b8b198a186))).map Grid.toRows)
private def box21892_2_gram2_run32 : Option (Grid 12) := box21892_2_gram2_run32Rows.map Grid.ofRows
private theorem box21892_2_gram2_run32_eq : (box21892_2_gram2_run0.bind (run row21892Orientation.signs 25 0xb032b051b231b031b198b1a581b39173b53273b8b198a186b2a5b1a581b39173b25361b2b732b5325021321073b8b198a186)) = box21892_2_gram2_run32 := by decide +kernel

private theorem box21892_2_gram2_run : box21892_2_gram0_right.bind (run row21892Orientation.signs 57 0xb032b051b231b031b198b1a581b39173b53273b8b198a186b2a5b1a581b39173b25361b2b732b5325021321073b8b198a186b1a5b273917361b2b732b532b1322130321073b8a186b2a5b1a5b253215361b2b732b5322130321073b8b198b1a5b573b2739173b753b2532153753221303210) = box21892_2_gram2_run32 :=
  run_from_eq row21892Orientation.signs 32 25 0xb032b051b231b031b198b1a581b39173b53273b8b198a186b2a5b1a581b39173b25361b2b732b5325021321073b8b198a186b1a5b273917361b2b732b532b1322130321073b8a186b2a5b1a5b253215361b2b732b5322130321073b8b198b1a5b573b2739173b753b2532153753221303210 box21892_2_gram2_run0_eq (box21892_2_gram2_run32_eq)

def box21892_2_gram2 : Tree 12 := .close 57 0xb032b051b231b031b198b1a581b39173b53273b8b198a186b2a5b1a581b39173b25361b2b732b5325021321073b8b198a186b1a5b273917361b2b732b532b1322130321073b8a186b2a5b1a5b253215361b2b732b5322130321073b8b198b1a5b573b2739173b753b2532153753221303210
private theorem box21892_2_gram2_checked : box21892_2_gram2.checkToFrom row21892Orientation.signs (fun _ => false) box21892_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box21892_2_gram2_run (by decide +kernel)

def box21892_2_gram0 : Tree 12 := .split 44 0x73b8b273b75321537532213032102130321073b8b753215375322130321073b8b75321532130321073b8b75321532130321073b8b75321532130321073b8a1869175b093b183b5739573b753215395725371735121303210 2 11 (-103720117340713) box21892_2_gram1 box21892_2_gram2
private theorem box21892_2_gram0_checked : box21892_2_gram0.checkToFrom row21892Orientation.signs (fun _ => false) box21892_2_start = true :=
  Tree.checkToFrom_split_eq box21892_2_gram0_run box21892_2_gram0_left_eq box21892_2_gram0_right_eq box21892_2_gram1_checked box21892_2_gram2_checked

def box21892_2 : CoherenceTree 12 := .box box21892_2_gram0

theorem box21892_2_checked : box21892_2.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21892Pattern) (s := row21892Orientation.signs) (cuts := row21892Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box21892_2_gram0)
    box21892_2_start_eq box21892_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
