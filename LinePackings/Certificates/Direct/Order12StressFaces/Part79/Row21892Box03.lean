module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21892 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21892_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21892Pattern row21892Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box21892_3_start : Option (Grid 12) := box21892_3_startRows.map Grid.ofRows
private theorem box21892_3_start_eq : (some (angleStart row21892Pattern row21892Cuts (205635062673177, 206004498580110))) = box21892_3_start := by decide +kernel

private def box21892_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_3_start.bind (run row21892Orientation.signs 25 0x215321303210a265b27321532130321021303210b2a59175b093b183b5739573b75321539572537173513251946021303210))).map Grid.toRows)
private def box21892_3_gram0_run0 : Option (Grid 12) := box21892_3_gram0_run0Rows.map Grid.ofRows
private theorem box21892_3_gram0_run0_eq : (box21892_3_start.bind (run row21892Orientation.signs 25 0x215321303210a265b27321532130321021303210b2a59175b093b183b5739573b75321539572537173513251946021303210)) = box21892_3_gram0_run0 := by decide +kernel

private theorem box21892_3_gram0_run : box21892_3_start.bind (run row21892Orientation.signs 25 0x215321303210a265b27321532130321021303210b2a59175b093b183b5739573b75321539572537173513251946021303210) = box21892_3_gram0_run0 :=
  box21892_3_gram0_run0_eq

private def box21892_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_3_gram0_run0 0 0 2 11 (-101780267470709) false).map Grid.toRows)
private def box21892_3_gram0_left : Option (Grid 12) := box21892_3_gram0_leftRows.map Grid.ofRows
private theorem box21892_3_gram0_left_eq : splitChild? row21892Orientation.signs box21892_3_gram0_run0 0 0 2 11 (-101780267470709) false = box21892_3_gram0_left := by decide +kernel

private def box21892_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_3_gram0_run0 0 0 2 11 (-101780267470709) true).map Grid.toRows)
private def box21892_3_gram0_right : Option (Grid 12) := box21892_3_gram0_rightRows.map Grid.ofRows
private theorem box21892_3_gram0_right_eq : splitChild? row21892Orientation.signs box21892_3_gram0_run0 0 0 2 11 (-101780267470709) true = box21892_3_gram0_right := by decide +kernel

private def box21892_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_3_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210))).map Grid.toRows)
private def box21892_3_gram1_run0 : Option (Grid 12) := box21892_3_gram1_run0Rows.map Grid.ofRows
private theorem box21892_3_gram1_run0_eq : (box21892_3_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210)) = box21892_3_gram1_run0 := by decide +kernel

private theorem box21892_3_gram1_run : box21892_3_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210) = box21892_3_gram1_run0 :=
  box21892_3_gram1_run0_eq

def box21892_3_gram1 : Tree 12 := .close 3 0xb352b5323210
private theorem box21892_3_gram1_checked : box21892_3_gram1.checkToFrom row21892Orientation.signs (fun _ => false) box21892_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box21892_3_gram1_run (by decide +kernel)

private def box21892_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_3_gram0_right.bind (run row21892Orientation.signs 26 0x73b8b732321073b8b2532153b73250212130321073b84286b2532153b73221303210b25321532130321082b3b253215321303210))).map Grid.toRows)
private def box21892_3_gram2_run0 : Option (Grid 12) := box21892_3_gram2_run0Rows.map Grid.ofRows
private theorem box21892_3_gram2_run0_eq : (box21892_3_gram0_right.bind (run row21892Orientation.signs 26 0x73b8b732321073b8b2532153b73250212130321073b84286b2532153b73221303210b25321532130321082b3b253215321303210)) = box21892_3_gram2_run0 := by decide +kernel

private theorem box21892_3_gram2_run : box21892_3_gram0_right.bind (run row21892Orientation.signs 26 0x73b8b732321073b8b2532153b73250212130321073b84286b2532153b73221303210b25321532130321082b3b253215321303210) = box21892_3_gram2_run0 :=
  box21892_3_gram2_run0_eq

private def box21892_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_3_gram2_run0 0 0 3 10 (-14369355309183) false).map Grid.toRows)
private def box21892_3_gram2_left : Option (Grid 12) := box21892_3_gram2_leftRows.map Grid.ofRows
private theorem box21892_3_gram2_left_eq : splitChild? row21892Orientation.signs box21892_3_gram2_run0 0 0 3 10 (-14369355309183) false = box21892_3_gram2_left := by decide +kernel

private def box21892_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_3_gram2_run0 0 0 3 10 (-14369355309183) true).map Grid.toRows)
private def box21892_3_gram2_right : Option (Grid 12) := box21892_3_gram2_rightRows.map Grid.ofRows
private theorem box21892_3_gram2_right_eq : splitChild? row21892Orientation.signs box21892_3_gram2_run0 0 0 3 10 (-14369355309183) true = box21892_3_gram2_right := by decide +kernel

private def box21892_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_3_gram2_left.bind (run row21892Orientation.signs 19 0xa983a3b2a8b9a3b9a9b8b2a5a9b3a8b3a2b3b273b532a8b9a3b9a9b873b8a9b3a8b3b273b732))).map Grid.toRows)
private def box21892_3_gram3_run0 : Option (Grid 12) := box21892_3_gram3_run0Rows.map Grid.ofRows
private theorem box21892_3_gram3_run0_eq : (box21892_3_gram2_left.bind (run row21892Orientation.signs 19 0xa983a3b2a8b9a3b9a9b8b2a5a9b3a8b3a2b3b273b532a8b9a3b9a9b873b8a9b3a8b3b273b732)) = box21892_3_gram3_run0 := by decide +kernel

private theorem box21892_3_gram3_run : box21892_3_gram2_left.bind (run row21892Orientation.signs 19 0xa983a3b2a8b9a3b9a9b8b2a5a9b3a8b3a2b3b273b532a8b9a3b9a9b873b8a9b3a8b3b273b732) = box21892_3_gram3_run0 :=
  box21892_3_gram3_run0_eq

def box21892_3_gram3 : Tree 12 := .close 19 0xa983a3b2a8b9a3b9a9b8b2a5a9b3a8b3a2b3b273b532a8b9a3b9a9b873b8a9b3a8b3b273b732
private theorem box21892_3_gram3_checked : box21892_3_gram3.checkToFrom row21892Orientation.signs (fun _ => false) box21892_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box21892_3_gram3_run (by decide +kernel)

private def box21892_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_3_gram2_right.bind (run row21892Orientation.signs 32 0xb1985497a186b1a59573b2739173a05361b273b8b198a186b1a5b273917361b2b732b5327532a34173b8b198a186b1a5b273917361b2b732b532435173b8b1985497a186b1a5b273917361b2b73273b8b198a186b1a5b273917361b2b732b53273b8b198a186b2739173b73273b8b73273b8b73273b8b732))).map Grid.toRows)
private def box21892_3_gram4_run0 : Option (Grid 12) := box21892_3_gram4_run0Rows.map Grid.ofRows
private theorem box21892_3_gram4_run0_eq : (box21892_3_gram2_right.bind (run row21892Orientation.signs 32 0xb1985497a186b1a59573b2739173a05361b273b8b198a186b1a5b273917361b2b732b5327532a34173b8b198a186b1a5b273917361b2b732b532435173b8b1985497a186b1a5b273917361b2b73273b8b198a186b1a5b273917361b2b732b53273b8b198a186b2739173b73273b8b73273b8b73273b8b732)) = box21892_3_gram4_run0 := by decide +kernel

private def box21892_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_3_gram4_run0.bind (run row21892Orientation.signs 28 0xb1985497a186b1a59573b2739173a05361b273b8b198a186b1a5b273917361b2b732b5327532a34173b8b198a186b1a5b273917361b2b732))).map Grid.toRows)
private def box21892_3_gram4_run32 : Option (Grid 12) := box21892_3_gram4_run32Rows.map Grid.ofRows
private theorem box21892_3_gram4_run32_eq : (box21892_3_gram4_run0.bind (run row21892Orientation.signs 28 0xb1985497a186b1a59573b2739173a05361b273b8b198a186b1a5b273917361b2b732b5327532a34173b8b198a186b1a5b273917361b2b732)) = box21892_3_gram4_run32 := by decide +kernel

private theorem box21892_3_gram4_run : box21892_3_gram2_right.bind (run row21892Orientation.signs 60 0xb1985497a186b1a59573b2739173a05361b273b8b198a186b1a5b273917361b2b732b5327532a34173b8b198a186b1a5b273917361b2b732b532435173b8b1985497a186b1a5b273917361b2b73273b8b198a186b1a5b273917361b2b732b53273b8b198a186b2739173b73273b8b73273b8b73273b8b732) = box21892_3_gram4_run32 :=
  run_from_eq row21892Orientation.signs 32 28 0xb1985497a186b1a59573b2739173a05361b273b8b198a186b1a5b273917361b2b732b5327532a34173b8b198a186b1a5b273917361b2b732b532435173b8b1985497a186b1a5b273917361b2b73273b8b198a186b1a5b273917361b2b732b53273b8b198a186b2739173b73273b8b73273b8b73273b8b732 box21892_3_gram4_run0_eq (box21892_3_gram4_run32_eq)

private def box21892_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_3_gram4_run32 0 0 0 10 (24620260773520) false).map Grid.toRows)
private def box21892_3_gram4_left : Option (Grid 12) := box21892_3_gram4_leftRows.map Grid.ofRows
private theorem box21892_3_gram4_left_eq : splitChild? row21892Orientation.signs box21892_3_gram4_run32 0 0 0 10 (24620260773520) false = box21892_3_gram4_left := by decide +kernel

private def box21892_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_3_gram4_run32 0 0 0 10 (24620260773520) true).map Grid.toRows)
private def box21892_3_gram4_right : Option (Grid 12) := box21892_3_gram4_rightRows.map Grid.ofRows
private theorem box21892_3_gram4_right_eq : splitChild? row21892Orientation.signs box21892_3_gram4_run32 0 0 0 10 (24620260773520) true = box21892_3_gram4_right := by decide +kernel

private def box21892_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_3_gram4_left.bind (run row21892Orientation.signs 8 0xb2a5a2b3b2a3a253a3b2a390a960a240))).map Grid.toRows)
private def box21892_3_gram5_run0 : Option (Grid 12) := box21892_3_gram5_run0Rows.map Grid.ofRows
private theorem box21892_3_gram5_run0_eq : (box21892_3_gram4_left.bind (run row21892Orientation.signs 8 0xb2a5a2b3b2a3a253a3b2a390a960a240)) = box21892_3_gram5_run0 := by decide +kernel

private theorem box21892_3_gram5_run : box21892_3_gram4_left.bind (run row21892Orientation.signs 8 0xb2a5a2b3b2a3a253a3b2a390a960a240) = box21892_3_gram5_run0 :=
  box21892_3_gram5_run0_eq

def box21892_3_gram5 : Tree 12 := .close 8 0xb2a5a2b3b2a3a253a3b2a390a960a240
private theorem box21892_3_gram5_checked : box21892_3_gram5.checkToFrom row21892Orientation.signs (fun _ => false) box21892_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box21892_3_gram5_run (by decide +kernel)

private def box21892_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_3_gram4_right.bind (run row21892Orientation.signs 7 0x61b2a341a186b1a561b2b5324351))).map Grid.toRows)
private def box21892_3_gram6_run0 : Option (Grid 12) := box21892_3_gram6_run0Rows.map Grid.ofRows
private theorem box21892_3_gram6_run0_eq : (box21892_3_gram4_right.bind (run row21892Orientation.signs 7 0x61b2a341a186b1a561b2b5324351)) = box21892_3_gram6_run0 := by decide +kernel

private theorem box21892_3_gram6_run : box21892_3_gram4_right.bind (run row21892Orientation.signs 7 0x61b2a341a186b1a561b2b5324351) = box21892_3_gram6_run0 :=
  box21892_3_gram6_run0_eq

private def box21892_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_3_gram6_run0 0 0 3 10 (81430709051268) false).map Grid.toRows)
private def box21892_3_gram6_left : Option (Grid 12) := box21892_3_gram6_leftRows.map Grid.ofRows
private theorem box21892_3_gram6_left_eq : splitChild? row21892Orientation.signs box21892_3_gram6_run0 0 0 3 10 (81430709051268) false = box21892_3_gram6_left := by decide +kernel

private def box21892_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_3_gram6_run0 0 0 3 10 (81430709051268) true).map Grid.toRows)
private def box21892_3_gram6_right : Option (Grid 12) := box21892_3_gram6_rightRows.map Grid.ofRows
private theorem box21892_3_gram6_right_eq : splitChild? row21892Orientation.signs box21892_3_gram6_run0 0 0 3 10 (81430709051268) true = box21892_3_gram6_right := by decide +kernel

private def box21892_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_3_gram6_left.bind (run row21892Orientation.signs 2 0xb2a3a253))).map Grid.toRows)
private def box21892_3_gram7_run0 : Option (Grid 12) := box21892_3_gram7_run0Rows.map Grid.ofRows
private theorem box21892_3_gram7_run0_eq : (box21892_3_gram6_left.bind (run row21892Orientation.signs 2 0xb2a3a253)) = box21892_3_gram7_run0 := by decide +kernel

private theorem box21892_3_gram7_run : box21892_3_gram6_left.bind (run row21892Orientation.signs 2 0xb2a3a253) = box21892_3_gram7_run0 :=
  box21892_3_gram7_run0_eq

def box21892_3_gram7 : Tree 12 := .close 2 0xb2a3a253
private theorem box21892_3_gram7_checked : box21892_3_gram7.checkToFrom row21892Orientation.signs (fun _ => false) box21892_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box21892_3_gram7_run (by decide +kernel)

private def box21892_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_3_gram6_right.bind (run row21892Orientation.signs 11 0xb03232a1a341b231a231b031a186b1a5a8b3a253a153))).map Grid.toRows)
private def box21892_3_gram8_run0 : Option (Grid 12) := box21892_3_gram8_run0Rows.map Grid.ofRows
private theorem box21892_3_gram8_run0_eq : (box21892_3_gram6_right.bind (run row21892Orientation.signs 11 0xb03232a1a341b231a231b031a186b1a5a8b3a253a153)) = box21892_3_gram8_run0 := by decide +kernel

private theorem box21892_3_gram8_run : box21892_3_gram6_right.bind (run row21892Orientation.signs 11 0xb03232a1a341b231a231b031a186b1a5a8b3a253a153) = box21892_3_gram8_run0 :=
  box21892_3_gram8_run0_eq

def box21892_3_gram8 : Tree 12 := .close 11 0xb03232a1a341b231a231b031a186b1a5a8b3a253a153
private theorem box21892_3_gram8_checked : box21892_3_gram8.checkToFrom row21892Orientation.signs (fun _ => false) box21892_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box21892_3_gram8_run (by decide +kernel)

def box21892_3_gram6 : Tree 12 := .split 7 0x61b2a341a186b1a561b2b5324351 3 10 (81430709051268) box21892_3_gram7 box21892_3_gram8
private theorem box21892_3_gram6_checked : box21892_3_gram6.checkToFrom row21892Orientation.signs (fun _ => false) box21892_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box21892_3_gram6_run box21892_3_gram6_left_eq box21892_3_gram6_right_eq box21892_3_gram7_checked box21892_3_gram8_checked

def box21892_3_gram4 : Tree 12 := .split 60 0xb1985497a186b1a59573b2739173a05361b273b8b198a186b1a5b273917361b2b732b5327532a34173b8b198a186b1a5b273917361b2b732b532435173b8b1985497a186b1a5b273917361b2b73273b8b198a186b1a5b273917361b2b732b53273b8b198a186b2739173b73273b8b73273b8b73273b8b732 0 10 (24620260773520) box21892_3_gram5 box21892_3_gram6
private theorem box21892_3_gram4_checked : box21892_3_gram4.checkToFrom row21892Orientation.signs (fun _ => false) box21892_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box21892_3_gram4_run box21892_3_gram4_left_eq box21892_3_gram4_right_eq box21892_3_gram5_checked box21892_3_gram6_checked

def box21892_3_gram2 : Tree 12 := .split 26 0x73b8b732321073b8b2532153b73250212130321073b84286b2532153b73221303210b25321532130321082b3b253215321303210 3 10 (-14369355309183) box21892_3_gram3 box21892_3_gram4
private theorem box21892_3_gram2_checked : box21892_3_gram2.checkToFrom row21892Orientation.signs (fun _ => false) box21892_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21892_3_gram2_run box21892_3_gram2_left_eq box21892_3_gram2_right_eq box21892_3_gram3_checked box21892_3_gram4_checked

def box21892_3_gram0 : Tree 12 := .split 25 0x215321303210a265b27321532130321021303210b2a59175b093b183b5739573b75321539572537173513251946021303210 2 11 (-101780267470709) box21892_3_gram1 box21892_3_gram2
private theorem box21892_3_gram0_checked : box21892_3_gram0.checkToFrom row21892Orientation.signs (fun _ => false) box21892_3_start = true :=
  Tree.checkToFrom_split_eq box21892_3_gram0_run box21892_3_gram0_left_eq box21892_3_gram0_right_eq box21892_3_gram1_checked box21892_3_gram2_checked

def box21892_3 : CoherenceTree 12 := .box box21892_3_gram0

theorem box21892_3_checked : box21892_3.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21892Pattern) (s := row21892Orientation.signs) (cuts := row21892Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21892_3_gram0)
    box21892_3_start_eq box21892_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
