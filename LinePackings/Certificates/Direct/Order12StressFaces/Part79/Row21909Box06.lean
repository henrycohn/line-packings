module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21909_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21909Pattern row21909Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box21909_6_start : Option (Grid 12) := box21909_6_startRows.map Grid.ofRows
private theorem box21909_6_start_eq : (some (angleStart row21909Pattern row21909Cuts (206373934487043, 206743370393976))) = box21909_6_start := by decide +kernel

private def box21909_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_6_start.bind (run row21909Orientation.signs 32 0xb094769198719761a0515431503196b491b4a1649783928382532153b05296b1b491b3915371b261983150315021619021303210738596b491b461b4b8532153b491439153713210738591b4a1949764b49153717351914021303210))).map Grid.toRows)
private def box21909_6_gram0_run0 : Option (Grid 12) := box21909_6_gram0_run0Rows.map Grid.ofRows
private theorem box21909_6_gram0_run0_eq : (box21909_6_start.bind (run row21909Orientation.signs 32 0xb094769198719761a0515431503196b491b4a1649783928382532153b05296b1b491b3915371b261983150315021619021303210738596b491b461b4b8532153b491439153713210738591b4a1949764b49153717351914021303210)) = box21909_6_gram0_run0 := by decide +kernel

private def box21909_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_6_gram0_run0.bind (run row21909Orientation.signs 14 0xb094769198719761a0515431503196b491b4a1649783928382532153))).map Grid.toRows)
private def box21909_6_gram0_run32 : Option (Grid 12) := box21909_6_gram0_run32Rows.map Grid.ofRows
private theorem box21909_6_gram0_run32_eq : (box21909_6_gram0_run0.bind (run row21909Orientation.signs 14 0xb094769198719761a0515431503196b491b4a1649783928382532153)) = box21909_6_gram0_run32 := by decide +kernel

private theorem box21909_6_gram0_run : box21909_6_start.bind (run row21909Orientation.signs 46 0xb094769198719761a0515431503196b491b4a1649783928382532153b05296b1b491b3915371b261983150315021619021303210738596b491b461b4b8532153b491439153713210738591b4a1949764b49153717351914021303210) = box21909_6_gram0_run32 :=
  run_from_eq row21909Orientation.signs 32 14 0xb094769198719761a0515431503196b491b4a1649783928382532153b05296b1b491b3915371b261983150315021619021303210738596b491b461b4b8532153b491439153713210738591b4a1949764b49153717351914021303210 box21909_6_gram0_run0_eq (box21909_6_gram0_run32_eq)

private def box21909_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_6_gram0_run32 0 0 0 11 (31880482510992) false).map Grid.toRows)
private def box21909_6_gram0_left : Option (Grid 12) := box21909_6_gram0_leftRows.map Grid.ofRows
private theorem box21909_6_gram0_left_eq : splitChild? row21909Orientation.signs box21909_6_gram0_run32 0 0 0 11 (31880482510992) false = box21909_6_gram0_left := by decide +kernel

private def box21909_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_6_gram0_run32 0 0 0 11 (31880482510992) true).map Grid.toRows)
private def box21909_6_gram0_right : Option (Grid 12) := box21909_6_gram0_rightRows.map Grid.ofRows
private theorem box21909_6_gram0_right_eq : splitChild? row21909Orientation.signs box21909_6_gram0_run32 0 0 0 11 (31880482510992) true = box21909_6_gram0_right := by decide +kernel

private def box21909_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_6_gram0_left.bind (run row21909Orientation.signs 2 0xb490b460))).map Grid.toRows)
private def box21909_6_gram1_run0 : Option (Grid 12) := box21909_6_gram1_run0Rows.map Grid.ofRows
private theorem box21909_6_gram1_run0_eq : (box21909_6_gram0_left.bind (run row21909Orientation.signs 2 0xb490b460)) = box21909_6_gram1_run0 := by decide +kernel

private theorem box21909_6_gram1_run : box21909_6_gram0_left.bind (run row21909Orientation.signs 2 0xb490b460) = box21909_6_gram1_run0 :=
  box21909_6_gram1_run0_eq

def box21909_6_gram1 : Tree 12 := .close 2 0xb490b460
private theorem box21909_6_gram1_checked : box21909_6_gram1.checkToFrom row21909Orientation.signs (fun _ => false) box21909_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box21909_6_gram1_run (by decide +kernel)

private def box21909_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_6_gram0_right.bind (run row21909Orientation.signs 24 0xb754b052b281b821b8a98253ba2121309210321021538271213032102153213032102153213032102153b09121303210))).map Grid.toRows)
private def box21909_6_gram2_run0 : Option (Grid 12) := box21909_6_gram2_run0Rows.map Grid.ofRows
private theorem box21909_6_gram2_run0_eq : (box21909_6_gram0_right.bind (run row21909Orientation.signs 24 0xb754b052b281b821b8a98253ba2121309210321021538271213032102153213032102153213032102153b09121303210)) = box21909_6_gram2_run0 := by decide +kernel

private theorem box21909_6_gram2_run : box21909_6_gram0_right.bind (run row21909Orientation.signs 24 0xb754b052b281b821b8a98253ba2121309210321021538271213032102153213032102153213032102153b09121303210) = box21909_6_gram2_run0 :=
  box21909_6_gram2_run0_eq

private def box21909_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_6_gram2_run0 0 0 7 11 (-69977986899544) false).map Grid.toRows)
private def box21909_6_gram2_left : Option (Grid 12) := box21909_6_gram2_leftRows.map Grid.ofRows
private theorem box21909_6_gram2_left_eq : splitChild? row21909Orientation.signs box21909_6_gram2_run0 0 0 7 11 (-69977986899544) false = box21909_6_gram2_left := by decide +kernel

private def box21909_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_6_gram2_run0 0 0 7 11 (-69977986899544) true).map Grid.toRows)
private def box21909_6_gram2_right : Option (Grid 12) := box21909_6_gram2_rightRows.map Grid.ofRows
private theorem box21909_6_gram2_right_eq : splitChild? row21909Orientation.signs box21909_6_gram2_run0 0 0 7 11 (-69977986899544) true = box21909_6_gram2_right := by decide +kernel

private def box21909_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_6_gram2_left.bind (run row21909Orientation.signs 1 0xb871))).map Grid.toRows)
private def box21909_6_gram3_run0 : Option (Grid 12) := box21909_6_gram3_run0Rows.map Grid.ofRows
private theorem box21909_6_gram3_run0_eq : (box21909_6_gram2_left.bind (run row21909Orientation.signs 1 0xb871)) = box21909_6_gram3_run0 := by decide +kernel

private theorem box21909_6_gram3_run : box21909_6_gram2_left.bind (run row21909Orientation.signs 1 0xb871) = box21909_6_gram3_run0 :=
  box21909_6_gram3_run0_eq

def box21909_6_gram3 : Tree 12 := .close 1 0xb871
private theorem box21909_6_gram3_checked : box21909_6_gram3.checkToFrom row21909Orientation.signs (fun _ => false) box21909_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box21909_6_gram3_run (by decide +kernel)

private def box21909_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_6_gram2_right.bind (run row21909Orientation.signs 1 0xb781))).map Grid.toRows)
private def box21909_6_gram4_run0 : Option (Grid 12) := box21909_6_gram4_run0Rows.map Grid.ofRows
private theorem box21909_6_gram4_run0_eq : (box21909_6_gram2_right.bind (run row21909Orientation.signs 1 0xb781)) = box21909_6_gram4_run0 := by decide +kernel

private theorem box21909_6_gram4_run : box21909_6_gram2_right.bind (run row21909Orientation.signs 1 0xb781) = box21909_6_gram4_run0 :=
  box21909_6_gram4_run0_eq

private def box21909_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_6_gram4_run0 0 0 0 10 (14051474452258) false).map Grid.toRows)
private def box21909_6_gram4_left : Option (Grid 12) := box21909_6_gram4_leftRows.map Grid.ofRows
private theorem box21909_6_gram4_left_eq : splitChild? row21909Orientation.signs box21909_6_gram4_run0 0 0 0 10 (14051474452258) false = box21909_6_gram4_left := by decide +kernel

private def box21909_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_6_gram4_run0 0 0 0 10 (14051474452258) true).map Grid.toRows)
private def box21909_6_gram4_right : Option (Grid 12) := box21909_6_gram4_rightRows.map Grid.ofRows
private theorem box21909_6_gram4_right_eq : splitChild? row21909Orientation.signs box21909_6_gram4_run0 0 0 0 10 (14051474452258) true = box21909_6_gram4_right := by decide +kernel

private def box21909_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_6_gram4_left.bind (run row21909Orientation.signs 22 0xba2121b0ba90b190ba40b0a9a0b5b052ba2150212190ba40b2a9b0a992b6a0b5b052b2a1ba2196a0a190ba40))).map Grid.toRows)
private def box21909_6_gram5_run0 : Option (Grid 12) := box21909_6_gram5_run0Rows.map Grid.ofRows
private theorem box21909_6_gram5_run0_eq : (box21909_6_gram4_left.bind (run row21909Orientation.signs 22 0xba2121b0ba90b190ba40b0a9a0b5b052ba2150212190ba40b2a9b0a992b6a0b5b052b2a1ba2196a0a190ba40)) = box21909_6_gram5_run0 := by decide +kernel

private theorem box21909_6_gram5_run : box21909_6_gram4_left.bind (run row21909Orientation.signs 22 0xba2121b0ba90b190ba40b0a9a0b5b052ba2150212190ba40b2a9b0a992b6a0b5b052b2a1ba2196a0a190ba40) = box21909_6_gram5_run0 :=
  box21909_6_gram5_run0_eq

def box21909_6_gram5 : Tree 12 := .close 22 0xba2121b0ba90b190ba40b0a9a0b5b052ba2150212190ba40b2a9b0a992b6a0b5b052b2a1ba2196a0a190ba40
private theorem box21909_6_gram5_checked : box21909_6_gram5.checkToFrom row21909Orientation.signs (fun _ => false) box21909_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box21909_6_gram5_run (by decide +kernel)

private theorem box21909_6_gram6_run : box21909_6_gram4_right.bind (run row21909Orientation.signs 0 0x0) = box21909_6_gram4_right :=
  run_from_zero row21909Orientation.signs 0 box21909_6_gram4_right

private def box21909_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_6_gram4_right 0 0 7 11 (53895742431637) false).map Grid.toRows)
private def box21909_6_gram6_left : Option (Grid 12) := box21909_6_gram6_leftRows.map Grid.ofRows
private theorem box21909_6_gram6_left_eq : splitChild? row21909Orientation.signs box21909_6_gram4_right 0 0 7 11 (53895742431637) false = box21909_6_gram6_left := by decide +kernel

private def box21909_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_6_gram4_right 0 0 7 11 (53895742431637) true).map Grid.toRows)
private def box21909_6_gram6_right : Option (Grid 12) := box21909_6_gram6_rightRows.map Grid.ofRows
private theorem box21909_6_gram6_right_eq : splitChild? row21909Orientation.signs box21909_6_gram4_right 0 0 7 11 (53895742431637) true = box21909_6_gram6_right := by decide +kernel

private def box21909_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_6_gram6_left.bind (run row21909Orientation.signs 6 0x87b5b785b89398b1b375b871))).map Grid.toRows)
private def box21909_6_gram7_run0 : Option (Grid 12) := box21909_6_gram7_run0Rows.map Grid.ofRows
private theorem box21909_6_gram7_run0_eq : (box21909_6_gram6_left.bind (run row21909Orientation.signs 6 0x87b5b785b89398b1b375b871)) = box21909_6_gram7_run0 := by decide +kernel

private theorem box21909_6_gram7_run : box21909_6_gram6_left.bind (run row21909Orientation.signs 6 0x87b5b785b89398b1b375b871) = box21909_6_gram7_run0 :=
  box21909_6_gram7_run0_eq

def box21909_6_gram7 : Tree 12 := .close 6 0x87b5b785b89398b1b375b871
private theorem box21909_6_gram7_checked : box21909_6_gram7.checkToFrom row21909Orientation.signs (fun _ => false) box21909_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box21909_6_gram7_run (by decide +kernel)

private def box21909_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_6_gram6_right.bind (run row21909Orientation.signs 24 0xb4214290b19021909120429792b6b17597b49674b762b052769197819871b271976196b0b762b052b210b2a992b6b275))).map Grid.toRows)
private def box21909_6_gram8_run0 : Option (Grid 12) := box21909_6_gram8_run0Rows.map Grid.ofRows
private theorem box21909_6_gram8_run0_eq : (box21909_6_gram6_right.bind (run row21909Orientation.signs 24 0xb4214290b19021909120429792b6b17597b49674b762b052769197819871b271976196b0b762b052b210b2a992b6b275)) = box21909_6_gram8_run0 := by decide +kernel

private theorem box21909_6_gram8_run : box21909_6_gram6_right.bind (run row21909Orientation.signs 24 0xb4214290b19021909120429792b6b17597b49674b762b052769197819871b271976196b0b762b052b210b2a992b6b275) = box21909_6_gram8_run0 :=
  box21909_6_gram8_run0_eq

def box21909_6_gram8 : Tree 12 := .close 24 0xb4214290b19021909120429792b6b17597b49674b762b052769197819871b271976196b0b762b052b210b2a992b6b275
private theorem box21909_6_gram8_checked : box21909_6_gram8.checkToFrom row21909Orientation.signs (fun _ => false) box21909_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box21909_6_gram8_run (by decide +kernel)

def box21909_6_gram6 : Tree 12 := .split 0 0x0 7 11 (53895742431637) box21909_6_gram7 box21909_6_gram8
private theorem box21909_6_gram6_checked : box21909_6_gram6.checkToFrom row21909Orientation.signs (fun _ => false) box21909_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box21909_6_gram6_run box21909_6_gram6_left_eq box21909_6_gram6_right_eq box21909_6_gram7_checked box21909_6_gram8_checked

def box21909_6_gram4 : Tree 12 := .split 1 0xb781 0 10 (14051474452258) box21909_6_gram5 box21909_6_gram6
private theorem box21909_6_gram4_checked : box21909_6_gram4.checkToFrom row21909Orientation.signs (fun _ => false) box21909_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box21909_6_gram4_run box21909_6_gram4_left_eq box21909_6_gram4_right_eq box21909_6_gram5_checked box21909_6_gram6_checked

def box21909_6_gram2 : Tree 12 := .split 24 0xb754b052b281b821b8a98253ba2121309210321021538271213032102153213032102153213032102153b09121303210 7 11 (-69977986899544) box21909_6_gram3 box21909_6_gram4
private theorem box21909_6_gram2_checked : box21909_6_gram2.checkToFrom row21909Orientation.signs (fun _ => false) box21909_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21909_6_gram2_run box21909_6_gram2_left_eq box21909_6_gram2_right_eq box21909_6_gram3_checked box21909_6_gram4_checked

def box21909_6_gram0 : Tree 12 := .split 46 0xb094769198719761a0515431503196b491b4a1649783928382532153b05296b1b491b3915371b261983150315021619021303210738596b491b461b4b8532153b491439153713210738591b4a1949764b49153717351914021303210 0 11 (31880482510992) box21909_6_gram1 box21909_6_gram2
private theorem box21909_6_gram0_checked : box21909_6_gram0.checkToFrom row21909Orientation.signs (fun _ => false) box21909_6_start = true :=
  Tree.checkToFrom_split_eq box21909_6_gram0_run box21909_6_gram0_left_eq box21909_6_gram0_right_eq box21909_6_gram1_checked box21909_6_gram2_checked

def box21909_6 : CoherenceTree 12 := .box box21909_6_gram0

theorem box21909_6_checked : box21909_6.withAngles row21909Pattern row21909Orientation.signs row21909Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21909Pattern) (s := row21909Orientation.signs) (cuts := row21909Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21909_6_gram0)
    box21909_6_start_eq box21909_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
