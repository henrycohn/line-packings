module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box23832_0_start : Option (Grid 12) := box23832_0_startRows.map Grid.ofRows
private theorem box23832_0_start_eq : (some (angleStart row23832Pattern row23832Cuts (203787883138514, 204526754952379))) = box23832_0_start := by decide +kernel

private def box23832_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_0_start.bind (run row23832Orientation.signs 32 0x73b8b753215375322130321073b8b753215375322130321073b8b19821303210b083b753215380515021749071904260213071203210738591856194709495b3b09395832153649021303210))).map Grid.toRows)
private def box23832_0_gram0_run0 : Option (Grid 12) := box23832_0_gram0_run0Rows.map Grid.ofRows
private theorem box23832_0_gram0_run0_eq : (box23832_0_start.bind (run row23832Orientation.signs 32 0x73b8b753215375322130321073b8b753215375322130321073b8b19821303210b083b753215380515021749071904260213071203210738591856194709495b3b09395832153649021303210)) = box23832_0_gram0_run0 := by decide +kernel

private def box23832_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_0_gram0_run0.bind (run row23832Orientation.signs 6 0x73b8b7532153753221303210))).map Grid.toRows)
private def box23832_0_gram0_run32 : Option (Grid 12) := box23832_0_gram0_run32Rows.map Grid.ofRows
private theorem box23832_0_gram0_run32_eq : (box23832_0_gram0_run0.bind (run row23832Orientation.signs 6 0x73b8b7532153753221303210)) = box23832_0_gram0_run32 := by decide +kernel

private theorem box23832_0_gram0_run : box23832_0_start.bind (run row23832Orientation.signs 38 0x73b8b753215375322130321073b8b753215375322130321073b8b19821303210b083b753215380515021749071904260213071203210738591856194709495b3b09395832153649021303210) = box23832_0_gram0_run32 :=
  run_from_eq row23832Orientation.signs 32 6 0x73b8b753215375322130321073b8b753215375322130321073b8b19821303210b083b753215380515021749071904260213071203210738591856194709495b3b09395832153649021303210 box23832_0_gram0_run0_eq (box23832_0_gram0_run32_eq)

private def box23832_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_0_gram0_run32 0 0 1 11 (132734654551386) false).map Grid.toRows)
private def box23832_0_gram0_left : Option (Grid 12) := box23832_0_gram0_leftRows.map Grid.ofRows
private theorem box23832_0_gram0_left_eq : splitChild? row23832Orientation.signs box23832_0_gram0_run32 0 0 1 11 (132734654551386) false = box23832_0_gram0_left := by decide +kernel

private def box23832_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_0_gram0_run32 0 0 1 11 (132734654551386) true).map Grid.toRows)
private def box23832_0_gram0_right : Option (Grid 12) := box23832_0_gram0_rightRows.map Grid.ofRows
private theorem box23832_0_gram0_right_eq : splitChild? row23832Orientation.signs box23832_0_gram0_run32 0 0 1 11 (132734654551386) true = box23832_0_gram0_right := by decide +kernel

private def box23832_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_0_gram0_left.bind (run row23832Orientation.signs 13 0xb281b23182312130321081b321b3b132b2312130321021b5b253))).map Grid.toRows)
private def box23832_0_gram1_run0 : Option (Grid 12) := box23832_0_gram1_run0Rows.map Grid.ofRows
private theorem box23832_0_gram1_run0_eq : (box23832_0_gram0_left.bind (run row23832Orientation.signs 13 0xb281b23182312130321081b321b3b132b2312130321021b5b253)) = box23832_0_gram1_run0 := by decide +kernel

private theorem box23832_0_gram1_run : box23832_0_gram0_left.bind (run row23832Orientation.signs 13 0xb281b23182312130321081b321b3b132b2312130321021b5b253) = box23832_0_gram1_run0 :=
  box23832_0_gram1_run0_eq

def box23832_0_gram1 : Tree 12 := .close 13 0xb281b23182312130321081b321b3b132b2312130321021b5b253
private theorem box23832_0_gram1_checked : box23832_0_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_0_gram1_run (by decide +kernel)

private def box23832_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_0_gram0_right.bind (run row23832Orientation.signs 32 0xb142428774a676a482b3b25374916490213076b864a774a6718576a4719460b275327491409132b0b690649076b873b864a77685718576a4719484b39083b25365b260b2b73275328491749140916581435132b0b690619073b891b57185719491b380b3b753b2534253753254b14391b05150213210))).map Grid.toRows)
private def box23832_0_gram2_run0 : Option (Grid 12) := box23832_0_gram2_run0Rows.map Grid.ofRows
private theorem box23832_0_gram2_run0_eq : (box23832_0_gram0_right.bind (run row23832Orientation.signs 32 0xb142428774a676a482b3b25374916490213076b864a774a6718576a4719460b275327491409132b0b690649076b873b864a77685718576a4719484b39083b25365b260b2b73275328491749140916581435132b0b690619073b891b57185719491b380b3b753b2534253753254b14391b05150213210)) = box23832_0_gram2_run0 := by decide +kernel

private def box23832_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_0_gram2_run0.bind (run row23832Orientation.signs 27 0xb142428774a676a482b3b25374916490213076b864a774a6718576a4719460b275327491409132b0b690649076b873b864a776857185))).map Grid.toRows)
private def box23832_0_gram2_run32 : Option (Grid 12) := box23832_0_gram2_run32Rows.map Grid.ofRows
private theorem box23832_0_gram2_run32_eq : (box23832_0_gram2_run0.bind (run row23832Orientation.signs 27 0xb142428774a676a482b3b25374916490213076b864a774a6718576a4719460b275327491409132b0b690649076b873b864a776857185)) = box23832_0_gram2_run32 := by decide +kernel

private theorem box23832_0_gram2_run : box23832_0_gram0_right.bind (run row23832Orientation.signs 59 0xb142428774a676a482b3b25374916490213076b864a774a6718576a4719460b275327491409132b0b690649076b873b864a77685718576a4719484b39083b25365b260b2b73275328491749140916581435132b0b690619073b891b57185719491b380b3b753b2534253753254b14391b05150213210) = box23832_0_gram2_run32 :=
  run_from_eq row23832Orientation.signs 32 27 0xb142428774a676a482b3b25374916490213076b864a774a6718576a4719460b275327491409132b0b690649076b873b864a77685718576a4719484b39083b25365b260b2b73275328491749140916581435132b0b690619073b891b57185719491b380b3b753b2534253753254b14391b05150213210 box23832_0_gram2_run0_eq (box23832_0_gram2_run32_eq)

def box23832_0_gram2 : Tree 12 := .close 59 0xb142428774a676a482b3b25374916490213076b864a774a6718576a4719460b275327491409132b0b690649076b873b864a77685718576a4719484b39083b25365b260b2b73275328491749140916581435132b0b690619073b891b57185719491b380b3b753b2534253753254b14391b05150213210
private theorem box23832_0_gram2_checked : box23832_0_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box23832_0_gram2_run (by decide +kernel)

def box23832_0_gram0 : Tree 12 := .split 38 0x73b8b753215375322130321073b8b753215375322130321073b8b19821303210b083b753215380515021749071904260213071203210738591856194709495b3b09395832153649021303210 1 11 (132734654551386) box23832_0_gram1 box23832_0_gram2
private theorem box23832_0_gram0_checked : box23832_0_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_0_start = true :=
  Tree.checkToFrom_split_eq box23832_0_gram0_run box23832_0_gram0_left_eq box23832_0_gram0_right_eq box23832_0_gram1_checked box23832_0_gram2_checked

def box23832_0 : CoherenceTree 12 := .box box23832_0_gram0

theorem box23832_0_checked : box23832_0.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box23832_0_gram0)
    box23832_0_start_eq box23832_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
