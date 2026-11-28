module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box21898_1_start : Option (Grid 12) := box21898_1_startRows.map Grid.ofRows
private theorem box21898_1_start_eq : (some (angleStart row21898Pattern row21898Cuts (204157319045446, 204526754952379))) = box21898_1_start := by decide +kernel

private def box21898_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_1_start.bind (run row21898Orientation.signs 32 0xa9b8a1b8b3a598a392a3ba93a051a94021303210a1b8a096b3a5ba932153a0513210a9b8a1b8b3a598a3ba93a940a096b3a5ba93a051a9b8b3a598a3ba93a132a96021303210a9b8a05121303210a2532153a1322130321098a3a2532153a960213032102153a0515021213032102153a13221303210215321303210ba85b375a9642153b78185717351946021303210))).map Grid.toRows)
private def box21898_1_gram0_run0 : Option (Grid 12) := box21898_1_gram0_run0Rows.map Grid.ofRows
private theorem box21898_1_gram0_run0_eq : (box21898_1_start.bind (run row21898Orientation.signs 32 0xa9b8a1b8b3a598a392a3ba93a051a94021303210a1b8a096b3a5ba932153a0513210a9b8a1b8b3a598a3ba93a940a096b3a5ba93a051a9b8b3a598a3ba93a132a96021303210a9b8a05121303210a2532153a1322130321098a3a2532153a960213032102153a0515021213032102153a13221303210215321303210ba85b375a9642153b78185717351946021303210)) = box21898_1_gram0_run0 := by decide +kernel

private def box21898_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_1_gram0_run0.bind (run row21898Orientation.signs 32 0xa9b8a1b8b3a598a392a3ba93a051a94021303210a1b8a096b3a5ba932153a0513210a9b8a1b8b3a598a3ba93a940a096b3a5ba93a051a9b8b3a598a3ba93a132a96021303210a9b8a05121303210a253))).map Grid.toRows)
private def box21898_1_gram0_run32 : Option (Grid 12) := box21898_1_gram0_run32Rows.map Grid.ofRows
private theorem box21898_1_gram0_run32_eq : (box21898_1_gram0_run0.bind (run row21898Orientation.signs 32 0xa9b8a1b8b3a598a392a3ba93a051a94021303210a1b8a096b3a5ba932153a0513210a9b8a1b8b3a598a3ba93a940a096b3a5ba93a051a9b8b3a598a3ba93a132a96021303210a9b8a05121303210a253)) = box21898_1_gram0_run32 := by decide +kernel

private def box21898_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_1_gram0_run32.bind (run row21898Orientation.signs 8 0xa9b8a1b8b3a598a392a3ba93a051a940))).map Grid.toRows)
private def box21898_1_gram0_run64 : Option (Grid 12) := box21898_1_gram0_run64Rows.map Grid.ofRows
private theorem box21898_1_gram0_run64_eq : (box21898_1_gram0_run32.bind (run row21898Orientation.signs 8 0xa9b8a1b8b3a598a392a3ba93a051a940)) = box21898_1_gram0_run64 := by decide +kernel

private theorem box21898_1_gram0_run : box21898_1_start.bind (run row21898Orientation.signs 72 0xa9b8a1b8b3a598a392a3ba93a051a94021303210a1b8a096b3a5ba932153a0513210a9b8a1b8b3a598a3ba93a940a096b3a5ba93a051a9b8b3a598a3ba93a132a96021303210a9b8a05121303210a2532153a1322130321098a3a2532153a960213032102153a0515021213032102153a13221303210215321303210ba85b375a9642153b78185717351946021303210) = box21898_1_gram0_run64 :=
  run_from_eq row21898Orientation.signs 32 40 0xa9b8a1b8b3a598a392a3ba93a051a94021303210a1b8a096b3a5ba932153a0513210a9b8a1b8b3a598a3ba93a940a096b3a5ba93a051a9b8b3a598a3ba93a132a96021303210a9b8a05121303210a2532153a1322130321098a3a2532153a960213032102153a0515021213032102153a13221303210215321303210ba85b375a9642153b78185717351946021303210 box21898_1_gram0_run0_eq (run_from_eq row21898Orientation.signs 32 8 0xa9b8a1b8b3a598a392a3ba93a051a94021303210a1b8a096b3a5ba932153a0513210a9b8a1b8b3a598a3ba93a940a096b3a5ba93a051a9b8b3a598a3ba93a132a96021303210a9b8a05121303210a253 box21898_1_gram0_run32_eq (box21898_1_gram0_run64_eq))

private def box21898_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_1_gram0_run64 0 0 2 4 (-94276640133342) false).map Grid.toRows)
private def box21898_1_gram0_left : Option (Grid 12) := box21898_1_gram0_leftRows.map Grid.ofRows
private theorem box21898_1_gram0_left_eq : splitChild? row21898Orientation.signs box21898_1_gram0_run64 0 0 2 4 (-94276640133342) false = box21898_1_gram0_left := by decide +kernel

private def box21898_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_1_gram0_run64 0 0 2 4 (-94276640133342) true).map Grid.toRows)
private def box21898_1_gram0_right : Option (Grid 12) := box21898_1_gram0_rightRows.map Grid.ofRows
private theorem box21898_1_gram0_right_eq : splitChild? row21898Orientation.signs box21898_1_gram0_run64 0 0 2 4 (-94276640133342) true = box21898_1_gram0_right := by decide +kernel

private def box21898_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_1_gram0_left.bind (run row21898Orientation.signs 30 0x91b74296976292a692a3a9b898a376a29721a940a096a7b5a9b898a392a3ba93a051a940a1b8a096a9b898a3ba93a05154315021a940a09663a243a2))).map Grid.toRows)
private def box21898_1_gram1_run0 : Option (Grid 12) := box21898_1_gram1_run0Rows.map Grid.ofRows
private theorem box21898_1_gram1_run0_eq : (box21898_1_gram0_left.bind (run row21898Orientation.signs 30 0x91b74296976292a692a3a9b898a376a29721a940a096a7b5a9b898a392a3ba93a051a940a1b8a096a9b898a3ba93a05154315021a940a09663a243a2)) = box21898_1_gram1_run0 := by decide +kernel

private theorem box21898_1_gram1_run : box21898_1_gram0_left.bind (run row21898Orientation.signs 30 0x91b74296976292a692a3a9b898a376a29721a940a096a7b5a9b898a392a3ba93a051a940a1b8a096a9b898a3ba93a05154315021a940a09663a243a2) = box21898_1_gram1_run0 :=
  box21898_1_gram1_run0_eq

private def box21898_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_1_gram1_run0 0 0 2 4 (-133514470008443) false).map Grid.toRows)
private def box21898_1_gram1_left : Option (Grid 12) := box21898_1_gram1_leftRows.map Grid.ofRows
private theorem box21898_1_gram1_left_eq : splitChild? row21898Orientation.signs box21898_1_gram1_run0 0 0 2 4 (-133514470008443) false = box21898_1_gram1_left := by decide +kernel

private def box21898_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_1_gram1_run0 0 0 2 4 (-133514470008443) true).map Grid.toRows)
private def box21898_1_gram1_right : Option (Grid 12) := box21898_1_gram1_rightRows.map Grid.ofRows
private theorem box21898_1_gram1_right_eq : splitChild? row21898Orientation.signs box21898_1_gram1_run0 0 0 2 4 (-133514470008443) true = box21898_1_gram1_right := by decide +kernel

private def box21898_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_1_gram1_left.bind (run row21898Orientation.signs 12 0x312032a992a6a9b59543a24343a294625432435154209510))).map Grid.toRows)
private def box21898_1_gram2_run0 : Option (Grid 12) := box21898_1_gram2_run0Rows.map Grid.ofRows
private theorem box21898_1_gram2_run0_eq : (box21898_1_gram1_left.bind (run row21898Orientation.signs 12 0x312032a992a6a9b59543a24343a294625432435154209510)) = box21898_1_gram2_run0 := by decide +kernel

private theorem box21898_1_gram2_run : box21898_1_gram1_left.bind (run row21898Orientation.signs 12 0x312032a992a6a9b59543a24343a294625432435154209510) = box21898_1_gram2_run0 :=
  box21898_1_gram2_run0_eq

def box21898_1_gram2 : Tree 12 := .close 12 0x312032a992a6a9b59543a24343a294625432435154209510
private theorem box21898_1_gram2_checked : box21898_1_gram2.checkToFrom row21898Orientation.signs (fun _ => false) box21898_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box21898_1_gram2_run (by decide +kernel)

private def box21898_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_1_gram1_right.bind (run row21898Orientation.signs 16 0xa396a9b5a67495736372976276329571537173b963a991b792a6a67497627642))).map Grid.toRows)
private def box21898_1_gram3_run0 : Option (Grid 12) := box21898_1_gram3_run0Rows.map Grid.ofRows
private theorem box21898_1_gram3_run0_eq : (box21898_1_gram1_right.bind (run row21898Orientation.signs 16 0xa396a9b5a67495736372976276329571537173b963a991b792a6a67497627642)) = box21898_1_gram3_run0 := by decide +kernel

private theorem box21898_1_gram3_run : box21898_1_gram1_right.bind (run row21898Orientation.signs 16 0xa396a9b5a67495736372976276329571537173b963a991b792a6a67497627642) = box21898_1_gram3_run0 :=
  box21898_1_gram3_run0_eq

def box21898_1_gram3 : Tree 12 := .close 16 0xa396a9b5a67495736372976276329571537173b963a991b792a6a67497627642
private theorem box21898_1_gram3_checked : box21898_1_gram3.checkToFrom row21898Orientation.signs (fun _ => false) box21898_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box21898_1_gram3_run (by decide +kernel)

def box21898_1_gram1 : Tree 12 := .split 30 0x91b74296976292a692a3a9b898a376a29721a940a096a7b5a9b898a392a3ba93a051a940a1b8a096a9b898a3ba93a05154315021a940a09663a243a2 2 4 (-133514470008443) box21898_1_gram2 box21898_1_gram3
private theorem box21898_1_gram1_checked : box21898_1_gram1.checkToFrom row21898Orientation.signs (fun _ => false) box21898_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box21898_1_gram1_run box21898_1_gram1_left_eq box21898_1_gram1_right_eq box21898_1_gram2_checked box21898_1_gram3_checked

private def box21898_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_1_gram0_right.bind (run row21898Orientation.signs 32 0xa392a362a93232512130321063a932a992a6a9b595a392a3a2532153a9403210a9b895b7a09698a39762a051a940213095103210a9b8a1b891b7a09698a392a3ba93a253215363a297627642a051a9403210))).map Grid.toRows)
private def box21898_1_gram4_run0 : Option (Grid 12) := box21898_1_gram4_run0Rows.map Grid.ofRows
private theorem box21898_1_gram4_run0_eq : (box21898_1_gram0_right.bind (run row21898Orientation.signs 32 0xa392a362a93232512130321063a932a992a6a9b595a392a3a2532153a9403210a9b895b7a09698a39762a051a940213095103210a9b8a1b891b7a09698a392a3ba93a253215363a297627642a051a9403210)) = box21898_1_gram4_run0 := by decide +kernel

private def box21898_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_1_gram4_run0.bind (run row21898Orientation.signs 9 0xa392a362a93232512130321063a932a992a6))).map Grid.toRows)
private def box21898_1_gram4_run32 : Option (Grid 12) := box21898_1_gram4_run32Rows.map Grid.ofRows
private theorem box21898_1_gram4_run32_eq : (box21898_1_gram4_run0.bind (run row21898Orientation.signs 9 0xa392a362a93232512130321063a932a992a6)) = box21898_1_gram4_run32 := by decide +kernel

private theorem box21898_1_gram4_run : box21898_1_gram0_right.bind (run row21898Orientation.signs 41 0xa392a362a93232512130321063a932a992a6a9b595a392a3a2532153a9403210a9b895b7a09698a39762a051a940213095103210a9b8a1b891b7a09698a392a3ba93a253215363a297627642a051a9403210) = box21898_1_gram4_run32 :=
  run_from_eq row21898Orientation.signs 32 9 0xa392a362a93232512130321063a932a992a6a9b595a392a3a2532153a9403210a9b895b7a09698a39762a051a940213095103210a9b8a1b891b7a09698a392a3ba93a253215363a297627642a051a9403210 box21898_1_gram4_run0_eq (box21898_1_gram4_run32_eq)

def box21898_1_gram4 : Tree 12 := .close 41 0xa392a362a93232512130321063a932a992a6a9b595a392a3a2532153a9403210a9b895b7a09698a39762a051a940213095103210a9b8a1b891b7a09698a392a3ba93a253215363a297627642a051a9403210
private theorem box21898_1_gram4_checked : box21898_1_gram4.checkToFrom row21898Orientation.signs (fun _ => false) box21898_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box21898_1_gram4_run (by decide +kernel)

def box21898_1_gram0 : Tree 12 := .split 72 0xa9b8a1b8b3a598a392a3ba93a051a94021303210a1b8a096b3a5ba932153a0513210a9b8a1b8b3a598a3ba93a940a096b3a5ba93a051a9b8b3a598a3ba93a132a96021303210a9b8a05121303210a2532153a1322130321098a3a2532153a960213032102153a0515021213032102153a13221303210215321303210ba85b375a9642153b78185717351946021303210 2 4 (-94276640133342) box21898_1_gram1 box21898_1_gram4
private theorem box21898_1_gram0_checked : box21898_1_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_1_start = true :=
  Tree.checkToFrom_split_eq box21898_1_gram0_run box21898_1_gram0_left_eq box21898_1_gram0_right_eq box21898_1_gram1_checked box21898_1_gram4_checked

def box21898_1 : CoherenceTree 12 := .box box21898_1_gram0

theorem box21898_1_checked : box21898_1.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box21898_1_gram0)
    box21898_1_start_eq box21898_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
