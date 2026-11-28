module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21903 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21903_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21903Pattern row21903Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box21903_2_start : Option (Grid 12) := box21903_2_startRows.map Grid.ofRows
private theorem box21903_2_start_eq : (some (angleStart row21903Pattern row21903Cuts (206004498580110, 206743370393976))) = box21903_2_start := by decide +kernel

private def box21903_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_2_start.bind (run row21903Orientation.signs 32 0x429694a092a0a051a1b5b175a154b78154bab4a554bab4a5a34150212130321054bab4a5b175a15443512130321054ba92a6a096b4a52153a06254b1b7817351946021303210))).map Grid.toRows)
private def box21903_2_gram0_run0 : Option (Grid 12) := box21903_2_gram0_run0Rows.map Grid.ofRows
private theorem box21903_2_gram0_run0_eq : (box21903_2_start.bind (run row21903Orientation.signs 32 0x429694a092a0a051a1b5b175a154b78154bab4a554bab4a5a34150212130321054bab4a5b175a15443512130321054ba92a6a096b4a52153a06254b1b7817351946021303210)) = box21903_2_gram0_run0 := by decide +kernel

private def box21903_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_2_gram0_run0.bind (run row21903Orientation.signs 3 0x429694a092a0))).map Grid.toRows)
private def box21903_2_gram0_run32 : Option (Grid 12) := box21903_2_gram0_run32Rows.map Grid.ofRows
private theorem box21903_2_gram0_run32_eq : (box21903_2_gram0_run0.bind (run row21903Orientation.signs 3 0x429694a092a0)) = box21903_2_gram0_run32 := by decide +kernel

private theorem box21903_2_gram0_run : box21903_2_start.bind (run row21903Orientation.signs 35 0x429694a092a0a051a1b5b175a154b78154bab4a554bab4a5a34150212130321054bab4a5b175a15443512130321054ba92a6a096b4a52153a06254b1b7817351946021303210) = box21903_2_gram0_run32 :=
  run_from_eq row21903Orientation.signs 32 3 0x429694a092a0a051a1b5b175a154b78154bab4a554bab4a5a34150212130321054bab4a5b175a15443512130321054ba92a6a096b4a52153a06254b1b7817351946021303210 box21903_2_gram0_run0_eq (box21903_2_gram0_run32_eq)

private def box21903_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_2_gram0_run32 0 0 2 4 (-65660095478013) false).map Grid.toRows)
private def box21903_2_gram0_left : Option (Grid 12) := box21903_2_gram0_leftRows.map Grid.ofRows
private theorem box21903_2_gram0_left_eq : splitChild? row21903Orientation.signs box21903_2_gram0_run32 0 0 2 4 (-65660095478013) false = box21903_2_gram0_left := by decide +kernel

private def box21903_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_2_gram0_run32 0 0 2 4 (-65660095478013) true).map Grid.toRows)
private def box21903_2_gram0_right : Option (Grid 12) := box21903_2_gram0_rightRows.map Grid.ofRows
private theorem box21903_2_gram0_right_eq : splitChild? row21903Orientation.signs box21903_2_gram0_run32 0 0 2 4 (-65660095478013) true = box21903_2_gram0_right := by decide +kernel

private def box21903_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_2_gram0_left.bind (run row21903Orientation.signs 16 0x2130321021533210213032102153213032102130321021532130321021537642))).map Grid.toRows)
private def box21903_2_gram1_run0 : Option (Grid 12) := box21903_2_gram1_run0Rows.map Grid.ofRows
private theorem box21903_2_gram1_run0_eq : (box21903_2_gram0_left.bind (run row21903Orientation.signs 16 0x2130321021533210213032102153213032102130321021532130321021537642)) = box21903_2_gram1_run0 := by decide +kernel

private theorem box21903_2_gram1_run : box21903_2_gram0_left.bind (run row21903Orientation.signs 16 0x2130321021533210213032102153213032102130321021532130321021537642) = box21903_2_gram1_run0 :=
  box21903_2_gram1_run0_eq

private def box21903_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_2_gram1_run0 0 0 1 2 (82071031522450) false).map Grid.toRows)
private def box21903_2_gram1_left : Option (Grid 12) := box21903_2_gram1_leftRows.map Grid.ofRows
private theorem box21903_2_gram1_left_eq : splitChild? row21903Orientation.signs box21903_2_gram1_run0 0 0 1 2 (82071031522450) false = box21903_2_gram1_left := by decide +kernel

private def box21903_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_2_gram1_run0 0 0 1 2 (82071031522450) true).map Grid.toRows)
private def box21903_2_gram1_right : Option (Grid 12) := box21903_2_gram1_rightRows.map Grid.ofRows
private theorem box21903_2_gram1_right_eq : splitChild? row21903Orientation.signs box21903_2_gram1_run0 0 0 1 2 (82071031522450) true = box21903_2_gram1_right := by decide +kernel

private def box21903_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_2_gram1_left.bind (run row21903Orientation.signs 14 0x312032a9a396a36565326531a321532163a92153637261723251a321))).map Grid.toRows)
private def box21903_2_gram2_run0 : Option (Grid 12) := box21903_2_gram2_run0Rows.map Grid.ofRows
private theorem box21903_2_gram2_run0_eq : (box21903_2_gram1_left.bind (run row21903Orientation.signs 14 0x312032a9a396a36565326531a321532163a92153637261723251a321)) = box21903_2_gram2_run0 := by decide +kernel

private theorem box21903_2_gram2_run : box21903_2_gram1_left.bind (run row21903Orientation.signs 14 0x312032a9a396a36565326531a321532163a92153637261723251a321) = box21903_2_gram2_run0 :=
  box21903_2_gram2_run0_eq

def box21903_2_gram2 : Tree 12 := .close 14 0x312032a9a396a36565326531a321532163a92153637261723251a321
private theorem box21903_2_gram2_checked : box21903_2_gram2.checkToFrom row21903Orientation.signs (fun _ => false) box21903_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box21903_2_gram2_run (by decide +kernel)

private def box21903_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_2_gram1_right.bind (run row21903Orientation.signs 8 0xa29692a3a293a932a3212130a1203210))).map Grid.toRows)
private def box21903_2_gram3_run0 : Option (Grid 12) := box21903_2_gram3_run0Rows.map Grid.ofRows
private theorem box21903_2_gram3_run0_eq : (box21903_2_gram1_right.bind (run row21903Orientation.signs 8 0xa29692a3a293a932a3212130a1203210)) = box21903_2_gram3_run0 := by decide +kernel

private theorem box21903_2_gram3_run : box21903_2_gram1_right.bind (run row21903Orientation.signs 8 0xa29692a3a293a932a3212130a1203210) = box21903_2_gram3_run0 :=
  box21903_2_gram3_run0_eq

def box21903_2_gram3 : Tree 12 := .close 8 0xa29692a3a293a932a3212130a1203210
private theorem box21903_2_gram3_checked : box21903_2_gram3.checkToFrom row21903Orientation.signs (fun _ => false) box21903_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box21903_2_gram3_run (by decide +kernel)

def box21903_2_gram1 : Tree 12 := .split 16 0x2130321021533210213032102153213032102130321021532130321021537642 1 2 (82071031522450) box21903_2_gram2 box21903_2_gram3
private theorem box21903_2_gram1_checked : box21903_2_gram1.checkToFrom row21903Orientation.signs (fun _ => false) box21903_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box21903_2_gram1_run box21903_2_gram1_left_eq box21903_2_gram1_right_eq box21903_2_gram2_checked box21903_2_gram3_checked

private def box21903_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_2_gram0_right.bind (run row21903Orientation.signs 13 0xa0646072407270627042a69060a990a64276706440a27642a042))).map Grid.toRows)
private def box21903_2_gram4_run0 : Option (Grid 12) := box21903_2_gram4_run0Rows.map Grid.ofRows
private theorem box21903_2_gram4_run0_eq : (box21903_2_gram0_right.bind (run row21903Orientation.signs 13 0xa0646072407270627042a69060a990a64276706440a27642a042)) = box21903_2_gram4_run0 := by decide +kernel

private theorem box21903_2_gram4_run : box21903_2_gram0_right.bind (run row21903Orientation.signs 13 0xa0646072407270627042a69060a990a64276706440a27642a042) = box21903_2_gram4_run0 :=
  box21903_2_gram4_run0_eq

def box21903_2_gram4 : Tree 12 := .close 13 0xa0646072407270627042a69060a990a64276706440a27642a042
private theorem box21903_2_gram4_checked : box21903_2_gram4.checkToFrom row21903Orientation.signs (fun _ => false) box21903_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box21903_2_gram4_run (by decide +kernel)

def box21903_2_gram0 : Tree 12 := .split 35 0x429694a092a0a051a1b5b175a154b78154bab4a554bab4a5a34150212130321054bab4a5b175a15443512130321054ba92a6a096b4a52153a06254b1b7817351946021303210 2 4 (-65660095478013) box21903_2_gram1 box21903_2_gram4
private theorem box21903_2_gram0_checked : box21903_2_gram0.checkToFrom row21903Orientation.signs (fun _ => false) box21903_2_start = true :=
  Tree.checkToFrom_split_eq box21903_2_gram0_run box21903_2_gram0_left_eq box21903_2_gram0_right_eq box21903_2_gram1_checked box21903_2_gram4_checked

def box21903_2 : CoherenceTree 12 := .box box21903_2_gram0

theorem box21903_2_checked : box21903_2.withAngles row21903Pattern row21903Orientation.signs row21903Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21903Pattern) (s := row21903Orientation.signs) (cuts := row21903Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box21903_2_gram0)
    box21903_2_start_eq box21903_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
