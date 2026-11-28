module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box19916_7_start : Option (Grid 12) := box19916_7_startRows.map Grid.ofRows
private theorem box19916_7_start_eq : (some (angleStart row19916Pattern row19916Cuts (206373934487043, 206743370393976))) = box19916_7_start := by decide +kernel

private def box19916_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_7_start.bind (run row19916Orientation.signs 18 0x6152653221303210215321303210215321303210215321303210b1757563215321303210))).map Grid.toRows)
private def box19916_7_gram0_run0 : Option (Grid 12) := box19916_7_gram0_run0Rows.map Grid.ofRows
private theorem box19916_7_gram0_run0_eq : (box19916_7_start.bind (run row19916Orientation.signs 18 0x6152653221303210215321303210215321303210215321303210b1757563215321303210)) = box19916_7_gram0_run0 := by decide +kernel

private theorem box19916_7_gram0_run : box19916_7_start.bind (run row19916Orientation.signs 18 0x6152653221303210215321303210215321303210215321303210b1757563215321303210) = box19916_7_gram0_run0 :=
  box19916_7_gram0_run0_eq

private def box19916_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_7_gram0_run0 0 0 1 9 (113944985933378) false).map Grid.toRows)
private def box19916_7_gram0_left : Option (Grid 12) := box19916_7_gram0_leftRows.map Grid.ofRows
private theorem box19916_7_gram0_left_eq : splitChild? row19916Orientation.signs box19916_7_gram0_run0 0 0 1 9 (113944985933378) false = box19916_7_gram0_left := by decide +kernel

private def box19916_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_7_gram0_run0 0 0 1 9 (113944985933378) true).map Grid.toRows)
private def box19916_7_gram0_right : Option (Grid 12) := box19916_7_gram0_rightRows.map Grid.ofRows
private theorem box19916_7_gram0_right_eq : splitChild? row19916Orientation.signs box19916_7_gram0_run0 0 0 1 9 (113944985933378) true = box19916_7_gram0_right := by decide +kernel

private def box19916_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_7_gram0_left.bind (run row19916Orientation.signs 5 0xb192913292b1b2919321))).map Grid.toRows)
private def box19916_7_gram1_run0 : Option (Grid 12) := box19916_7_gram1_run0Rows.map Grid.ofRows
private theorem box19916_7_gram1_run0_eq : (box19916_7_gram0_left.bind (run row19916Orientation.signs 5 0xb192913292b1b2919321)) = box19916_7_gram1_run0 := by decide +kernel

private theorem box19916_7_gram1_run : box19916_7_gram0_left.bind (run row19916Orientation.signs 5 0xb192913292b1b2919321) = box19916_7_gram1_run0 :=
  box19916_7_gram1_run0_eq

def box19916_7_gram1 : Tree 12 := .close 5 0xb192913292b1b2919321
private theorem box19916_7_gram1_checked : box19916_7_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_7_gram1_run (by decide +kernel)

private def box19916_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_7_gram0_right.bind (run row19916Orientation.signs 13 0xb265816365326132502132102153213032102153213032102153))).map Grid.toRows)
private def box19916_7_gram2_run0 : Option (Grid 12) := box19916_7_gram2_run0Rows.map Grid.ofRows
private theorem box19916_7_gram2_run0_eq : (box19916_7_gram0_right.bind (run row19916Orientation.signs 13 0xb265816365326132502132102153213032102153213032102153)) = box19916_7_gram2_run0 := by decide +kernel

private theorem box19916_7_gram2_run : box19916_7_gram0_right.bind (run row19916Orientation.signs 13 0xb265816365326132502132102153213032102153213032102153) = box19916_7_gram2_run0 :=
  box19916_7_gram2_run0_eq

private def box19916_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_7_gram2_run0 0 0 1 8 (125798191644240) false).map Grid.toRows)
private def box19916_7_gram2_left : Option (Grid 12) := box19916_7_gram2_leftRows.map Grid.ofRows
private theorem box19916_7_gram2_left_eq : splitChild? row19916Orientation.signs box19916_7_gram2_run0 0 0 1 8 (125798191644240) false = box19916_7_gram2_left := by decide +kernel

private def box19916_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_7_gram2_run0 0 0 1 8 (125798191644240) true).map Grid.toRows)
private def box19916_7_gram2_right : Option (Grid 12) := box19916_7_gram2_rightRows.map Grid.ofRows
private theorem box19916_7_gram2_right_eq : splitChild? row19916Orientation.signs box19916_7_gram2_run0 0 0 1 8 (125798191644240) true = box19916_7_gram2_right := by decide +kernel

private theorem box19916_7_gram3_run : box19916_7_gram2_left.bind (run row19916Orientation.signs 0 0x0) = box19916_7_gram2_left :=
  run_from_zero row19916Orientation.signs 0 box19916_7_gram2_left

private def box19916_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_7_gram2_left 0 0 1 8 (85325602269372) false).map Grid.toRows)
private def box19916_7_gram3_left : Option (Grid 12) := box19916_7_gram3_leftRows.map Grid.ofRows
private theorem box19916_7_gram3_left_eq : splitChild? row19916Orientation.signs box19916_7_gram2_left 0 0 1 8 (85325602269372) false = box19916_7_gram3_left := by decide +kernel

private def box19916_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_7_gram2_left 0 0 1 8 (85325602269372) true).map Grid.toRows)
private def box19916_7_gram3_right : Option (Grid 12) := box19916_7_gram3_rightRows.map Grid.ofRows
private theorem box19916_7_gram3_right_eq : splitChild? row19916Orientation.signs box19916_7_gram2_left 0 0 1 8 (85325602269372) true = box19916_7_gram3_right := by decide +kernel

private def box19916_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_7_gram3_left.bind (run row19916Orientation.signs 6 0x632121303210216363816183))).map Grid.toRows)
private def box19916_7_gram4_run0 : Option (Grid 12) := box19916_7_gram4_run0Rows.map Grid.ofRows
private theorem box19916_7_gram4_run0_eq : (box19916_7_gram3_left.bind (run row19916Orientation.signs 6 0x632121303210216363816183)) = box19916_7_gram4_run0 := by decide +kernel

private theorem box19916_7_gram4_run : box19916_7_gram3_left.bind (run row19916Orientation.signs 6 0x632121303210216363816183) = box19916_7_gram4_run0 :=
  box19916_7_gram4_run0_eq

def box19916_7_gram4 : Tree 12 := .close 6 0x632121303210216363816183
private theorem box19916_7_gram4_checked : box19916_7_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box19916_7_gram4_run (by decide +kernel)

private def box19916_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_7_gram3_right.bind (run row19916Orientation.signs 5 0x63212130321021636198))).map Grid.toRows)
private def box19916_7_gram5_run0 : Option (Grid 12) := box19916_7_gram5_run0Rows.map Grid.ofRows
private theorem box19916_7_gram5_run0_eq : (box19916_7_gram3_right.bind (run row19916Orientation.signs 5 0x63212130321021636198)) = box19916_7_gram5_run0 := by decide +kernel

private theorem box19916_7_gram5_run : box19916_7_gram3_right.bind (run row19916Orientation.signs 5 0x63212130321021636198) = box19916_7_gram5_run0 :=
  box19916_7_gram5_run0_eq

def box19916_7_gram5 : Tree 12 := .close 5 0x63212130321021636198
private theorem box19916_7_gram5_checked : box19916_7_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box19916_7_gram5_run (by decide +kernel)

def box19916_7_gram3 : Tree 12 := .split 0 0x0 1 8 (85325602269372) box19916_7_gram4 box19916_7_gram5
private theorem box19916_7_gram3_checked : box19916_7_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box19916_7_gram3_run box19916_7_gram3_left_eq box19916_7_gram3_right_eq box19916_7_gram4_checked box19916_7_gram5_checked

private def box19916_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_7_gram2_right.bind (run row19916Orientation.signs 3 0x938595868531))).map Grid.toRows)
private def box19916_7_gram6_run0 : Option (Grid 12) := box19916_7_gram6_run0Rows.map Grid.ofRows
private theorem box19916_7_gram6_run0_eq : (box19916_7_gram2_right.bind (run row19916Orientation.signs 3 0x938595868531)) = box19916_7_gram6_run0 := by decide +kernel

private theorem box19916_7_gram6_run : box19916_7_gram2_right.bind (run row19916Orientation.signs 3 0x938595868531) = box19916_7_gram6_run0 :=
  box19916_7_gram6_run0_eq

private def box19916_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_7_gram6_run0 0 0 1 9 (160344178163677) false).map Grid.toRows)
private def box19916_7_gram6_left : Option (Grid 12) := box19916_7_gram6_leftRows.map Grid.ofRows
private theorem box19916_7_gram6_left_eq : splitChild? row19916Orientation.signs box19916_7_gram6_run0 0 0 1 9 (160344178163677) false = box19916_7_gram6_left := by decide +kernel

private def box19916_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_7_gram6_run0 0 0 1 9 (160344178163677) true).map Grid.toRows)
private def box19916_7_gram6_right : Option (Grid 12) := box19916_7_gram6_rightRows.map Grid.ofRows
private theorem box19916_7_gram6_right_eq : splitChild? row19916Orientation.signs box19916_7_gram6_run0 0 0 1 9 (160344178163677) true = box19916_7_gram6_right := by decide +kernel

private def box19916_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_7_gram6_left.bind (run row19916Orientation.signs 9 0x923193212130321021b991b8b198b1929381))).map Grid.toRows)
private def box19916_7_gram7_run0 : Option (Grid 12) := box19916_7_gram7_run0Rows.map Grid.ofRows
private theorem box19916_7_gram7_run0_eq : (box19916_7_gram6_left.bind (run row19916Orientation.signs 9 0x923193212130321021b991b8b198b1929381)) = box19916_7_gram7_run0 := by decide +kernel

private theorem box19916_7_gram7_run : box19916_7_gram6_left.bind (run row19916Orientation.signs 9 0x923193212130321021b991b8b198b1929381) = box19916_7_gram7_run0 :=
  box19916_7_gram7_run0_eq

def box19916_7_gram7 : Tree 12 := .close 9 0x923193212130321021b991b8b198b1929381
private theorem box19916_7_gram7_checked : box19916_7_gram7.checkToFrom row19916Orientation.signs (fun _ => false) box19916_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box19916_7_gram7_run (by decide +kernel)

private def box19916_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_7_gram6_right.bind (run row19916Orientation.signs 32 0xa841849081a661a4a194a964645380439052436195419031649861989183546343818490649881539052903184908596936595419031936554639541649854638490649864534391903184909365954154319031849143919341))).map Grid.toRows)
private def box19916_7_gram8_run0 : Option (Grid 12) := box19916_7_gram8_run0Rows.map Grid.ofRows
private theorem box19916_7_gram8_run0_eq : (box19916_7_gram6_right.bind (run row19916Orientation.signs 32 0xa841849081a661a4a194a964645380439052436195419031649861989183546343818490649881539052903184908596936595419031936554639541649854638490649864534391903184909365954154319031849143919341)) = box19916_7_gram8_run0 := by decide +kernel

private def box19916_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_7_gram8_run0.bind (run row19916Orientation.signs 13 0xa841849081a661a4a194a9646453804390524361954190316498))).map Grid.toRows)
private def box19916_7_gram8_run32 : Option (Grid 12) := box19916_7_gram8_run32Rows.map Grid.ofRows
private theorem box19916_7_gram8_run32_eq : (box19916_7_gram8_run0.bind (run row19916Orientation.signs 13 0xa841849081a661a4a194a9646453804390524361954190316498)) = box19916_7_gram8_run32 := by decide +kernel

private theorem box19916_7_gram8_run : box19916_7_gram6_right.bind (run row19916Orientation.signs 45 0xa841849081a661a4a194a964645380439052436195419031649861989183546343818490649881539052903184908596936595419031936554639541649854638490649864534391903184909365954154319031849143919341) = box19916_7_gram8_run32 :=
  run_from_eq row19916Orientation.signs 32 13 0xa841849081a661a4a194a964645380439052436195419031649861989183546343818490649881539052903184908596936595419031936554639541649854638490649864534391903184909365954154319031849143919341 box19916_7_gram8_run0_eq (box19916_7_gram8_run32_eq)

def box19916_7_gram8 : Tree 12 := .close 45 0xa841849081a661a4a194a964645380439052436195419031649861989183546343818490649881539052903184908596936595419031936554639541649854638490649864534391903184909365954154319031849143919341
private theorem box19916_7_gram8_checked : box19916_7_gram8.checkToFrom row19916Orientation.signs (fun _ => false) box19916_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box19916_7_gram8_run (by decide +kernel)

def box19916_7_gram6 : Tree 12 := .split 3 0x938595868531 1 9 (160344178163677) box19916_7_gram7 box19916_7_gram8
private theorem box19916_7_gram6_checked : box19916_7_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_7_gram6_run box19916_7_gram6_left_eq box19916_7_gram6_right_eq box19916_7_gram7_checked box19916_7_gram8_checked

def box19916_7_gram2 : Tree 12 := .split 13 0xb265816365326132502132102153213032102153213032102153 1 8 (125798191644240) box19916_7_gram3 box19916_7_gram6
private theorem box19916_7_gram2_checked : box19916_7_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_7_gram2_run box19916_7_gram2_left_eq box19916_7_gram2_right_eq box19916_7_gram3_checked box19916_7_gram6_checked

def box19916_7_gram0 : Tree 12 := .split 18 0x6152653221303210215321303210215321303210215321303210b1757563215321303210 1 9 (113944985933378) box19916_7_gram1 box19916_7_gram2
private theorem box19916_7_gram0_checked : box19916_7_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_7_start = true :=
  Tree.checkToFrom_split_eq box19916_7_gram0_run box19916_7_gram0_left_eq box19916_7_gram0_right_eq box19916_7_gram1_checked box19916_7_gram2_checked

def box19916_7 : CoherenceTree 12 := .box box19916_7_gram0

theorem box19916_7_checked : box19916_7.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box19916_7_gram0)
    box19916_7_start_eq box19916_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
