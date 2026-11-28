module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26719 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26719_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26719Pattern row26719Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box26719_12_start : Option (Grid 12) := box26719_12_startRows.map Grid.ofRows
private theorem box26719_12_start_eq : (some (angleStart row26719Pattern row26719Cuts (209329421742506, 209698857649439))) = box26719_12_start := by decide +kernel

private def box26719_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_12_start.bind (run row26719Orientation.signs 19 0xb083b3849184925382303210b49898b42150b49898b450212150904380437081804185315021))).map Grid.toRows)
private def box26719_12_gram0_run0 : Option (Grid 12) := box26719_12_gram0_run0Rows.map Grid.ofRows
private theorem box26719_12_gram0_run0_eq : (box26719_12_start.bind (run row26719Orientation.signs 19 0xb083b3849184925382303210b49898b42150b49898b450212150904380437081804185315021)) = box26719_12_gram0_run0 := by decide +kernel

private theorem box26719_12_gram0_run : box26719_12_start.bind (run row26719Orientation.signs 19 0xb083b3849184925382303210b49898b42150b49898b450212150904380437081804185315021) = box26719_12_gram0_run0 :=
  box26719_12_gram0_run0_eq

private def box26719_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_12_gram0_run0 0 0 4 7 (-98231917680788) false).map Grid.toRows)
private def box26719_12_gram0_left : Option (Grid 12) := box26719_12_gram0_leftRows.map Grid.ofRows
private theorem box26719_12_gram0_left_eq : splitChild? row26719Orientation.signs box26719_12_gram0_run0 0 0 4 7 (-98231917680788) false = box26719_12_gram0_left := by decide +kernel

private def box26719_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_12_gram0_run0 0 0 4 7 (-98231917680788) true).map Grid.toRows)
private def box26719_12_gram0_right : Option (Grid 12) := box26719_12_gram0_rightRows.map Grid.ofRows
private theorem box26719_12_gram0_right_eq : splitChild? row26719Orientation.signs box26719_12_gram0_run0 0 0 4 7 (-98231917680788) true = box26719_12_gram0_right := by decide +kernel

private def box26719_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_12_gram0_left.bind (run row26719Orientation.signs 32 0x4032423121808240324082303210429792813241748087402140429792537081423121808230321071949184827474802180874098b4827491747081b48042977194b074748071808740))).map Grid.toRows)
private def box26719_12_gram1_run0 : Option (Grid 12) := box26719_12_gram1_run0Rows.map Grid.ofRows
private theorem box26719_12_gram1_run0_eq : (box26719_12_gram0_left.bind (run row26719Orientation.signs 32 0x4032423121808240324082303210429792813241748087402140429792537081423121808230321071949184827474802180874098b4827491747081b48042977194b074748071808740)) = box26719_12_gram1_run0 := by decide +kernel

private def box26719_12_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_12_gram1_run0.bind (run row26719Orientation.signs 5 0x40324231218082403240))).map Grid.toRows)
private def box26719_12_gram1_run32 : Option (Grid 12) := box26719_12_gram1_run32Rows.map Grid.ofRows
private theorem box26719_12_gram1_run32_eq : (box26719_12_gram1_run0.bind (run row26719Orientation.signs 5 0x40324231218082403240)) = box26719_12_gram1_run32 := by decide +kernel

private theorem box26719_12_gram1_run : box26719_12_gram0_left.bind (run row26719Orientation.signs 37 0x4032423121808240324082303210429792813241748087402140429792537081423121808230321071949184827474802180874098b4827491747081b48042977194b074748071808740) = box26719_12_gram1_run32 :=
  run_from_eq row26719Orientation.signs 32 5 0x4032423121808240324082303210429792813241748087402140429792537081423121808230321071949184827474802180874098b4827491747081b48042977194b074748071808740 box26719_12_gram1_run0_eq (box26719_12_gram1_run32_eq)

def box26719_12_gram1 : Tree 12 := .close 37 0x4032423121808240324082303210429792813241748087402140429792537081423121808230321071949184827474802180874098b4827491747081b48042977194b074748071808740
private theorem box26719_12_gram1_checked : box26719_12_gram1.checkToFrom row26719Orientation.signs (fun _ => false) box26719_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box26719_12_gram1_run (by decide +kernel)

private theorem box26719_12_gram2_run : box26719_12_gram0_right.bind (run row26719Orientation.signs 0 0x0) = box26719_12_gram0_right :=
  run_from_zero row26719Orientation.signs 0 box26719_12_gram0_right

private def box26719_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_12_gram0_right 0 0 0 7 (94685743973353) false).map Grid.toRows)
private def box26719_12_gram2_left : Option (Grid 12) := box26719_12_gram2_leftRows.map Grid.ofRows
private theorem box26719_12_gram2_left_eq : splitChild? row26719Orientation.signs box26719_12_gram0_right 0 0 0 7 (94685743973353) false = box26719_12_gram2_left := by decide +kernel

private def box26719_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_12_gram0_right 0 0 0 7 (94685743973353) true).map Grid.toRows)
private def box26719_12_gram2_right : Option (Grid 12) := box26719_12_gram2_rightRows.map Grid.ofRows
private theorem box26719_12_gram2_right_eq : splitChild? row26719Orientation.signs box26719_12_gram0_right 0 0 0 7 (94685743973353) true = box26719_12_gram2_right := by decide +kernel

private def box26719_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_12_gram2_left.bind (run row26719Orientation.signs 32 0x85212180824042b985b792b4b27487b0b480b081b180b175b043b0827180827087408720b384708282314231b580b4802180827087403210b083b143b382b082708242813281508182318521b3845021b480218082303210b287b184b0828231b480218082303210b5a9b082218082708740))).map Grid.toRows)
private def box26719_12_gram3_run0 : Option (Grid 12) := box26719_12_gram3_run0Rows.map Grid.ofRows
private theorem box26719_12_gram3_run0_eq : (box26719_12_gram2_left.bind (run row26719Orientation.signs 32 0x85212180824042b985b792b4b27487b0b480b081b180b175b043b0827180827087408720b384708282314231b580b4802180827087403210b083b143b382b082708242813281508182318521b3845021b480218082303210b287b184b0828231b480218082303210b5a9b082218082708740)) = box26719_12_gram3_run0 := by decide +kernel

private def box26719_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_12_gram3_run0.bind (run row26719Orientation.signs 25 0x85212180824042b985b792b4b27487b0b480b081b180b175b043b0827180827087408720b384708282314231b580b4802180))).map Grid.toRows)
private def box26719_12_gram3_run32 : Option (Grid 12) := box26719_12_gram3_run32Rows.map Grid.ofRows
private theorem box26719_12_gram3_run32_eq : (box26719_12_gram3_run0.bind (run row26719Orientation.signs 25 0x85212180824042b985b792b4b27487b0b480b081b180b175b043b0827180827087408720b384708282314231b580b4802180)) = box26719_12_gram3_run32 := by decide +kernel

private theorem box26719_12_gram3_run : box26719_12_gram2_left.bind (run row26719Orientation.signs 57 0x85212180824042b985b792b4b27487b0b480b081b180b175b043b0827180827087408720b384708282314231b580b4802180827087403210b083b143b382b082708242813281508182318521b3845021b480218082303210b287b184b0828231b480218082303210b5a9b082218082708740) = box26719_12_gram3_run32 :=
  run_from_eq row26719Orientation.signs 32 25 0x85212180824042b985b792b4b27487b0b480b081b180b175b043b0827180827087408720b384708282314231b580b4802180827087403210b083b143b382b082708242813281508182318521b3845021b480218082303210b287b184b0828231b480218082303210b5a9b082218082708740 box26719_12_gram3_run0_eq (box26719_12_gram3_run32_eq)

def box26719_12_gram3 : Tree 12 := .close 57 0x85212180824042b985b792b4b27487b0b480b081b180b175b043b0827180827087408720b384708282314231b580b4802180827087403210b083b143b382b082708242813281508182318521b3845021b480218082303210b287b184b0828231b480218082303210b5a9b082218082708740
private theorem box26719_12_gram3_checked : box26719_12_gram3.checkToFrom row26719Orientation.signs (fun _ => false) box26719_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box26719_12_gram3_run (by decide +kernel)

private def box26719_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_12_gram2_right.bind (run row26719Orientation.signs 14 0x90849072708198b087b0b0989084925398b098409573b07290727380))).map Grid.toRows)
private def box26719_12_gram4_run0 : Option (Grid 12) := box26719_12_gram4_run0Rows.map Grid.ofRows
private theorem box26719_12_gram4_run0_eq : (box26719_12_gram2_right.bind (run row26719Orientation.signs 14 0x90849072708198b087b0b0989084925398b098409573b07290727380)) = box26719_12_gram4_run0 := by decide +kernel

private theorem box26719_12_gram4_run : box26719_12_gram2_right.bind (run row26719Orientation.signs 14 0x90849072708198b087b0b0989084925398b098409573b07290727380) = box26719_12_gram4_run0 :=
  box26719_12_gram4_run0_eq

def box26719_12_gram4 : Tree 12 := .close 14 0x90849072708198b087b0b0989084925398b098409573b07290727380
private theorem box26719_12_gram4_checked : box26719_12_gram4.checkToFrom row26719Orientation.signs (fun _ => false) box26719_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box26719_12_gram4_run (by decide +kernel)

def box26719_12_gram2 : Tree 12 := .split 0 0x0 0 7 (94685743973353) box26719_12_gram3 box26719_12_gram4
private theorem box26719_12_gram2_checked : box26719_12_gram2.checkToFrom row26719Orientation.signs (fun _ => false) box26719_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box26719_12_gram2_run box26719_12_gram2_left_eq box26719_12_gram2_right_eq box26719_12_gram3_checked box26719_12_gram4_checked

def box26719_12_gram0 : Tree 12 := .split 19 0xb083b3849184925382303210b49898b42150b49898b450212150904380437081804185315021 4 7 (-98231917680788) box26719_12_gram1 box26719_12_gram2
private theorem box26719_12_gram0_checked : box26719_12_gram0.checkToFrom row26719Orientation.signs (fun _ => false) box26719_12_start = true :=
  Tree.checkToFrom_split_eq box26719_12_gram0_run box26719_12_gram0_left_eq box26719_12_gram0_right_eq box26719_12_gram1_checked box26719_12_gram2_checked

def box26719_12 : CoherenceTree 12 := .box box26719_12_gram0

theorem box26719_12_checked : box26719_12.withAngles row26719Pattern row26719Orientation.signs row26719Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26719Pattern) (s := row26719Orientation.signs) (cuts := row26719Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26719_12_gram0)
    box26719_12_start_eq box26719_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
