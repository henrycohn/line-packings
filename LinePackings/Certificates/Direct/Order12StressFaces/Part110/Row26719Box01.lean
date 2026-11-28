module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26719Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26719 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26719_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26719Pattern row26719Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box26719_1_start : Option (Grid 12) := box26719_1_startRows.map Grid.ofRows
private theorem box26719_1_start_eq : (some (angleStart row26719Pattern row26719Cuts (204526754952379, 205265626766245))) = box26719_1_start := by decide +kernel

private def box26719_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_1_start.bind (run row26719Orientation.signs 15 0xb593b08342b8b3849184925382303210b49898b490438043708180412150))).map Grid.toRows)
private def box26719_1_gram0_run0 : Option (Grid 12) := box26719_1_gram0_run0Rows.map Grid.ofRows
private theorem box26719_1_gram0_run0_eq : (box26719_1_start.bind (run row26719Orientation.signs 15 0xb593b08342b8b3849184925382303210b49898b490438043708180412150)) = box26719_1_gram0_run0 := by decide +kernel

private theorem box26719_1_gram0_run : box26719_1_start.bind (run row26719Orientation.signs 15 0xb593b08342b8b3849184925382303210b49898b490438043708180412150) = box26719_1_gram0_run0 :=
  box26719_1_gram0_run0_eq

private def box26719_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_1_gram0_run0 0 0 4 7 (-100859517445552) false).map Grid.toRows)
private def box26719_1_gram0_left : Option (Grid 12) := box26719_1_gram0_leftRows.map Grid.ofRows
private theorem box26719_1_gram0_left_eq : splitChild? row26719Orientation.signs box26719_1_gram0_run0 0 0 4 7 (-100859517445552) false = box26719_1_gram0_left := by decide +kernel

private def box26719_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_1_gram0_run0 0 0 4 7 (-100859517445552) true).map Grid.toRows)
private def box26719_1_gram0_right : Option (Grid 12) := box26719_1_gram0_rightRows.map Grid.ofRows
private theorem box26719_1_gram0_right_eq : splitChild? row26719Orientation.signs box26719_1_gram0_run0 0 0 4 7 (-100859517445552) true = box26719_1_gram0_right := by decide +kernel

private def box26719_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_1_gram0_left.bind (run row26719Orientation.signs 15 0x324042303210324142312140429742317480218082747081429771947480))).map Grid.toRows)
private def box26719_1_gram1_run0 : Option (Grid 12) := box26719_1_gram1_run0Rows.map Grid.ofRows
private theorem box26719_1_gram1_run0_eq : (box26719_1_gram0_left.bind (run row26719Orientation.signs 15 0x324042303210324142312140429742317480218082747081429771947480)) = box26719_1_gram1_run0 := by decide +kernel

private theorem box26719_1_gram1_run : box26719_1_gram0_left.bind (run row26719Orientation.signs 15 0x324042303210324142312140429742317480218082747081429771947480) = box26719_1_gram1_run0 :=
  box26719_1_gram1_run0_eq

def box26719_1_gram1 : Tree 12 := .close 15 0x324042303210324142312140429742317480218082747081429771947480
private theorem box26719_1_gram1_checked : box26719_1_gram1.checkToFrom row26719Orientation.signs (fun _ => false) box26719_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box26719_1_gram1_run (by decide +kernel)

private theorem box26719_1_gram2_run : box26719_1_gram0_right.bind (run row26719Orientation.signs 0 0x0) = box26719_1_gram0_right :=
  run_from_zero row26719Orientation.signs 0 box26719_1_gram0_right

private def box26719_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_1_gram0_right 0 0 0 7 (97570618336377) false).map Grid.toRows)
private def box26719_1_gram2_left : Option (Grid 12) := box26719_1_gram2_leftRows.map Grid.ofRows
private theorem box26719_1_gram2_left_eq : splitChild? row26719Orientation.signs box26719_1_gram0_right 0 0 0 7 (97570618336377) false = box26719_1_gram2_left := by decide +kernel

private def box26719_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26719Orientation.signs box26719_1_gram0_right 0 0 0 7 (97570618336377) true).map Grid.toRows)
private def box26719_1_gram2_right : Option (Grid 12) := box26719_1_gram2_rightRows.map Grid.ofRows
private theorem box26719_1_gram2_right_eq : splitChild? row26719Orientation.signs box26719_1_gram0_right 0 0 0 7 (97570618336377) true = box26719_1_gram2_right := by decide +kernel

private def box26719_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_1_gram2_left.bind (run row26719Orientation.signs 32 0x82b7b2944231b48021808250321085b7b083b352538150818521b58021808230321085b7b287b5939253b082953232815081823185215321328021808230321085b782b7218082708740))).map Grid.toRows)
private def box26719_1_gram3_run0 : Option (Grid 12) := box26719_1_gram3_run0Rows.map Grid.ofRows
private theorem box26719_1_gram3_run0_eq : (box26719_1_gram2_left.bind (run row26719Orientation.signs 32 0x82b7b2944231b48021808250321085b7b083b352538150818521b58021808230321085b7b287b5939253b082953232815081823185215321328021808230321085b782b7218082708740)) = box26719_1_gram3_run0 := by decide +kernel

private def box26719_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_1_gram3_run0.bind (run row26719Orientation.signs 5 0x82b7b2944231b4802180))).map Grid.toRows)
private def box26719_1_gram3_run32 : Option (Grid 12) := box26719_1_gram3_run32Rows.map Grid.ofRows
private theorem box26719_1_gram3_run32_eq : (box26719_1_gram3_run0.bind (run row26719Orientation.signs 5 0x82b7b2944231b4802180)) = box26719_1_gram3_run32 := by decide +kernel

private theorem box26719_1_gram3_run : box26719_1_gram2_left.bind (run row26719Orientation.signs 37 0x82b7b2944231b48021808250321085b7b083b352538150818521b58021808230321085b7b287b5939253b082953232815081823185215321328021808230321085b782b7218082708740) = box26719_1_gram3_run32 :=
  run_from_eq row26719Orientation.signs 32 5 0x82b7b2944231b48021808250321085b7b083b352538150818521b58021808230321085b7b287b5939253b082953232815081823185215321328021808230321085b782b7218082708740 box26719_1_gram3_run0_eq (box26719_1_gram3_run32_eq)

def box26719_1_gram3 : Tree 12 := .close 37 0x82b7b2944231b48021808250321085b7b083b352538150818521b58021808230321085b7b287b5939253b082953232815081823185215321328021808230321085b782b7218082708740
private theorem box26719_1_gram3_checked : box26719_1_gram3.checkToFrom row26719Orientation.signs (fun _ => false) box26719_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box26719_1_gram3_run (by decide +kernel)

private def box26719_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26719_1_gram2_right.bind (run row26719Orientation.signs 4 0xb9809840b0729072))).map Grid.toRows)
private def box26719_1_gram4_run0 : Option (Grid 12) := box26719_1_gram4_run0Rows.map Grid.ofRows
private theorem box26719_1_gram4_run0_eq : (box26719_1_gram2_right.bind (run row26719Orientation.signs 4 0xb9809840b0729072)) = box26719_1_gram4_run0 := by decide +kernel

private theorem box26719_1_gram4_run : box26719_1_gram2_right.bind (run row26719Orientation.signs 4 0xb9809840b0729072) = box26719_1_gram4_run0 :=
  box26719_1_gram4_run0_eq

def box26719_1_gram4 : Tree 12 := .close 4 0xb9809840b0729072
private theorem box26719_1_gram4_checked : box26719_1_gram4.checkToFrom row26719Orientation.signs (fun _ => false) box26719_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box26719_1_gram4_run (by decide +kernel)

def box26719_1_gram2 : Tree 12 := .split 0 0x0 0 7 (97570618336377) box26719_1_gram3 box26719_1_gram4
private theorem box26719_1_gram2_checked : box26719_1_gram2.checkToFrom row26719Orientation.signs (fun _ => false) box26719_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box26719_1_gram2_run box26719_1_gram2_left_eq box26719_1_gram2_right_eq box26719_1_gram3_checked box26719_1_gram4_checked

def box26719_1_gram0 : Tree 12 := .split 15 0xb593b08342b8b3849184925382303210b49898b490438043708180412150 4 7 (-100859517445552) box26719_1_gram1 box26719_1_gram2
private theorem box26719_1_gram0_checked : box26719_1_gram0.checkToFrom row26719Orientation.signs (fun _ => false) box26719_1_start = true :=
  Tree.checkToFrom_split_eq box26719_1_gram0_run box26719_1_gram0_left_eq box26719_1_gram0_right_eq box26719_1_gram1_checked box26719_1_gram2_checked

def box26719_1 : CoherenceTree 12 := .box box26719_1_gram0

theorem box26719_1_checked : box26719_1.withAngles row26719Pattern row26719Orientation.signs row26719Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26719Pattern) (s := row26719Orientation.signs) (cuts := row26719Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box26719_1_gram0)
    box26719_1_start_eq box26719_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
