module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box19793_0_start : Option (Grid 12) := box19793_0_startRows.map Grid.ofRows
private theorem box19793_0_start_eq : (some (angleStart row19793Pattern row19793Cuts (203787883138514, 204157319045446))) = box19793_0_start := by decide +kernel

private def box19793_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_0_start.bind (run row19793Orientation.signs 30 0x2153605250212130321021532130321072a321536571618021306120321021536052603250212130321081b321303210215321303210215321303210))).map Grid.toRows)
private def box19793_0_gram0_run0 : Option (Grid 12) := box19793_0_gram0_run0Rows.map Grid.ofRows
private theorem box19793_0_gram0_run0_eq : (box19793_0_start.bind (run row19793Orientation.signs 30 0x2153605250212130321021532130321072a321536571618021306120321021536052603250212130321081b321303210215321303210215321303210)) = box19793_0_gram0_run0 := by decide +kernel

private theorem box19793_0_gram0_run : box19793_0_start.bind (run row19793Orientation.signs 30 0x2153605250212130321021532130321072a321536571618021306120321021536052603250212130321081b321303210215321303210215321303210) = box19793_0_gram0_run0 :=
  box19793_0_gram0_run0_eq

private def box19793_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_0_gram0_run0 0 0 3 6 (102075201214517) false).map Grid.toRows)
private def box19793_0_gram0_left : Option (Grid 12) := box19793_0_gram0_leftRows.map Grid.ofRows
private theorem box19793_0_gram0_left_eq : splitChild? row19793Orientation.signs box19793_0_gram0_run0 0 0 3 6 (102075201214517) false = box19793_0_gram0_left := by decide +kernel

private def box19793_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_0_gram0_run0 0 0 3 6 (102075201214517) true).map Grid.toRows)
private def box19793_0_gram0_right : Option (Grid 12) := box19793_0_gram0_rightRows.map Grid.ofRows
private theorem box19793_0_gram0_right_eq : splitChild? row19793Orientation.signs box19793_0_gram0_run0 0 0 3 6 (102075201214517) true = box19793_0_gram0_right := by decide +kernel

private def box19793_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_0_gram0_left.bind (run row19793Orientation.signs 32 0xb387b783b352b281b72153212180812082103210b38782b572a3b7837283813282b1b27121803210b38782b5b783b3528132b27121808210321082b5b781b271b783b3817261b321816572a38273856361526532))).map Grid.toRows)
private def box19793_0_gram1_run0 : Option (Grid 12) := box19793_0_gram1_run0Rows.map Grid.ofRows
private theorem box19793_0_gram1_run0_eq : (box19793_0_gram0_left.bind (run row19793Orientation.signs 32 0xb387b783b352b281b72153212180812082103210b38782b572a3b7837283813282b1b27121803210b38782b5b783b3528132b27121808210321082b5b781b271b783b3817261b321816572a38273856361526532)) = box19793_0_gram1_run0 := by decide +kernel

private def box19793_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_0_gram1_run0.bind (run row19793Orientation.signs 10 0xb387b783b352b281b72153212180812082103210))).map Grid.toRows)
private def box19793_0_gram1_run32 : Option (Grid 12) := box19793_0_gram1_run32Rows.map Grid.ofRows
private theorem box19793_0_gram1_run32_eq : (box19793_0_gram1_run0.bind (run row19793Orientation.signs 10 0xb387b783b352b281b72153212180812082103210)) = box19793_0_gram1_run32 := by decide +kernel

private theorem box19793_0_gram1_run : box19793_0_gram0_left.bind (run row19793Orientation.signs 42 0xb387b783b352b281b72153212180812082103210b38782b572a3b7837283813282b1b27121803210b38782b5b783b3528132b27121808210321082b5b781b271b783b3817261b321816572a38273856361526532) = box19793_0_gram1_run32 :=
  run_from_eq row19793Orientation.signs 32 10 0xb387b783b352b281b72153212180812082103210b38782b572a3b7837283813282b1b27121803210b38782b5b783b3528132b27121808210321082b5b781b271b783b3817261b321816572a38273856361526532 box19793_0_gram1_run0_eq (box19793_0_gram1_run32_eq)

def box19793_0_gram1 : Tree 12 := .close 42 0xb387b783b352b281b72153212180812082103210b38782b572a3b7837283813282b1b27121803210b38782b5b783b3528132b27121808210321082b5b781b271b783b3817261b321816572a38273856361526532
private theorem box19793_0_gram1_checked : box19793_0_gram1.checkToFrom row19793Orientation.signs (fun _ => false) box19793_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box19793_0_gram1_run (by decide +kernel)

private def box19793_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_0_gram0_right.bind (run row19793Orientation.signs 18 0x105250616051653150312130612032106153215353626052653260325021213063203210))).map Grid.toRows)
private def box19793_0_gram2_run0 : Option (Grid 12) := box19793_0_gram2_run0Rows.map Grid.ofRows
private theorem box19793_0_gram2_run0_eq : (box19793_0_gram0_right.bind (run row19793Orientation.signs 18 0x105250616051653150312130612032106153215353626052653260325021213063203210)) = box19793_0_gram2_run0 := by decide +kernel

private theorem box19793_0_gram2_run : box19793_0_gram0_right.bind (run row19793Orientation.signs 18 0x105250616051653150312130612032106153215353626052653260325021213063203210) = box19793_0_gram2_run0 :=
  box19793_0_gram2_run0_eq

def box19793_0_gram2 : Tree 12 := .close 18 0x105250616051653150312130612032106153215353626052653260325021213063203210
private theorem box19793_0_gram2_checked : box19793_0_gram2.checkToFrom row19793Orientation.signs (fun _ => false) box19793_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box19793_0_gram2_run (by decide +kernel)

def box19793_0_gram0 : Tree 12 := .split 30 0x2153605250212130321021532130321072a321536571618021306120321021536052603250212130321081b321303210215321303210215321303210 3 6 (102075201214517) box19793_0_gram1 box19793_0_gram2
private theorem box19793_0_gram0_checked : box19793_0_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_0_start = true :=
  Tree.checkToFrom_split_eq box19793_0_gram0_run box19793_0_gram0_left_eq box19793_0_gram0_right_eq box19793_0_gram1_checked box19793_0_gram2_checked

def box19793_0 : CoherenceTree 12 := .box box19793_0_gram0

theorem box19793_0_checked : box19793_0.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box19793_0_gram0)
    box19793_0_start_eq box19793_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
