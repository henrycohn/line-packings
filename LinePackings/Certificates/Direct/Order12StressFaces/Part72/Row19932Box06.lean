module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box19932_6_start : Option (Grid 12) := box19932_6_startRows.map Grid.ofRows
private theorem box19932_6_start_eq : (some (angleStart row19932Pattern row19932Cuts (206743370393976, 207112806300908))) = box19932_6_start := by decide +kernel

private def box19932_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_6_start.bind (run row19932Orientation.signs 32 0x21532130321021532130321021532130321021533210213032102153213032109074215365b290412130321086b9b9a763a7a974917421533251753121303210))).map Grid.toRows)
private def box19932_6_gram0_run0 : Option (Grid 12) := box19932_6_gram0_run0Rows.map Grid.ofRows
private theorem box19932_6_gram0_run0_eq : (box19932_6_start.bind (run row19932Orientation.signs 32 0x21532130321021532130321021532130321021533210213032102153213032109074215365b290412130321086b9b9a763a7a974917421533251753121303210)) = box19932_6_gram0_run0 := by decide +kernel

private theorem box19932_6_gram0_run : box19932_6_start.bind (run row19932Orientation.signs 32 0x21532130321021532130321021532130321021533210213032102153213032109074215365b290412130321086b9b9a763a7a974917421533251753121303210) = box19932_6_gram0_run0 :=
  box19932_6_gram0_run0_eq

private def box19932_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_6_gram0_run0 0 0 3 6 (99142224510928) false).map Grid.toRows)
private def box19932_6_gram0_left : Option (Grid 12) := box19932_6_gram0_leftRows.map Grid.ofRows
private theorem box19932_6_gram0_left_eq : splitChild? row19932Orientation.signs box19932_6_gram0_run0 0 0 3 6 (99142224510928) false = box19932_6_gram0_left := by decide +kernel

private def box19932_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_6_gram0_run0 0 0 3 6 (99142224510928) true).map Grid.toRows)
private def box19932_6_gram0_right : Option (Grid 12) := box19932_6_gram0_rightRows.map Grid.ofRows
private theorem box19932_6_gram0_right_eq : splitChild? row19932Orientation.signs box19932_6_gram0_run0 0 0 3 6 (99142224510928) true = box19932_6_gram0_right := by decide +kernel

private def box19932_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_6_gram0_left.bind (run row19932Orientation.signs 8 0x9271b165725361536152653260323210))).map Grid.toRows)
private def box19932_6_gram1_run0 : Option (Grid 12) := box19932_6_gram1_run0Rows.map Grid.ofRows
private theorem box19932_6_gram1_run0_eq : (box19932_6_gram0_left.bind (run row19932Orientation.signs 8 0x9271b165725361536152653260323210)) = box19932_6_gram1_run0 := by decide +kernel

private theorem box19932_6_gram1_run : box19932_6_gram0_left.bind (run row19932Orientation.signs 8 0x9271b165725361536152653260323210) = box19932_6_gram1_run0 :=
  box19932_6_gram1_run0_eq

private def box19932_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_6_gram1_run0 0 0 0 6 (115852942349461) false).map Grid.toRows)
private def box19932_6_gram1_left : Option (Grid 12) := box19932_6_gram1_leftRows.map Grid.ofRows
private theorem box19932_6_gram1_left_eq : splitChild? row19932Orientation.signs box19932_6_gram1_run0 0 0 0 6 (115852942349461) false = box19932_6_gram1_left := by decide +kernel

private def box19932_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_6_gram1_run0 0 0 0 6 (115852942349461) true).map Grid.toRows)
private def box19932_6_gram1_right : Option (Grid 12) := box19932_6_gram1_rightRows.map Grid.ofRows
private theorem box19932_6_gram1_right_eq : splitChild? row19932Orientation.signs box19932_6_gram1_run0 0 0 0 6 (115852942349461) true = box19932_6_gram1_right := by decide +kernel

private def box19932_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_6_gram1_left.bind (run row19932Orientation.signs 13 0x20966094906490626490648086b9409660949062b96164806130))).map Grid.toRows)
private def box19932_6_gram2_run0 : Option (Grid 12) := box19932_6_gram2_run0Rows.map Grid.ofRows
private theorem box19932_6_gram2_run0_eq : (box19932_6_gram1_left.bind (run row19932Orientation.signs 13 0x20966094906490626490648086b9409660949062b96164806130)) = box19932_6_gram2_run0 := by decide +kernel

private theorem box19932_6_gram2_run : box19932_6_gram1_left.bind (run row19932Orientation.signs 13 0x20966094906490626490648086b9409660949062b96164806130) = box19932_6_gram2_run0 :=
  box19932_6_gram2_run0_eq

def box19932_6_gram2 : Tree 12 := .close 13 0x20966094906490626490648086b9409660949062b96164806130
private theorem box19932_6_gram2_checked : box19932_6_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_6_gram2_run (by decide +kernel)

private theorem box19932_6_gram3_run : box19932_6_gram1_right.bind (run row19932Orientation.signs 0 0x0) = box19932_6_gram1_right :=
  run_from_zero row19932Orientation.signs 0 box19932_6_gram1_right

private def box19932_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_6_gram1_right 0 0 3 6 (60686629454510) false).map Grid.toRows)
private def box19932_6_gram3_left : Option (Grid 12) := box19932_6_gram3_leftRows.map Grid.ofRows
private theorem box19932_6_gram3_left_eq : splitChild? row19932Orientation.signs box19932_6_gram1_right 0 0 3 6 (60686629454510) false = box19932_6_gram3_left := by decide +kernel

private def box19932_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_6_gram1_right 0 0 3 6 (60686629454510) true).map Grid.toRows)
private def box19932_6_gram3_right : Option (Grid 12) := box19932_6_gram3_rightRows.map Grid.ofRows
private theorem box19932_6_gram3_right_eq : splitChild? row19932Orientation.signs box19932_6_gram1_right 0 0 3 6 (60686629454510) true = box19932_6_gram3_right := by decide +kernel

private def box19932_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_6_gram3_left.bind (run row19932Orientation.signs 32 0x3190913093b890626052b96192315021913021309310321093b82196b365b1659062615260526532b9619231903150212130321093b82196b36561526532b961213032102196b165615361526532))).map Grid.toRows)
private def box19932_6_gram4_run0 : Option (Grid 12) := box19932_6_gram4_run0Rows.map Grid.ofRows
private theorem box19932_6_gram4_run0_eq : (box19932_6_gram3_left.bind (run row19932Orientation.signs 32 0x3190913093b890626052b96192315021913021309310321093b82196b365b1659062615260526532b9619231903150212130321093b82196b36561526532b961213032102196b165615361526532)) = box19932_6_gram4_run0 := by decide +kernel

private def box19932_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_6_gram4_run0.bind (run row19932Orientation.signs 7 0x3190913093b890626052b9619231))).map Grid.toRows)
private def box19932_6_gram4_run32 : Option (Grid 12) := box19932_6_gram4_run32Rows.map Grid.ofRows
private theorem box19932_6_gram4_run32_eq : (box19932_6_gram4_run0.bind (run row19932Orientation.signs 7 0x3190913093b890626052b9619231)) = box19932_6_gram4_run32 := by decide +kernel

private theorem box19932_6_gram4_run : box19932_6_gram3_left.bind (run row19932Orientation.signs 39 0x3190913093b890626052b96192315021913021309310321093b82196b365b1659062615260526532b9619231903150212130321093b82196b36561526532b961213032102196b165615361526532) = box19932_6_gram4_run32 :=
  run_from_eq row19932Orientation.signs 32 7 0x3190913093b890626052b96192315021913021309310321093b82196b365b1659062615260526532b9619231903150212130321093b82196b36561526532b961213032102196b165615361526532 box19932_6_gram4_run0_eq (box19932_6_gram4_run32_eq)

def box19932_6_gram4 : Tree 12 := .close 39 0x3190913093b890626052b96192315021913021309310321093b82196b365b1659062615260526532b9619231903150212130321093b82196b36561526532b961213032102196b165615361526532
private theorem box19932_6_gram4_checked : box19932_6_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box19932_6_gram4_run (by decide +kernel)

private def box19932_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_6_gram3_right.bind (run row19932Orientation.signs 10 0x6052653253216021502121303210219661535362))).map Grid.toRows)
private def box19932_6_gram5_run0 : Option (Grid 12) := box19932_6_gram5_run0Rows.map Grid.ofRows
private theorem box19932_6_gram5_run0_eq : (box19932_6_gram3_right.bind (run row19932Orientation.signs 10 0x6052653253216021502121303210219661535362)) = box19932_6_gram5_run0 := by decide +kernel

private theorem box19932_6_gram5_run : box19932_6_gram3_right.bind (run row19932Orientation.signs 10 0x6052653253216021502121303210219661535362) = box19932_6_gram5_run0 :=
  box19932_6_gram5_run0_eq

def box19932_6_gram5 : Tree 12 := .close 10 0x6052653253216021502121303210219661535362
private theorem box19932_6_gram5_checked : box19932_6_gram5.checkToFrom row19932Orientation.signs (fun _ => false) box19932_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box19932_6_gram5_run (by decide +kernel)

def box19932_6_gram3 : Tree 12 := .split 0 0x0 3 6 (60686629454510) box19932_6_gram4 box19932_6_gram5
private theorem box19932_6_gram3_checked : box19932_6_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box19932_6_gram3_run box19932_6_gram3_left_eq box19932_6_gram3_right_eq box19932_6_gram4_checked box19932_6_gram5_checked

def box19932_6_gram1 : Tree 12 := .split 8 0x9271b165725361536152653260323210 0 6 (115852942349461) box19932_6_gram2 box19932_6_gram3
private theorem box19932_6_gram1_checked : box19932_6_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_6_gram1_run box19932_6_gram1_left_eq box19932_6_gram1_right_eq box19932_6_gram2_checked box19932_6_gram3_checked

private def box19932_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_6_gram0_right.bind (run row19932Orientation.signs 14 0x30616351605165316120615321535362605265326032502121303210))).map Grid.toRows)
private def box19932_6_gram6_run0 : Option (Grid 12) := box19932_6_gram6_run0Rows.map Grid.ofRows
private theorem box19932_6_gram6_run0_eq : (box19932_6_gram0_right.bind (run row19932Orientation.signs 14 0x30616351605165316120615321535362605265326032502121303210)) = box19932_6_gram6_run0 := by decide +kernel

private theorem box19932_6_gram6_run : box19932_6_gram0_right.bind (run row19932Orientation.signs 14 0x30616351605165316120615321535362605265326032502121303210) = box19932_6_gram6_run0 :=
  box19932_6_gram6_run0_eq

def box19932_6_gram6 : Tree 12 := .close 14 0x30616351605165316120615321535362605265326032502121303210
private theorem box19932_6_gram6_checked : box19932_6_gram6.checkToFrom row19932Orientation.signs (fun _ => false) box19932_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_6_gram6_run (by decide +kernel)

def box19932_6_gram0 : Tree 12 := .split 32 0x21532130321021532130321021532130321021533210213032102153213032109074215365b290412130321086b9b9a763a7a974917421533251753121303210 3 6 (99142224510928) box19932_6_gram1 box19932_6_gram6
private theorem box19932_6_gram0_checked : box19932_6_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_6_start = true :=
  Tree.checkToFrom_split_eq box19932_6_gram0_run box19932_6_gram0_left_eq box19932_6_gram0_right_eq box19932_6_gram1_checked box19932_6_gram6_checked

def box19932_6 : CoherenceTree 12 := .box box19932_6_gram0

theorem box19932_6_checked : box19932_6.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box19932_6_gram0)
    box19932_6_start_eq box19932_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
