module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26394 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26394_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26394Pattern row26394Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box26394_1_start : Option (Grid 12) := box26394_1_startRows.map Grid.ofRows
private theorem box26394_1_start_eq : (some (angleStart row26394Pattern row26394Cuts (205265626766245, 206743370393976))) = box26394_1_start := by decide +kernel

private def box26394_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_1_start.bind (run row26394Orientation.signs 9 0x92a38073715332107398216073a9a3989043))).map Grid.toRows)
private def box26394_1_gram0_run0 : Option (Grid 12) := box26394_1_gram0_run0Rows.map Grid.ofRows
private theorem box26394_1_gram0_run0_eq : (box26394_1_start.bind (run row26394Orientation.signs 9 0x92a38073715332107398216073a9a3989043)) = box26394_1_gram0_run0 := by decide +kernel

private theorem box26394_1_gram0_run : box26394_1_start.bind (run row26394Orientation.signs 9 0x92a38073715332107398216073a9a3989043) = box26394_1_gram0_run0 :=
  box26394_1_gram0_run0_eq

private def box26394_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_1_gram0_run0 0 0 4 8 (102243392535734) false).map Grid.toRows)
private def box26394_1_gram0_left : Option (Grid 12) := box26394_1_gram0_leftRows.map Grid.ofRows
private theorem box26394_1_gram0_left_eq : splitChild? row26394Orientation.signs box26394_1_gram0_run0 0 0 4 8 (102243392535734) false = box26394_1_gram0_left := by decide +kernel

private def box26394_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_1_gram0_run0 0 0 4 8 (102243392535734) true).map Grid.toRows)
private def box26394_1_gram0_right : Option (Grid 12) := box26394_1_gram0_rightRows.map Grid.ofRows
private theorem box26394_1_gram0_right_eq : splitChild? row26394Orientation.signs box26394_1_gram0_run0 0 0 4 8 (102243392535734) true = box26394_1_gram0_right := by decide +kernel

private def box26394_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_1_gram0_left.bind (run row26394Orientation.signs 31 0x82102198829780949184908480938143849090729281213032102198918490848093907291402130829792a38273907232a0a098a0879084908370838043))).map Grid.toRows)
private def box26394_1_gram1_run0 : Option (Grid 12) := box26394_1_gram1_run0Rows.map Grid.ofRows
private theorem box26394_1_gram1_run0_eq : (box26394_1_gram0_left.bind (run row26394Orientation.signs 31 0x82102198829780949184908480938143849090729281213032102198918490848093907291402130829792a38273907232a0a098a0879084908370838043)) = box26394_1_gram1_run0 := by decide +kernel

private theorem box26394_1_gram1_run : box26394_1_gram0_left.bind (run row26394Orientation.signs 31 0x82102198829780949184908480938143849090729281213032102198918490848093907291402130829792a38273907232a0a098a0879084908370838043) = box26394_1_gram1_run0 :=
  box26394_1_gram1_run0_eq

def box26394_1_gram1 : Tree 12 := .close 31 0x82102198829780949184908480938143849090729281213032102198918490848093907291402130829792a38273907232a0a098a0879084908370838043
private theorem box26394_1_gram1_checked : box26394_1_gram1.checkToFrom row26394Orientation.signs (fun _ => false) box26394_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box26394_1_gram1_run (by decide +kernel)

private def box26394_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_1_gram0_right.bind (run row26394Orientation.signs 2 0x82308043))).map Grid.toRows)
private def box26394_1_gram2_run0 : Option (Grid 12) := box26394_1_gram2_run0Rows.map Grid.ofRows
private theorem box26394_1_gram2_run0_eq : (box26394_1_gram0_right.bind (run row26394Orientation.signs 2 0x82308043)) = box26394_1_gram2_run0 := by decide +kernel

private theorem box26394_1_gram2_run : box26394_1_gram0_right.bind (run row26394Orientation.signs 2 0x82308043) = box26394_1_gram2_run0 :=
  box26394_1_gram2_run0_eq

private def box26394_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_1_gram2_run0 0 0 4 8 (142116100933364) false).map Grid.toRows)
private def box26394_1_gram2_left : Option (Grid 12) := box26394_1_gram2_leftRows.map Grid.ofRows
private theorem box26394_1_gram2_left_eq : splitChild? row26394Orientation.signs box26394_1_gram2_run0 0 0 4 8 (142116100933364) false = box26394_1_gram2_left := by decide +kernel

private def box26394_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_1_gram2_run0 0 0 4 8 (142116100933364) true).map Grid.toRows)
private def box26394_1_gram2_right : Option (Grid 12) := box26394_1_gram2_rightRows.map Grid.ofRows
private theorem box26394_1_gram2_right_eq : splitChild? row26394Orientation.signs box26394_1_gram2_run0 0 0 4 8 (142116100933364) true = box26394_1_gram2_right := by decide +kernel

private def box26394_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_1_gram2_left.bind (run row26394Orientation.signs 32 0x316461b263a2a382b172716276b182b1b281b2618261a621218032403210a6b832987198a2978297928742b6b1a56384a182918286b1b481b2818261ba218621928042802180a29782979287b175a682a18286b1b281b26182619280218071988297b1759182908286b182b1b281b26186219280218071988297b1759182928021807198829791829082904192809180218082979082907292812180829792a3823032102180708381438043))).map Grid.toRows)
private def box26394_1_gram3_run0 : Option (Grid 12) := box26394_1_gram3_run0Rows.map Grid.ofRows
private theorem box26394_1_gram3_run0_eq : (box26394_1_gram2_left.bind (run row26394Orientation.signs 32 0x316461b263a2a382b172716276b182b1b281b2618261a621218032403210a6b832987198a2978297928742b6b1a56384a182918286b1b481b2818261ba218621928042802180a29782979287b175a682a18286b1b281b26182619280218071988297b1759182908286b182b1b281b26186219280218071988297b1759182928021807198829791829082904192809180218082979082907292812180829792a3823032102180708381438043)) = box26394_1_gram3_run0 := by decide +kernel

private def box26394_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_1_gram3_run0.bind (run row26394Orientation.signs 32 0x316461b263a2a382b172716276b182b1b281b2618261a621218032403210a6b832987198a2978297928742b6b1a56384a182918286b1b481b2818261ba218621928042802180a29782979287b175a682a18286b1b281b26182619280218071988297b1759182908286b182b1))).map Grid.toRows)
private def box26394_1_gram3_run32 : Option (Grid 12) := box26394_1_gram3_run32Rows.map Grid.ofRows
private theorem box26394_1_gram3_run32_eq : (box26394_1_gram3_run0.bind (run row26394Orientation.signs 32 0x316461b263a2a382b172716276b182b1b281b2618261a621218032403210a6b832987198a2978297928742b6b1a56384a182918286b1b481b2818261ba218621928042802180a29782979287b175a682a18286b1b281b26182619280218071988297b1759182908286b182b1)) = box26394_1_gram3_run32 := by decide +kernel

private def box26394_1_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_1_gram3_run32.bind (run row26394Orientation.signs 22 0x316461b263a2a382b172716276b182b1b281b2618261a621218032403210a6b832987198a2978297928742b6))).map Grid.toRows)
private def box26394_1_gram3_run64 : Option (Grid 12) := box26394_1_gram3_run64Rows.map Grid.ofRows
private theorem box26394_1_gram3_run64_eq : (box26394_1_gram3_run32.bind (run row26394Orientation.signs 22 0x316461b263a2a382b172716276b182b1b281b2618261a621218032403210a6b832987198a2978297928742b6)) = box26394_1_gram3_run64 := by decide +kernel

private theorem box26394_1_gram3_run : box26394_1_gram2_left.bind (run row26394Orientation.signs 86 0x316461b263a2a382b172716276b182b1b281b2618261a621218032403210a6b832987198a2978297928742b6b1a56384a182918286b1b481b2818261ba218621928042802180a29782979287b175a682a18286b1b281b26182619280218071988297b1759182908286b182b1b281b26186219280218071988297b1759182928021807198829791829082904192809180218082979082907292812180829792a3823032102180708381438043) = box26394_1_gram3_run64 :=
  run_from_eq row26394Orientation.signs 32 54 0x316461b263a2a382b172716276b182b1b281b2618261a621218032403210a6b832987198a2978297928742b6b1a56384a182918286b1b481b2818261ba218621928042802180a29782979287b175a682a18286b1b281b26182619280218071988297b1759182908286b182b1b281b26186219280218071988297b1759182928021807198829791829082904192809180218082979082907292812180829792a3823032102180708381438043 box26394_1_gram3_run0_eq (run_from_eq row26394Orientation.signs 32 22 0x316461b263a2a382b172716276b182b1b281b2618261a621218032403210a6b832987198a2978297928742b6b1a56384a182918286b1b481b2818261ba218621928042802180a29782979287b175a682a18286b1b281b26182619280218071988297b1759182908286b182b1 box26394_1_gram3_run32_eq (box26394_1_gram3_run64_eq))

def box26394_1_gram3 : Tree 12 := .close 86 0x316461b263a2a382b172716276b182b1b281b2618261a621218032403210a6b832987198a2978297928742b6b1a56384a182918286b1b481b2818261ba218621928042802180a29782979287b175a682a18286b1b281b26182619280218071988297b1759182908286b182b1b281b26186219280218071988297b1759182928021807198829791829082904192809180218082979082907292812180829792a3823032102180708381438043
private theorem box26394_1_gram3_checked : box26394_1_gram3.checkToFrom row26394Orientation.signs (fun _ => false) box26394_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box26394_1_gram3_run (by decide +kernel)

private def box26394_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_1_gram2_right.bind (run row26394Orientation.signs 1 0x9084))).map Grid.toRows)
private def box26394_1_gram4_run0 : Option (Grid 12) := box26394_1_gram4_run0Rows.map Grid.ofRows
private theorem box26394_1_gram4_run0_eq : (box26394_1_gram2_right.bind (run row26394Orientation.signs 1 0x9084)) = box26394_1_gram4_run0 := by decide +kernel

private theorem box26394_1_gram4_run : box26394_1_gram2_right.bind (run row26394Orientation.signs 1 0x9084) = box26394_1_gram4_run0 :=
  box26394_1_gram4_run0_eq

def box26394_1_gram4 : Tree 12 := .close 1 0x9084
private theorem box26394_1_gram4_checked : box26394_1_gram4.checkToFrom row26394Orientation.signs (fun _ => false) box26394_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box26394_1_gram4_run (by decide +kernel)

def box26394_1_gram2 : Tree 12 := .split 2 0x82308043 4 8 (142116100933364) box26394_1_gram3 box26394_1_gram4
private theorem box26394_1_gram2_checked : box26394_1_gram2.checkToFrom row26394Orientation.signs (fun _ => false) box26394_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box26394_1_gram2_run box26394_1_gram2_left_eq box26394_1_gram2_right_eq box26394_1_gram3_checked box26394_1_gram4_checked

def box26394_1_gram0 : Tree 12 := .split 9 0x92a38073715332107398216073a9a3989043 4 8 (102243392535734) box26394_1_gram1 box26394_1_gram2
private theorem box26394_1_gram0_checked : box26394_1_gram0.checkToFrom row26394Orientation.signs (fun _ => false) box26394_1_start = true :=
  Tree.checkToFrom_split_eq box26394_1_gram0_run box26394_1_gram0_left_eq box26394_1_gram0_right_eq box26394_1_gram1_checked box26394_1_gram2_checked

def box26394_1 : CoherenceTree 12 := .box box26394_1_gram0

theorem box26394_1_checked : box26394_1.withAngles row26394Pattern row26394Orientation.signs row26394Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26394Pattern) (s := row26394Orientation.signs) (cuts := row26394Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box26394_1_gram0)
    box26394_1_start_eq box26394_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
