module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20822 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20822_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20822Pattern row20822Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box20822_3_start : Option (Grid 12) := box20822_3_startRows.map Grid.ofRows
private theorem box20822_3_start_eq : (some (angleStart row20822Pattern row20822Cuts (206004498580110, 206373934487043))) = box20822_3_start := by decide +kernel

private def box20822_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_3_start.bind (run row20822Orientation.signs 22 0xb398b98321536152653221303210215321303210b398b973215321303210b398b39776532153326072302130))).map Grid.toRows)
private def box20822_3_gram0_run0 : Option (Grid 12) := box20822_3_gram0_run0Rows.map Grid.ofRows
private theorem box20822_3_gram0_run0_eq : (box20822_3_start.bind (run row20822Orientation.signs 22 0xb398b98321536152653221303210215321303210b398b973215321303210b398b39776532153326072302130)) = box20822_3_gram0_run0 := by decide +kernel

private theorem box20822_3_gram0_run : box20822_3_start.bind (run row20822Orientation.signs 22 0xb398b98321536152653221303210215321303210b398b973215321303210b398b39776532153326072302130) = box20822_3_gram0_run0 :=
  box20822_3_gram0_run0_eq

private def box20822_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_3_gram0_run0 0 0 1 9 (167231067259238) false).map Grid.toRows)
private def box20822_3_gram0_left : Option (Grid 12) := box20822_3_gram0_leftRows.map Grid.ofRows
private theorem box20822_3_gram0_left_eq : splitChild? row20822Orientation.signs box20822_3_gram0_run0 0 0 1 9 (167231067259238) false = box20822_3_gram0_left := by decide +kernel

private def box20822_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_3_gram0_run0 0 0 1 9 (167231067259238) true).map Grid.toRows)
private def box20822_3_gram0_right : Option (Grid 12) := box20822_3_gram0_rightRows.map Grid.ofRows
private theorem box20822_3_gram0_right_eq : splitChild? row20822Orientation.signs box20822_3_gram0_run0 0 0 1 9 (167231067259238) true = box20822_3_gram0_right := by decide +kernel

private def box20822_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_3_gram0_left.bind (run row20822Orientation.signs 23 0x216021303210619460942163408164316194613260326481438184903210619464a3819321534391903121303210))).map Grid.toRows)
private def box20822_3_gram1_run0 : Option (Grid 12) := box20822_3_gram1_run0Rows.map Grid.ofRows
private theorem box20822_3_gram1_run0_eq : (box20822_3_gram0_left.bind (run row20822Orientation.signs 23 0x216021303210619460942163408164316194613260326481438184903210619464a3819321534391903121303210)) = box20822_3_gram1_run0 := by decide +kernel

private theorem box20822_3_gram1_run : box20822_3_gram0_left.bind (run row20822Orientation.signs 23 0x216021303210619460942163408164316194613260326481438184903210619464a3819321534391903121303210) = box20822_3_gram1_run0 :=
  box20822_3_gram1_run0_eq

def box20822_3_gram1 : Tree 12 := .close 23 0x216021303210619460942163408164316194613260326481438184903210619464a3819321534391903121303210
private theorem box20822_3_gram1_checked : box20822_3_gram1.checkToFrom row20822Orientation.signs (fun _ => false) box20822_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box20822_3_gram1_run (by decide +kernel)

private def box20822_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_3_gram0_right.bind (run row20822Orientation.signs 32 0x61946481864060946194648186406194b19361326481ba71864021303210b3986194b983215361326032648121303210b3986194a174b193b983215361328490864021303210b398b9832153748140818031849021303210b3988193b98364532153653260324391903121303210))).map Grid.toRows)
private def box20822_3_gram2_run0 : Option (Grid 12) := box20822_3_gram2_run0Rows.map Grid.ofRows
private theorem box20822_3_gram2_run0_eq : (box20822_3_gram0_right.bind (run row20822Orientation.signs 32 0x61946481864060946194648186406194b19361326481ba71864021303210b3986194b983215361326032648121303210b3986194a174b193b983215361328490864021303210b398b9832153748140818031849021303210b3988193b98364532153653260324391903121303210)) = box20822_3_gram2_run0 := by decide +kernel

private def box20822_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_3_gram2_run0.bind (run row20822Orientation.signs 23 0x61946481864060946194648186406194b19361326481ba71864021303210b3986194b98321536132603264812130))).map Grid.toRows)
private def box20822_3_gram2_run32 : Option (Grid 12) := box20822_3_gram2_run32Rows.map Grid.ofRows
private theorem box20822_3_gram2_run32_eq : (box20822_3_gram2_run0.bind (run row20822Orientation.signs 23 0x61946481864060946194648186406194b19361326481ba71864021303210b3986194b98321536132603264812130)) = box20822_3_gram2_run32 := by decide +kernel

private theorem box20822_3_gram2_run : box20822_3_gram0_right.bind (run row20822Orientation.signs 55 0x61946481864060946194648186406194b19361326481ba71864021303210b3986194b983215361326032648121303210b3986194a174b193b983215361328490864021303210b398b9832153748140818031849021303210b3988193b98364532153653260324391903121303210) = box20822_3_gram2_run32 :=
  run_from_eq row20822Orientation.signs 32 23 0x61946481864060946194648186406194b19361326481ba71864021303210b3986194b983215361326032648121303210b3986194a174b193b983215361328490864021303210b398b9832153748140818031849021303210b3988193b98364532153653260324391903121303210 box20822_3_gram2_run0_eq (box20822_3_gram2_run32_eq)

private def box20822_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_3_gram2_run32 0 0 1 7 (46126987560638) false).map Grid.toRows)
private def box20822_3_gram2_left : Option (Grid 12) := box20822_3_gram2_leftRows.map Grid.ofRows
private theorem box20822_3_gram2_left_eq : splitChild? row20822Orientation.signs box20822_3_gram2_run32 0 0 1 7 (46126987560638) false = box20822_3_gram2_left := by decide +kernel

private def box20822_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_3_gram2_run32 0 0 1 7 (46126987560638) true).map Grid.toRows)
private def box20822_3_gram2_right : Option (Grid 12) := box20822_3_gram2_rightRows.map Grid.ofRows
private theorem box20822_3_gram2_right_eq : splitChild? row20822Orientation.signs box20822_3_gram2_run32 0 0 1 7 (46126987560638) true = box20822_3_gram2_right := by decide +kernel

private def box20822_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_3_gram2_left.bind (run row20822Orientation.signs 28 0x7291726121303210619721979276726376a16194a184a8718490a8b7a18464814081ba71a87184908640a8b7a17497838073748187317031))).map Grid.toRows)
private def box20822_3_gram3_run0 : Option (Grid 12) := box20822_3_gram3_run0Rows.map Grid.ofRows
private theorem box20822_3_gram3_run0_eq : (box20822_3_gram2_left.bind (run row20822Orientation.signs 28 0x7291726121303210619721979276726376a16194a184a8718490a8b7a18464814081ba71a87184908640a8b7a17497838073748187317031)) = box20822_3_gram3_run0 := by decide +kernel

private theorem box20822_3_gram3_run : box20822_3_gram2_left.bind (run row20822Orientation.signs 28 0x7291726121303210619721979276726376a16194a184a8718490a8b7a18464814081ba71a87184908640a8b7a17497838073748187317031) = box20822_3_gram3_run0 :=
  box20822_3_gram3_run0_eq

def box20822_3_gram3 : Tree 12 := .close 28 0x7291726121303210619721979276726376a16194a184a8718490a8b7a18464814081ba71a87184908640a8b7a17497838073748187317031
private theorem box20822_3_gram3_checked : box20822_3_gram3.checkToFrom row20822Orientation.signs (fun _ => false) box20822_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box20822_3_gram3_run (by decide +kernel)

private def box20822_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_3_gram2_right.bind (run row20822Orientation.signs 32 0x61939173637261729762763276a1923121303210619792a62176a1846173726376a1a971a871a271a861a184a871a861a184a861a8b76194a1846481ba71a8616194a184b1936481a861b98086407230a8b7b09761946094a17474816481ba71a871725170318640))).map Grid.toRows)
private def box20822_3_gram4_run0 : Option (Grid 12) := box20822_3_gram4_run0Rows.map Grid.ofRows
private theorem box20822_3_gram4_run0_eq : (box20822_3_gram2_right.bind (run row20822Orientation.signs 32 0x61939173637261729762763276a1923121303210619792a62176a1846173726376a1a971a871a271a861a184a871a861a184a861a8b76194a1846481ba71a8616194a184b1936481a861b98086407230a8b7b09761946094a17474816481ba71a871725170318640)) = box20822_3_gram4_run0 := by decide +kernel

private def box20822_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_3_gram4_run0.bind (run row20822Orientation.signs 20 0x61939173637261729762763276a1923121303210619792a62176a1846173726376a1a971a871a271))).map Grid.toRows)
private def box20822_3_gram4_run32 : Option (Grid 12) := box20822_3_gram4_run32Rows.map Grid.ofRows
private theorem box20822_3_gram4_run32_eq : (box20822_3_gram4_run0.bind (run row20822Orientation.signs 20 0x61939173637261729762763276a1923121303210619792a62176a1846173726376a1a971a871a271)) = box20822_3_gram4_run32 := by decide +kernel

private theorem box20822_3_gram4_run : box20822_3_gram2_right.bind (run row20822Orientation.signs 52 0x61939173637261729762763276a1923121303210619792a62176a1846173726376a1a971a871a271a861a184a871a861a184a861a8b76194a1846481ba71a8616194a184b1936481a861b98086407230a8b7b09761946094a17474816481ba71a871725170318640) = box20822_3_gram4_run32 :=
  run_from_eq row20822Orientation.signs 32 20 0x61939173637261729762763276a1923121303210619792a62176a1846173726376a1a971a871a271a861a184a871a861a184a861a8b76194a1846481ba71a8616194a184b1936481a861b98086407230a8b7b09761946094a17474816481ba71a871725170318640 box20822_3_gram4_run0_eq (box20822_3_gram4_run32_eq)

def box20822_3_gram4 : Tree 12 := .close 52 0x61939173637261729762763276a1923121303210619792a62176a1846173726376a1a971a871a271a861a184a871a861a184a861a8b76194a1846481ba71a8616194a184b1936481a861b98086407230a8b7b09761946094a17474816481ba71a871725170318640
private theorem box20822_3_gram4_checked : box20822_3_gram4.checkToFrom row20822Orientation.signs (fun _ => false) box20822_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box20822_3_gram4_run (by decide +kernel)

def box20822_3_gram2 : Tree 12 := .split 55 0x61946481864060946194648186406194b19361326481ba71864021303210b3986194b983215361326032648121303210b3986194a174b193b983215361328490864021303210b398b9832153748140818031849021303210b3988193b98364532153653260324391903121303210 1 7 (46126987560638) box20822_3_gram3 box20822_3_gram4
private theorem box20822_3_gram2_checked : box20822_3_gram2.checkToFrom row20822Orientation.signs (fun _ => false) box20822_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box20822_3_gram2_run box20822_3_gram2_left_eq box20822_3_gram2_right_eq box20822_3_gram3_checked box20822_3_gram4_checked

def box20822_3_gram0 : Tree 12 := .split 22 0xb398b98321536152653221303210215321303210b398b973215321303210b398b39776532153326072302130 1 9 (167231067259238) box20822_3_gram1 box20822_3_gram2
private theorem box20822_3_gram0_checked : box20822_3_gram0.checkToFrom row20822Orientation.signs (fun _ => false) box20822_3_start = true :=
  Tree.checkToFrom_split_eq box20822_3_gram0_run box20822_3_gram0_left_eq box20822_3_gram0_right_eq box20822_3_gram1_checked box20822_3_gram2_checked

def box20822_3 : CoherenceTree 12 := .box box20822_3_gram0

theorem box20822_3_checked : box20822_3.withAngles row20822Pattern row20822Orientation.signs row20822Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20822Pattern) (s := row20822Orientation.signs) (cuts := row20822Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box20822_3_gram0)
    box20822_3_start_eq box20822_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
