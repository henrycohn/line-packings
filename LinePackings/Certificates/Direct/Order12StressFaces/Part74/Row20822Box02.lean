module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part74.Row20822Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20822 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20822_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20822Pattern row20822Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box20822_2_start : Option (Grid 12) := box20822_2_startRows.map Grid.ofRows
private theorem box20822_2_start_eq : (some (angleStart row20822Pattern row20822Cuts (205265626766245, 206004498580110))) = box20822_2_start := by decide +kernel

private def box20822_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_2_start.bind (run row20822Orientation.signs 16 0x213032102153408132102153b08121303210b397a26376532153326072302130))).map Grid.toRows)
private def box20822_2_gram0_run0 : Option (Grid 12) := box20822_2_gram0_run0Rows.map Grid.ofRows
private theorem box20822_2_gram0_run0_eq : (box20822_2_start.bind (run row20822Orientation.signs 16 0x213032102153408132102153b08121303210b397a26376532153326072302130)) = box20822_2_gram0_run0 := by decide +kernel

private theorem box20822_2_gram0_run : box20822_2_start.bind (run row20822Orientation.signs 16 0x213032102153408132102153b08121303210b397a26376532153326072302130) = box20822_2_gram0_run0 :=
  box20822_2_gram0_run0_eq

private def box20822_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_2_gram0_run0 0 0 1 9 (166663947846023) false).map Grid.toRows)
private def box20822_2_gram0_left : Option (Grid 12) := box20822_2_gram0_leftRows.map Grid.ofRows
private theorem box20822_2_gram0_left_eq : splitChild? row20822Orientation.signs box20822_2_gram0_run0 0 0 1 9 (166663947846023) false = box20822_2_gram0_left := by decide +kernel

private def box20822_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_2_gram0_run0 0 0 1 9 (166663947846023) true).map Grid.toRows)
private def box20822_2_gram0_right : Option (Grid 12) := box20822_2_gram0_rightRows.map Grid.ofRows
private theorem box20822_2_gram0_right_eq : splitChild? row20822Orientation.signs box20822_2_gram0_run0 0 0 1 9 (166663947846023) true = box20822_2_gram0_right := by decide +kernel

private def box20822_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_2_gram0_left.bind (run row20822Orientation.signs 32 0x106360326321213063206120321061946094216364814081849061203210619460942153648140818490864021303210619464a3819321536152653260324391903121303210))).map Grid.toRows)
private def box20822_2_gram1_run0 : Option (Grid 12) := box20822_2_gram1_run0Rows.map Grid.ofRows
private theorem box20822_2_gram1_run0_eq : (box20822_2_gram0_left.bind (run row20822Orientation.signs 32 0x106360326321213063206120321061946094216364814081849061203210619460942153648140818490864021303210619464a3819321536152653260324391903121303210)) = box20822_2_gram1_run0 := by decide +kernel

private def box20822_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_2_gram1_run0.bind (run row20822Orientation.signs 3 0x106360326321))).map Grid.toRows)
private def box20822_2_gram1_run32 : Option (Grid 12) := box20822_2_gram1_run32Rows.map Grid.ofRows
private theorem box20822_2_gram1_run32_eq : (box20822_2_gram1_run0.bind (run row20822Orientation.signs 3 0x106360326321)) = box20822_2_gram1_run32 := by decide +kernel

private theorem box20822_2_gram1_run : box20822_2_gram0_left.bind (run row20822Orientation.signs 35 0x106360326321213063206120321061946094216364814081849061203210619460942153648140818490864021303210619464a3819321536152653260324391903121303210) = box20822_2_gram1_run32 :=
  run_from_eq row20822Orientation.signs 32 3 0x106360326321213063206120321061946094216364814081849061203210619460942153648140818490864021303210619464a3819321536152653260324391903121303210 box20822_2_gram1_run0_eq (box20822_2_gram1_run32_eq)

def box20822_2_gram1 : Tree 12 := .close 35 0x106360326321213063206120321061946094216364814081849061203210619460942153648140818490864021303210619464a3819321536152653260324391903121303210
private theorem box20822_2_gram1_checked : box20822_2_gram1.checkToFrom row20822Orientation.signs (fun _ => false) box20822_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box20822_2_gram1_run (by decide +kernel)

private def box20822_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_2_gram0_right.bind (run row20822Orientation.signs 22 0x61526532923121303210b9832153849021303210b398b9834081849021303210b3988193b983215390313210))).map Grid.toRows)
private def box20822_2_gram2_run0 : Option (Grid 12) := box20822_2_gram2_run0Rows.map Grid.ofRows
private theorem box20822_2_gram2_run0_eq : (box20822_2_gram0_right.bind (run row20822Orientation.signs 22 0x61526532923121303210b9832153849021303210b398b9834081849021303210b3988193b983215390313210)) = box20822_2_gram2_run0 := by decide +kernel

private theorem box20822_2_gram2_run : box20822_2_gram0_right.bind (run row20822Orientation.signs 22 0x61526532923121303210b9832153849021303210b398b9834081849021303210b3988193b983215390313210) = box20822_2_gram2_run0 :=
  box20822_2_gram2_run0_eq

private def box20822_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_2_gram2_run0 0 0 1 7 (44622844038408) false).map Grid.toRows)
private def box20822_2_gram2_left : Option (Grid 12) := box20822_2_gram2_leftRows.map Grid.ofRows
private theorem box20822_2_gram2_left_eq : splitChild? row20822Orientation.signs box20822_2_gram2_run0 0 0 1 7 (44622844038408) false = box20822_2_gram2_left := by decide +kernel

private def box20822_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20822Orientation.signs box20822_2_gram2_run0 0 0 1 7 (44622844038408) true).map Grid.toRows)
private def box20822_2_gram2_right : Option (Grid 12) := box20822_2_gram2_rightRows.map Grid.ofRows
private theorem box20822_2_gram2_right_eq : splitChild? row20822Orientation.signs box20822_2_gram2_run0 0 0 1 7 (44622844038408) true = box20822_2_gram2_right := by decide +kernel

private def box20822_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_2_gram2_left.bind (run row20822Orientation.signs 32 0x312021977296927676a192716197a184726376a1a87161a4a184a871a194a971a184a8b7ba71a871b1978490b980b097b980b097a17497838073748187317031))).map Grid.toRows)
private def box20822_2_gram3_run0 : Option (Grid 12) := box20822_2_gram3_run0Rows.map Grid.ofRows
private theorem box20822_2_gram3_run0_eq : (box20822_2_gram2_left.bind (run row20822Orientation.signs 32 0x312021977296927676a192716197a184726376a1a87161a4a184a871a194a971a184a8b7ba71a871b1978490b980b097b980b097a17497838073748187317031)) = box20822_2_gram3_run0 := by decide +kernel

private theorem box20822_2_gram3_run : box20822_2_gram2_left.bind (run row20822Orientation.signs 32 0x312021977296927676a192716197a184726376a1a87161a4a184a871a194a971a184a8b7ba71a871b1978490b980b097b980b097a17497838073748187317031) = box20822_2_gram3_run0 :=
  box20822_2_gram3_run0_eq

def box20822_2_gram3 : Tree 12 := .close 32 0x312021977296927676a192716197a184726376a1a87161a4a184a871a194a971a184a8b7ba71a871b1978490b980b097b980b097a17497838073748187317031
private theorem box20822_2_gram3_checked : box20822_2_gram3.checkToFrom row20822Orientation.signs (fun _ => false) box20822_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box20822_2_gram3_run (by decide +kernel)

private def box20822_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_2_gram2_right.bind (run row20822Orientation.signs 32 0x21a7a296a194a962a971a2719271729021303210219792a6a296a184726376a1a971a871a27161a4a184a871a184a871a8b7a184ba71a871a8b7a184b193ba71b398a8b7b193ba71a871b980b180b398b097b9807230b097a17472517031))).map Grid.toRows)
private def box20822_2_gram4_run0 : Option (Grid 12) := box20822_2_gram4_run0Rows.map Grid.ofRows
private theorem box20822_2_gram4_run0_eq : (box20822_2_gram2_right.bind (run row20822Orientation.signs 32 0x21a7a296a194a962a971a2719271729021303210219792a6a296a184726376a1a971a871a27161a4a184a871a184a871a8b7a184ba71a871a8b7a184b193ba71b398a8b7b193ba71a871b980b180b398b097b9807230b097a17472517031)) = box20822_2_gram4_run0 := by decide +kernel

private def box20822_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20822_2_gram4_run0.bind (run row20822Orientation.signs 15 0x21a7a296a194a962a971a2719271729021303210219792a6a296a1847263))).map Grid.toRows)
private def box20822_2_gram4_run32 : Option (Grid 12) := box20822_2_gram4_run32Rows.map Grid.ofRows
private theorem box20822_2_gram4_run32_eq : (box20822_2_gram4_run0.bind (run row20822Orientation.signs 15 0x21a7a296a194a962a971a2719271729021303210219792a6a296a1847263)) = box20822_2_gram4_run32 := by decide +kernel

private theorem box20822_2_gram4_run : box20822_2_gram2_right.bind (run row20822Orientation.signs 47 0x21a7a296a194a962a971a2719271729021303210219792a6a296a184726376a1a971a871a27161a4a184a871a184a871a8b7a184ba71a871a8b7a184b193ba71b398a8b7b193ba71a871b980b180b398b097b9807230b097a17472517031) = box20822_2_gram4_run32 :=
  run_from_eq row20822Orientation.signs 32 15 0x21a7a296a194a962a971a2719271729021303210219792a6a296a184726376a1a971a871a27161a4a184a871a184a871a8b7a184ba71a871a8b7a184b193ba71b398a8b7b193ba71a871b980b180b398b097b9807230b097a17472517031 box20822_2_gram4_run0_eq (box20822_2_gram4_run32_eq)

def box20822_2_gram4 : Tree 12 := .close 47 0x21a7a296a194a962a971a2719271729021303210219792a6a296a184726376a1a971a871a27161a4a184a871a184a871a8b7a184ba71a871a8b7a184b193ba71b398a8b7b193ba71a871b980b180b398b097b9807230b097a17472517031
private theorem box20822_2_gram4_checked : box20822_2_gram4.checkToFrom row20822Orientation.signs (fun _ => false) box20822_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box20822_2_gram4_run (by decide +kernel)

def box20822_2_gram2 : Tree 12 := .split 22 0x61526532923121303210b9832153849021303210b398b9834081849021303210b3988193b983215390313210 1 7 (44622844038408) box20822_2_gram3 box20822_2_gram4
private theorem box20822_2_gram2_checked : box20822_2_gram2.checkToFrom row20822Orientation.signs (fun _ => false) box20822_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box20822_2_gram2_run box20822_2_gram2_left_eq box20822_2_gram2_right_eq box20822_2_gram3_checked box20822_2_gram4_checked

def box20822_2_gram0 : Tree 12 := .split 16 0x213032102153408132102153b08121303210b397a26376532153326072302130 1 9 (166663947846023) box20822_2_gram1 box20822_2_gram2
private theorem box20822_2_gram0_checked : box20822_2_gram0.checkToFrom row20822Orientation.signs (fun _ => false) box20822_2_start = true :=
  Tree.checkToFrom_split_eq box20822_2_gram0_run box20822_2_gram0_left_eq box20822_2_gram0_right_eq box20822_2_gram1_checked box20822_2_gram2_checked

def box20822_2 : CoherenceTree 12 := .box box20822_2_gram0

theorem box20822_2_checked : box20822_2.withAngles row20822Pattern row20822Orientation.signs row20822Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20822Pattern) (s := row20822Orientation.signs) (cuts := row20822Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box20822_2_gram0)
    box20822_2_start_eq box20822_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
