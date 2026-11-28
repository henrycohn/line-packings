module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19743 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19743_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19743Pattern row19743Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box19743_5_start : Option (Grid 12) := box19743_5_startRows.map Grid.ofRows
private theorem box19743_5_start_eq : (some (angleStart row19743Pattern row19743Cuts (205635062673177, 206004498580110))) = box19743_5_start := by decide +kernel

private def box19743_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_5_start.bind (run row19743Orientation.signs 27 0x5431b498439864a5b4932153984365a24398a265b384b493984370515021213032106375b384215365a2438195713251814021303210))).map Grid.toRows)
private def box19743_5_gram0_run0 : Option (Grid 12) := box19743_5_gram0_run0Rows.map Grid.ofRows
private theorem box19743_5_gram0_run0_eq : (box19743_5_start.bind (run row19743Orientation.signs 27 0x5431b498439864a5b4932153984365a24398a265b384b493984370515021213032106375b384215365a2438195713251814021303210)) = box19743_5_gram0_run0 := by decide +kernel

private theorem box19743_5_gram0_run : box19743_5_start.bind (run row19743Orientation.signs 27 0x5431b498439864a5b4932153984365a24398a265b384b493984370515021213032106375b384215365a2438195713251814021303210) = box19743_5_gram0_run0 :=
  box19743_5_gram0_run0_eq

private def box19743_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_5_gram0_run0 0 0 1 10 (112494026408898) false).map Grid.toRows)
private def box19743_5_gram0_left : Option (Grid 12) := box19743_5_gram0_leftRows.map Grid.ofRows
private theorem box19743_5_gram0_left_eq : splitChild? row19743Orientation.signs box19743_5_gram0_run0 0 0 1 10 (112494026408898) false = box19743_5_gram0_left := by decide +kernel

private def box19743_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_5_gram0_run0 0 0 1 10 (112494026408898) true).map Grid.toRows)
private def box19743_5_gram0_right : Option (Grid 12) := box19743_5_gram0_rightRows.map Grid.ofRows
private theorem box19743_5_gram0_right_eq : splitChild? row19743Orientation.signs box19743_5_gram0_run0 0 0 1 10 (112494026408898) true = box19743_5_gram0_right := by decide +kernel

private def box19743_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_5_gram0_left.bind (run row19743Orientation.signs 20 0x6320612060526032502121303210215321303210215321303210215321303210215354a121303210))).map Grid.toRows)
private def box19743_5_gram1_run0 : Option (Grid 12) := box19743_5_gram1_run0Rows.map Grid.ofRows
private theorem box19743_5_gram1_run0_eq : (box19743_5_gram0_left.bind (run row19743Orientation.signs 20 0x6320612060526032502121303210215321303210215321303210215321303210215354a121303210)) = box19743_5_gram1_run0 := by decide +kernel

private theorem box19743_5_gram1_run : box19743_5_gram0_left.bind (run row19743Orientation.signs 20 0x6320612060526032502121303210215321303210215321303210215321303210215354a121303210) = box19743_5_gram1_run0 :=
  box19743_5_gram1_run0_eq

private def box19743_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_5_gram1_run0 0 0 3 10 (-117304089346262) false).map Grid.toRows)
private def box19743_5_gram1_left : Option (Grid 12) := box19743_5_gram1_leftRows.map Grid.ofRows
private theorem box19743_5_gram1_left_eq : splitChild? row19743Orientation.signs box19743_5_gram1_run0 0 0 3 10 (-117304089346262) false = box19743_5_gram1_left := by decide +kernel

private def box19743_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_5_gram1_run0 0 0 3 10 (-117304089346262) true).map Grid.toRows)
private def box19743_5_gram1_right : Option (Grid 12) := box19743_5_gram1_rightRows.map Grid.ofRows
private theorem box19743_5_gram1_right_eq : splitChild? row19743Orientation.signs box19743_5_gram1_run0 0 0 3 10 (-117304089346262) true = box19743_5_gram1_right := by decide +kernel

private def box19743_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_5_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943))).map Grid.toRows)
private def box19743_5_gram2_run0 : Option (Grid 12) := box19743_5_gram2_run0Rows.map Grid.ofRows
private theorem box19743_5_gram2_run0_eq : (box19743_5_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943)) = box19743_5_gram2_run0 := by decide +kernel

private theorem box19743_5_gram2_run : box19743_5_gram1_left.bind (run row19743Orientation.signs 2 0x95a4a943) = box19743_5_gram2_run0 :=
  box19743_5_gram2_run0_eq

private def box19743_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_5_gram2_run0 0 0 1 10 (65738790323292) false).map Grid.toRows)
private def box19743_5_gram2_left : Option (Grid 12) := box19743_5_gram2_leftRows.map Grid.ofRows
private theorem box19743_5_gram2_left_eq : splitChild? row19743Orientation.signs box19743_5_gram2_run0 0 0 1 10 (65738790323292) false = box19743_5_gram2_left := by decide +kernel

private def box19743_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_5_gram2_run0 0 0 1 10 (65738790323292) true).map Grid.toRows)
private def box19743_5_gram2_right : Option (Grid 12) := box19743_5_gram2_rightRows.map Grid.ofRows
private theorem box19743_5_gram2_right_eq : splitChild? row19743Orientation.signs box19743_5_gram2_run0 0 0 1 10 (65738790323292) true = box19743_5_gram2_right := by decide +kernel

private def box19743_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_5_gram2_left.bind (run row19743Orientation.signs 9 0xa652a251659795a4a154965365a254a1a251))).map Grid.toRows)
private def box19743_5_gram3_run0 : Option (Grid 12) := box19743_5_gram3_run0Rows.map Grid.ofRows
private theorem box19743_5_gram3_run0_eq : (box19743_5_gram2_left.bind (run row19743Orientation.signs 9 0xa652a251659795a4a154965365a254a1a251)) = box19743_5_gram3_run0 := by decide +kernel

private theorem box19743_5_gram3_run : box19743_5_gram2_left.bind (run row19743Orientation.signs 9 0xa652a251659795a4a154965365a254a1a251) = box19743_5_gram3_run0 :=
  box19743_5_gram3_run0_eq

def box19743_5_gram3 : Tree 12 := .close 9 0xa652a251659795a4a154965365a254a1a251
private theorem box19743_5_gram3_checked : box19743_5_gram3.checkToFrom row19743Orientation.signs (fun _ => false) box19743_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box19743_5_gram3_run (by decide +kernel)

private def box19743_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_5_gram2_right.bind (run row19743Orientation.signs 8 0x864064b996a1745161a791a454a1a051))).map Grid.toRows)
private def box19743_5_gram4_run0 : Option (Grid 12) := box19743_5_gram4_run0Rows.map Grid.ofRows
private theorem box19743_5_gram4_run0_eq : (box19743_5_gram2_right.bind (run row19743Orientation.signs 8 0x864064b996a1745161a791a454a1a051)) = box19743_5_gram4_run0 := by decide +kernel

private theorem box19743_5_gram4_run : box19743_5_gram2_right.bind (run row19743Orientation.signs 8 0x864064b996a1745161a791a454a1a051) = box19743_5_gram4_run0 :=
  box19743_5_gram4_run0_eq

private def box19743_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_5_gram4_run0 0 0 3 10 (-155044737635179) false).map Grid.toRows)
private def box19743_5_gram4_left : Option (Grid 12) := box19743_5_gram4_leftRows.map Grid.ofRows
private theorem box19743_5_gram4_left_eq : splitChild? row19743Orientation.signs box19743_5_gram4_run0 0 0 3 10 (-155044737635179) false = box19743_5_gram4_left := by decide +kernel

private def box19743_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_5_gram4_run0 0 0 3 10 (-155044737635179) true).map Grid.toRows)
private def box19743_5_gram4_right : Option (Grid 12) := box19743_5_gram4_rightRows.map Grid.ofRows
private theorem box19743_5_gram4_right_eq : splitChild? row19743Orientation.signs box19743_5_gram4_run0 0 0 3 10 (-155044737635179) true = box19743_5_gram4_right := by decide +kernel

private def box19743_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_5_gram4_left.bind (run row19743Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19743_5_gram5_run0 : Option (Grid 12) := box19743_5_gram5_run0Rows.map Grid.ofRows
private theorem box19743_5_gram5_run0_eq : (box19743_5_gram4_left.bind (run row19743Orientation.signs 1 0xa031)) = box19743_5_gram5_run0 := by decide +kernel

private theorem box19743_5_gram5_run : box19743_5_gram4_left.bind (run row19743Orientation.signs 1 0xa031) = box19743_5_gram5_run0 :=
  box19743_5_gram5_run0_eq

def box19743_5_gram5 : Tree 12 := .close 1 0xa031
private theorem box19743_5_gram5_checked : box19743_5_gram5.checkToFrom row19743Orientation.signs (fun _ => false) box19743_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box19743_5_gram5_run (by decide +kernel)

private def box19743_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_5_gram4_right.bind (run row19743Orientation.signs 32 0x9176967595a465a491a461a495639653536261526532a9616351953164a06430213061203210649760a49184748381739653645321535362653263a886a763a787a3a983a073))).map Grid.toRows)
private def box19743_5_gram6_run0 : Option (Grid 12) := box19743_5_gram6_run0Rows.map Grid.ofRows
private theorem box19743_5_gram6_run0_eq : (box19743_5_gram4_right.bind (run row19743Orientation.signs 32 0x9176967595a465a491a461a495639653536261526532a9616351953164a06430213061203210649760a49184748381739653645321535362653263a886a763a787a3a983a073)) = box19743_5_gram6_run0 := by decide +kernel

private def box19743_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_5_gram6_run0.bind (run row19743Orientation.signs 3 0x9176967595a4))).map Grid.toRows)
private def box19743_5_gram6_run32 : Option (Grid 12) := box19743_5_gram6_run32Rows.map Grid.ofRows
private theorem box19743_5_gram6_run32_eq : (box19743_5_gram6_run0.bind (run row19743Orientation.signs 3 0x9176967595a4)) = box19743_5_gram6_run32 := by decide +kernel

private theorem box19743_5_gram6_run : box19743_5_gram4_right.bind (run row19743Orientation.signs 35 0x9176967595a465a491a461a495639653536261526532a9616351953164a06430213061203210649760a49184748381739653645321535362653263a886a763a787a3a983a073) = box19743_5_gram6_run32 :=
  run_from_eq row19743Orientation.signs 32 3 0x9176967595a465a491a461a495639653536261526532a9616351953164a06430213061203210649760a49184748381739653645321535362653263a886a763a787a3a983a073 box19743_5_gram6_run0_eq (box19743_5_gram6_run32_eq)

def box19743_5_gram6 : Tree 12 := .close 35 0x9176967595a465a491a461a495639653536261526532a9616351953164a06430213061203210649760a49184748381739653645321535362653263a886a763a787a3a983a073
private theorem box19743_5_gram6_checked : box19743_5_gram6.checkToFrom row19743Orientation.signs (fun _ => false) box19743_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box19743_5_gram6_run (by decide +kernel)

def box19743_5_gram4 : Tree 12 := .split 8 0x864064b996a1745161a791a454a1a051 3 10 (-155044737635179) box19743_5_gram5 box19743_5_gram6
private theorem box19743_5_gram4_checked : box19743_5_gram4.checkToFrom row19743Orientation.signs (fun _ => false) box19743_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box19743_5_gram4_run box19743_5_gram4_left_eq box19743_5_gram4_right_eq box19743_5_gram5_checked box19743_5_gram6_checked

def box19743_5_gram2 : Tree 12 := .split 2 0x95a4a943 1 10 (65738790323292) box19743_5_gram3 box19743_5_gram4
private theorem box19743_5_gram2_checked : box19743_5_gram2.checkToFrom row19743Orientation.signs (fun _ => false) box19743_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box19743_5_gram2_run box19743_5_gram2_left_eq box19743_5_gram2_right_eq box19743_5_gram3_checked box19743_5_gram4_checked

private def box19743_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_5_gram1_right.bind (run row19743Orientation.signs 7 0x32a66375a2535362653263a863a7))).map Grid.toRows)
private def box19743_5_gram7_run0 : Option (Grid 12) := box19743_5_gram7_run0Rows.map Grid.ofRows
private theorem box19743_5_gram7_run0_eq : (box19743_5_gram1_right.bind (run row19743Orientation.signs 7 0x32a66375a2535362653263a863a7)) = box19743_5_gram7_run0 := by decide +kernel

private theorem box19743_5_gram7_run : box19743_5_gram1_right.bind (run row19743Orientation.signs 7 0x32a66375a2535362653263a863a7) = box19743_5_gram7_run0 :=
  box19743_5_gram7_run0_eq

def box19743_5_gram7 : Tree 12 := .close 7 0x32a66375a2535362653263a863a7
private theorem box19743_5_gram7_checked : box19743_5_gram7.checkToFrom row19743Orientation.signs (fun _ => false) box19743_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box19743_5_gram7_run (by decide +kernel)

def box19743_5_gram1 : Tree 12 := .split 20 0x6320612060526032502121303210215321303210215321303210215321303210215354a121303210 3 10 (-117304089346262) box19743_5_gram2 box19743_5_gram7
private theorem box19743_5_gram1_checked : box19743_5_gram1.checkToFrom row19743Orientation.signs (fun _ => false) box19743_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box19743_5_gram1_run box19743_5_gram1_left_eq box19743_5_gram1_right_eq box19743_5_gram2_checked box19743_5_gram7_checked

private def box19743_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_5_gram0_right.bind (run row19743Orientation.signs 17 0x61979653536261526532321063a863a761a795a491a4a9832153a971a35121303210))).map Grid.toRows)
private def box19743_5_gram8_run0 : Option (Grid 12) := box19743_5_gram8_run0Rows.map Grid.ofRows
private theorem box19743_5_gram8_run0_eq : (box19743_5_gram0_right.bind (run row19743Orientation.signs 17 0x61979653536261526532321063a863a761a795a491a4a9832153a971a35121303210)) = box19743_5_gram8_run0 := by decide +kernel

private theorem box19743_5_gram8_run : box19743_5_gram0_right.bind (run row19743Orientation.signs 17 0x61979653536261526532321063a863a761a795a491a4a9832153a971a35121303210) = box19743_5_gram8_run0 :=
  box19743_5_gram8_run0_eq

def box19743_5_gram8 : Tree 12 := .close 17 0x61979653536261526532321063a863a761a795a491a4a9832153a971a35121303210
private theorem box19743_5_gram8_checked : box19743_5_gram8.checkToFrom row19743Orientation.signs (fun _ => false) box19743_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box19743_5_gram8_run (by decide +kernel)

def box19743_5_gram0 : Tree 12 := .split 27 0x5431b498439864a5b4932153984365a24398a265b384b493984370515021213032106375b384215365a2438195713251814021303210 1 10 (112494026408898) box19743_5_gram1 box19743_5_gram8
private theorem box19743_5_gram0_checked : box19743_5_gram0.checkToFrom row19743Orientation.signs (fun _ => false) box19743_5_start = true :=
  Tree.checkToFrom_split_eq box19743_5_gram0_run box19743_5_gram0_left_eq box19743_5_gram0_right_eq box19743_5_gram1_checked box19743_5_gram8_checked

def box19743_5 : CoherenceTree 12 := .box box19743_5_gram0

theorem box19743_5_checked : box19743_5.withAngles row19743Pattern row19743Orientation.signs row19743Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19743Pattern) (s := row19743Orientation.signs) (cuts := row19743Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box19743_5_gram0)
    box19743_5_start_eq box19743_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
